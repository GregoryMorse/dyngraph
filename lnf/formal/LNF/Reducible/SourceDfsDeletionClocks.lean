module

public import LNF.Reducible.SourceDfsDeletionEffects

public section

/-! Actual deletion short-circuit guards, pre/post/reverse writes and ci
    updates. No desired clock contents or D2 change summary is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def deletionOptionalInt : Value → Option (Option Int)
  | .none => some none
  | .integer value => some (some value)
  | _ => none

@[expose] def deletionOptionalValue (value : Option Int) : Value := value.elim .none Value.integer

@[expose] def deletionFrameOptional (heap : Heap) (frame : Nat) (name : String) : Option (Option Int) := do
  let value ← stringKeyRead heap (.reference frame) name
  deletionOptionalInt value

@[expose] def deletionArrayLength (heap : Heap) (address : Nat) : Option Nat :=
  match heap address with | some (.array values) => some values.length | _ => none

@[expose] def deletionSetLength (heap : Heap) (address : Nat) : Option Nat :=
  match heap address with | some (.set values) => some values.length | _ => none

@[expose] def deletionEnterGuard (heap : Heap) (intervals ci vc : Nat) (node : Int) : Option Bool := do
  let pre ← deletionSlotInt heap intervals node 0
  let .integer low ← readSubscript heap (.reference ci) (.integer 0) | none
  if low ≤ pre then return true
  else nativeIntSetContains heap (.reference vc) node

@[expose] def deletionExitGuard (heap : Heap) (intervals ci : Nat) (node : Int) : Option Bool := do
  let high ← readSubscript heap (.reference ci) (.integer 1)
  match high with
  | .none => return true
  | .integer upper =>
    let post ← deletionSlotInt heap intervals node 1
    return decide (post ≤ upper)
  | _ => none

@[expose] def deletionOverlapGuard (heap : Heap) (intervals ci vc : Nat) (node : Int) : Option Bool := do
  let high ← readSubscript heap (.reference ci) (.integer 1)
  let first ← match high with
    | .none => some true
    | .integer upper => do
      let pre ← deletionSlotInt heap intervals node 0
      return decide (pre ≤ upper)
    | _ => none
  let overlap ← if first then do
    let .integer low ← readSubscript heap (.reference ci) (.integer 0) | none
    let post ← deletionSlotInt heap intervals node 1
    return decide (low ≤ post)
  else pure false
  if overlap then return true else nativeIntSetContains heap (.reference vc) node

inductive SourceDeletionEnterClockRun (intervals reverse ci vc visited : Nat) (node time : Int)
    (before : OwnedHeap) : Int → OwnedHeap → Prop where
  | enter {visitedHeap : Heap} {after : OwnedHeap} {enabled : Bool}
      (visit : visitedInsert before.heap (.reference visited) (.integer node) = some visitedHeap)
      (guardRead : deletionEnterGuard visitedHeap intervals ci vc node = some enabled)
      (clock : OptionalTimestampRun (.reference intervals) (.reference reverse) node 0 time (enabled = true)
        ⟨visitedHeap, before.owners⟩ after) :
      SourceDeletionEnterClockRun intervals reverse ci vc visited node time before
        (if enabled then time + 1 else time) after

theorem sourceDeletionEnterClock_effect {before after : OwnedHeap} {tree children intervals reverse graph ci vc visited : Nat}
    {node time nextTime : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDeletionEnterClockRun intervals reverse ci vc visited node time before nextTime after) :
    DeletionStorageEffect tree children intervals reverse graph before after := by
  cases run with
  | enter visit guardRead clock =>
    have first := rebuildVisitedInsert_history (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) visit
    exact deletionEffect_primitives storage (maintainedBackendHistory_trans first
      (optionalTimestampRun_maintainedHistory (maintainedHistory_projection storage first) clock))

inductive SourceDeletionExitClockRun (intervals reverse ci : Nat) (node time : Int)
    (before : OwnedHeap) : Int → OwnedHeap → Prop where
  | skip (guardRead : deletionExitGuard before.heap intervals ci node = some false) :
      SourceDeletionExitClockRun intervals reverse ci node time before time before
  | write {timestamped after : Heap}
      (guardRead : deletionExitGuard before.heap intervals ci node = some true)
      (clock : TimestampHeapRun (.reference intervals) (.reference reverse) node 1 time before.heap timestamped)
      (lowWrite : arraySet timestamped (.reference ci) 0 (.integer (time + 1)) = some after) :
      SourceDeletionExitClockRun intervals reverse ci node time before (time + 1) ⟨after, before.owners⟩

theorem sourceDeletionExitClock_effect {before after : OwnedHeap} {tree children intervals reverse graph ci : Nat}
    {node time nextTime : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDeletionExitClockRun intervals reverse ci node time before nextTime after) :
    DeletionStorageEffect tree children intervals reverse graph before after := by
  cases run with
  | skip => exact deletionEffect_done _ _ _ _ _ _
  | write guardRead clock lowWrite =>
    exact deletionEffect_primitives storage (maintainedBackendHistory_trans (timestampHeapRun_maintainedHistory storage clock)
      (.array (arraySet_mutation lowWrite) (.done _)))

inductive SourceDeletionClearRun (tree : Nat) (node root : Int) (children : Nat) : Nat → Heap → Heap → Prop where
  | done {index : Nat} {heap : Heap} {values : List Value}
      (typed : heap children = some (.array values)) (exhausted : values.length ≤ index) :
      SourceDeletionClearRun tree node root children index heap heap
  | step {index : Nat} {heap middle after : Heap} {child : Int}
      (read : readSubscript heap (.reference children) (.integer index) = some (.integer child))
      (remove : SourceDefaultTreeRemoveEdgeRun heap tree node child root middle)
      (tail : SourceDeletionClearRun tree node root children (index + 1) middle after) :
      SourceDeletionClearRun tree node root children index heap after

theorem sourceDeletionClear_history {heap after : Heap} {owners : StorageOwners}
    {tree children intervals reverse graph array index : Nat} {node root : Int}
    (storage : MaintainedBackendStorage ⟨heap, owners⟩ tree children intervals reverse graph)
    (run : SourceDeletionClearRun tree node root array index heap after) :
    MaintainedBackendHistory tree children intervals reverse graph ⟨heap, owners⟩ ⟨after, owners⟩ := by
  induction run with
  | done => exact .done _
  | step read remove tail ih =>
    have first := sourceTreeRemoveEdge_history storage remove
    exact maintainedBackendHistory_trans first (ih (maintainedHistory_projection storage first))

end LNF.Reducible.DfsD3
