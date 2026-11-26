module

public import LNF.Reducible.SourceLnfAffectedMemory

public section

/-! Entire literal affected construction: REDUCIBLE guard, get/default,
    conditional add, short circuit ancestor walk and reread before next add.
    Every mutation uses the same freshly allocated set receiver. Finite normal
    logical executions are modeled; termination/existence is not assumed proved. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceLnfAffectedGuard (heap : Heap) (intervals : Nat) (header node : Int) : Option Bool := do
  if header = 0 then return false
  let ancestor ← sourceCallerAncestor heap intervals header node
  return !ancestor

inductive SourceLnfAffectedHeaderWalk (layout : SourceLnfOverlayLayout) (affected : Nat) (node : Int) :
    Int → OwnedHeap → OwnedHeap → Prop where
  | done {header : Int} {state : OwnedHeap}
      (guard : sourceLnfAffectedGuard state.heap layout.intervals header node = some false) :
      SourceLnfAffectedHeaderWalk layout affected node header state state
  | step {header next : Int} {before middle after : OwnedHeap}
      (guard : sourceLnfAffectedGuard before.heap layout.intervals header node = some true)
      (read : readSubscript before.heap (.reference layout.headers) (.integer header) = some (.integer next))
      (add : SourceLnfAffectedMaybeAdd affected next before middle)
      (tail : SourceLnfAffectedHeaderWalk layout affected node next middle after) :
      SourceLnfAffectedHeaderWalk layout affected node header before after

theorem sourceLnfAffectedHeaderWalk_protect {origin : Heap} {before after : OwnedHeap}
    {layout : SourceLnfOverlayLayout} {affected : Nat} {node header : Int}
    (memory : SourceLnfOverlayMemory origin before layout) (fresh : origin affected = none)
    (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfAffectedHeaderWalk layout affected node header before after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout := by
  induction run with
  | done => exact ⟨oldFrame, memory⟩
  | step guard read add tail ih =>
    have first := sourceLnfAffectedMaybeAdd_protect memory fresh oldFrame add
    exact ih first.2 first.1

inductive SourceLnfAffectedTypeRun (types affected : Nat) (node : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | reducible {after : Heap}
      (read : readSubscript before.heap (.reference types) (.integer node) = some (.integer 1))
      (add : SourceNativeGraphSetRun .add before.heap (.reference affected) node after) :
      SourceLnfAffectedTypeRun types affected node before ⟨after, before.owners⟩
  | other {kind : Value}
      (read : readSubscript before.heap (.reference types) (.integer node) = some kind)
      (guard : kind ≠ .integer 1) : SourceLnfAffectedTypeRun types affected node before before

theorem sourceLnfAffectedTypeRun_protect {origin : Heap} {before after : OwnedHeap}
    {layout : SourceLnfOverlayLayout} {types affected : Nat} {node : Int}
    (memory : SourceLnfOverlayMemory origin before layout) (fresh : origin affected = none)
    (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfAffectedTypeRun types affected node before after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout := by
  cases run with
  | reducible read add => exact ⟨sourceLnfFreshSet_oldFrame fresh oldFrame add, sourceLnfOverlayMemory_nativeSet memory add⟩
  | other => exact ⟨oldFrame, memory⟩

inductive SourceLnfAffectedNodeRun (layout : SourceLnfOverlayLayout) (types affected : Nat) (node : Int)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | node {typed added after : OwnedHeap} {header : Int}
      (typeRun : SourceLnfAffectedTypeRun types affected node before typed)
      (get : sourceLnfHeaderGet typed.heap layout.headers node = some header)
      (add : SourceLnfAffectedMaybeAdd affected header typed added)
      (walk : SourceLnfAffectedHeaderWalk layout affected node header added after) :
      SourceLnfAffectedNodeRun layout types affected node before after

theorem sourceLnfAffectedNodeRun_protect {origin : Heap} {before after : OwnedHeap}
    {layout : SourceLnfOverlayLayout} {types affected : Nat} {node : Int}
    (memory : SourceLnfOverlayMemory origin before layout) (fresh : origin affected = none)
    (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfAffectedNodeRun layout types affected node before after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout := by
  cases run with
  | node typeRun get add walk =>
    have first := sourceLnfAffectedTypeRun_protect memory fresh oldFrame typeRun
    have second := sourceLnfAffectedMaybeAdd_protect first.2 fresh first.1 add
    exact sourceLnfAffectedHeaderWalk_protect second.2 fresh second.1 walk

inductive SourceLnfAffectedListRun (layout : SourceLnfOverlayLayout) (types affected : Nat) :
    List Int → OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceLnfAffectedListRun layout types affected [] state state
  | step {node : Int} {rest : List Int} {before middle after : OwnedHeap}
      (call : SourceLnfAffectedNodeRun layout types affected node before middle)
      (tail : SourceLnfAffectedListRun layout types affected rest middle after) :
      SourceLnfAffectedListRun layout types affected (node :: rest) before after

theorem sourceLnfAffectedListRun_protect {origin : Heap} {before after : OwnedHeap}
    {layout : SourceLnfOverlayLayout} {types affected : Nat} {nodes : List Int}
    (memory : SourceLnfOverlayMemory origin before layout) (fresh : origin affected = none)
    (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfAffectedListRun layout types affected nodes before after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout := by
  induction run with
  | done => exact ⟨oldFrame, memory⟩
  | step call tail ih =>
    have first := sourceLnfAffectedNodeRun_protect memory fresh oldFrame call
    exact ih first.2 first.1

inductive SourceLnfAffectedRun (layout : SourceLnfOverlayLayout) (types moved affected : Nat)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | collect {started after : OwnedHeap} {nodes : List Int}
      (allocate : allocateOwned before affected (.privateStorage 55) (.set []) = some started)
      (enumerate : deletionSetInts started.heap (.reference moved) = some nodes)
      (loop : SourceLnfAffectedListRun layout types affected nodes started after) :
      SourceLnfAffectedRun layout types moved affected before after

theorem sourceLnfAffectedRun_protect {origin : Heap} {before after : OwnedHeap}
    {layout : SourceLnfOverlayLayout} {types moved affected : Nat}
    (memory : SourceLnfOverlayMemory origin before layout) (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfAffectedRun layout types moved affected before after) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after layout ∧ origin affected = none := by
  cases run with
  | collect allocate enumerate loop =>
    have fresh := sourceAllocation_originalFresh oldFrame allocate
    have first := sourceLnfAffectedListRun_protect (sourceLnfOverlayMemory_allocate memory allocate) fresh
      (existingObjects_trans oldFrame (allocateOwned_existingObjects allocate)) loop
    exact ⟨first.1, first.2, fresh⟩

end LNF.Reducible.DfsD3
