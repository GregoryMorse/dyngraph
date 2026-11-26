module

public import LNF.Reducible.SourceDfsDeletionCursorMemory

public section

/-! Actual deletion primitive effects protect saved payloads through derived
    receivers. Native array history transports frame metadata only. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure DeletionPrivateMemory (state : OwnedHeap) (ci vc visited stack : Nat) : Prop where
  ciOwned : state.owners ci = some privateWindowRole
  vcOwned : state.owners vc = some (.privateStorage 24)
  visitedOwned : state.owners visited = some privateVisitedRole
  stackOwned : state.owners stack = some (.privateStorage 22)

theorem deletionPrivateMemory_owners {before after : OwnedHeap} {ci vc visited stack : Nat}
    (memory : DeletionPrivateMemory before ci vc visited stack)
    (transport : ∀ address role, before.owners address = some role → after.owners address = some role) : DeletionPrivateMemory after ci vc visited stack :=
  ⟨transport _ _ memory.ciOwned, transport _ _ memory.vcOwned, transport _ _ memory.visitedOwned, transport _ _ memory.stackOwned⟩

theorem snapshotVisitedInsert_frame {before : OwnedHeap} {after : Heap} {visited : Nat} {node : Int}
    (owned : before.owners visited = some privateVisitedRole)
    (run : visitedInsert before.heap (.reference visited) (.integer node) = some after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  have actual := run
  cases typed : before.heap visited <;> simp [visitedInsert, typed] at run
  rename_i object
  cases object <;> try simp at run
  exact snapshotPayloadFrame_role (visitedInsert_roleFrame typed owned actual) (by simp [SnapshotPayloadRegion, privateVisitedRole])

theorem snapshotNativeSet_frame {before : OwnedHeap} {after : Heap} {address : Nat} {role : StorageRole} {method : NativeGraphSetMethod} {node : Int}
    (owned : before.owners address = some role) (excluded : ¬ SnapshotPayloadRegion role)
    (run : SourceNativeGraphSetRun method before.heap (.reference address) node after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  cases run with
  | addPresent => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | discardAbsent => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | addFresh => exact snapshotPayloadFrame_role (replaceOwned_roleFrame _ owned) excluded
  | removePresent => exact snapshotPayloadFrame_role (replaceOwned_roleFrame _ owned) excluded
  | discardPresent => exact snapshotPayloadFrame_role (replaceOwned_roleFrame _ owned) excluded

theorem timestampRun_snapshotFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph index : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : TimestampHeapRun (.reference intervals) (.reference reverse) node index time before.heap after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  obtain ⟨clock⟩ := storage.core.clock
  cases run with
  | @write middle finalHeap cell lookup slot reverseWrite =>
    obtain ⟨address, reference, owned⟩ := clock.cellsOwned node cell lookup
    rw [reference] at slot
    have first := snapshotArraySet_frame owned (by simp [SnapshotPayloadRegion]) slot
    have current := maintainedStorage_array storage (arraySet_mutation slot)
    exact snapshotPayloadFrame_trans first (sourceReverseWrite_snapshotFrame current reverseWrite)

theorem optionalTimestamp_snapshotFrame {before after : OwnedHeap} {tree children intervals reverse graph index : Nat}
    {node time : Int} {enabled : Prop} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : OptionalTimestampRun (.reference intervals) (.reference reverse) node index time enabled before after) : SnapshotPayloadFrame before after := by
  cases run with
  | skip => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | write enabled actual => exact timestampRun_snapshotFrame storage actual

theorem sourceDeletionEnterClock_primitives {before after : OwnedHeap} {tree children intervals reverse graph ci vc visited : Nat}
    {node time nextTime : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDeletionEnterClockRun intervals reverse ci vc visited node time before nextTime after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | enter visit guardRead clock =>
    have first := rebuildVisitedInsert_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) visit
    exact maintainedBackendHistory_trans first (optionalTimestampRun_maintainedHistory (maintainedHistory_projection storage first) clock)

theorem sourceDeletionEnterClock_snapshotFrame {before after : OwnedHeap} {tree children intervals reverse graph ci vc visited : Nat}
    {node time nextTime : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners visited = some privateVisitedRole)
    (run : SourceDeletionEnterClockRun intervals reverse ci vc visited node time before nextTime after) : SnapshotPayloadFrame before after := by
  cases run with
  | enter visit guardRead clock =>
    have first := snapshotVisitedInsert_frame owned visit
    have visits := rebuildVisitedInsert_history (tree := tree) (children := children) (intervals := intervals) (reverse := reverse) (graph := graph) visit
    exact snapshotPayloadFrame_trans first (optionalTimestamp_snapshotFrame (maintainedHistory_projection storage visits) clock)

theorem sourceDeletionExitClock_snapshotFrame {before after : OwnedHeap} {tree children intervals reverse graph ci : Nat}
    {node time nextTime : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners ci = some privateWindowRole)
    (run : SourceDeletionExitClockRun intervals reverse ci node time before nextTime after) : SnapshotPayloadFrame before after := by
  cases run with
  | skip => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | @write timestamped finalHeap guardRead clock lowWrite =>
    have first := timestampRun_snapshotFrame storage clock
    have second := snapshotArraySet_frame (before := ⟨timestamped, before.owners⟩) owned (by simp [SnapshotPayloadRegion, privateWindowRole]) lowWrite
    exact snapshotPayloadFrame_trans first second

theorem sourceDeletionClear_snapshotFrame {heap after : Heap} {owners : StorageOwners} {tree children intervals reverse graph array index : Nat} {node root : Int}
    (storage : MaintainedBackendStorage ⟨heap, owners⟩ tree children intervals reverse graph)
    (succField : readAttribute heap (.reference tree) "succ" = some (.reference children))
    (run : SourceDeletionClearRun tree node root array index heap after) : SnapshotPayloadFrame ⟨heap, owners⟩ ⟨after, owners⟩ := by
  induction run with
  | done => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | step read remove tail ih =>
    have first := sourceTreeRemoveEdge_snapshotFrame storage succField remove
    have history := sourceTreeRemoveEdge_history storage remove
    exact snapshotPayloadFrame_trans first (ih (maintainedHistory_projection storage history) (sourcePrimitiveHistory_succField storage succField history))

theorem sourceDeletionIteratorCreate_snapshotFrame {before after : OwnedHeap} {tree graph reverse vc : Nat} {node : Int} {candidates : Bool} {cursor : Value}
    (live : StorageLive before)
    (run : SourceDeletionIteratorCreateRun candidates tree graph reverse vc node before cursor after) : SnapshotPayloadFrame before after := by
  cases run with
  | native source typed allocate => exact snapshotPayloadFrame_allocate live allocate
  | reverseKeys source typed allocate => exact snapshotPayloadFrame_allocate live allocate

theorem sourceDeletionNext_snapshotFrame {before : OwnedHeap} {after : Heap} {intervals reverse : Nat} {cursor : Value} {next : Option Int}
    (owned : ∀ address, cursor = .reference address → before.owners address = some (.privateStorage 21))
    (run : SourceDeletionNextRun intervals reverse cursor before.heap next after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  cases run with
  | native mode nextRead =>
    cases cursor <;> simp [readSubscript] at mode
    rename_i address
    cases nextRead with
    | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
      exact snapshotArraySet_frame (owned address rfl) (by simp [SnapshotPayloadRegion]) advance
    | nativeDone => exact fun _ _ _ _ => ⟨rfl, rfl⟩
    | sortedYield mode yieldRead => cases mode
    | sortedDone mode receiver typed exhausted => cases mode
  | reverseKeys mode source indexRead nonnegative typed scan advance =>
    cases cursor <;> simp [readSubscript] at mode
    rename_i address
    exact snapshotArraySet_frame (owned address rfl) (by simp [SnapshotPayloadRegion]) advance

end LNF.Reducible.DfsD3
