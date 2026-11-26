module

public import LNF.Reducible.SourceDfsSnapshotProbeStatements

public section

/-! Every actual pending insertion branch protects saved PAYLOADS. Receiver
    metadata comes from prior source memory/operations, not future certificates.
    Tree-mode and graph-mode clear/copy/store retain exact source sequencing. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem heapMutableClear_snapshotFrame [DecidableEq N] {layout : ChildLayout N} {parent : Nat} {root node : N}
    {address index : Nat} {before after : OwnedHeap} {tree result : HybridTree N}
    (memory : GraphHierarchy before layout parent root tree)
    (run : HeapMutableClearRun layout root node address index before tree after result) : SnapshotPayloadFrame before after := by
  induction run with
  | done => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | step read remove rest ih =>
    have clock := treeRemoveWrite_clockFrame memory.hierarchy.children root node _ memory.rootOwner
      (graphHierarchy_parentOwner memory) memory.levelOwner remove
    have first := snapshotPayloadFrame_private (privateStorageFrame_tree clock)
    exact snapshotPayloadFrame_trans first (ih (graphHierarchy_afterRemove memory node _ _ remove))

theorem heapChildCopy_snapshotFrame {before after : OwnedHeap} {token address : Nat} {receiver : Value} {node : Int} {values : List Value}
    (live : StorageLive before) (run : HeapChildCopyRun before receiver node token address values after) : SnapshotPayloadFrame before after := by
  cases run with
  | copy read allocate => exact snapshotPayloadFrame_allocate live allocate

theorem heapGraphCopy_snapshotFrame {before after : OwnedHeap} {address : Nat} {env : Environment} {node : Int} {values : List Value}
    (live : StorageLive before) (run : HeapGraphCopyRun before env node address values after) : SnapshotPayloadFrame before after := by
  cases run with
  | copy referenceRead cellRead setRead allocate => exact snapshotPayloadFrame_allocate live allocate

theorem sourceEntryStart_snapshotFrame [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree : HybridTree N} {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)} {mode : Bool}
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (frameRead : env "f" = some (.reference top.address))
    (nodeRead : env "u" = some (.integer (layout.children.label top.frame.node)))
    (run : SourceEntryStartRun before.storage env mode after next) : SnapshotPayloadFrame before.storage after := by
  cases run with
  | start visit time flag =>
    have first := sourceVisitedStatement_snapshotFrame memory nodeRead visit
    have visitedMemory := sourceLoopMemory_visit memory nodeRead visit
    have second := snapshotPayloadFrame_private (sourceEntryTimestamp_projection top.frame.node target visitedMemory.clock
      nodeRead visitedMemory.bindings.target time).2.2
    obtain ⟨timestampMemory, locals⟩ := sourceLoopMemory_entryTimestamp visitedMemory nodeRead time
    have nextFrame := (locals "f" (by decide)).trans frameRead
    have currentOwner := (timestampMemory.privateState.stack.frames top (by simp)).owned
    have third := sourceModeStatement_snapshotFrame nextFrame currentOwner flag
    exact snapshotPayloadFrame_trans first (snapshotPayloadFrame_trans second third)

theorem sourcePendingEntry_snapshotFrame [DecidableEq N] {layout : SourceLoopLayout N} {root target node : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree result : HybridTree N} {slots : List (PrivateFrameSlot N)}
    (storage : MaintainedBackendStorage before.storage layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (run : SourcePendingEntryRun layout root node before.storage env tree after next result) : SnapshotPayloadFrame before.storage after := by
  cases run with
  | @tree head next started copied heap address values continues header pending start copy children =>
    cases slots with
    | nil => simp [sourceLoopHeader, memory.bindings.stack, bindHybridTop, arrayLastRead,
        memory.privateState.stack.array, privateStackValues] at header
    | cons top rest =>
      obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
      have first := sourceEntryStart_snapshotFrame headMemory frameRead nodeRead start
      have startedStorage := sourceMaintainedHistory_projection storage (sourceEntryStart_sourceHistory storage headMemory frameRead nodeRead start)
      obtain ⟨startedMemory, guard, nextFrame, nextNode⟩ := sourceEntryStart_projection headMemory frameRead nodeRead start
      have second := heapChildCopy_snapshotFrame startedStorage.core.live copy
      have original := (headMemory.privateState.stack.frames top (by simp)).owned
      have startedOwner : started.owners top.address = some privateFrameRole := by rw [sourceEntryStart_owners start]; exact original
      have copiedOwner := heapChildCopy_oldOwner startedStorage.core.live startedOwner copy
      have third := sourceChildrenStatement_snapshotFrame nextFrame copiedOwner children
      exact snapshotPayloadFrame_trans first (snapshotPayloadFrame_trans second third)
  | @graph head next started cleared copied result heap captureAddress address values continues header pending start capture clear nonRoot copy children =>
    cases slots with
    | nil => simp [sourceLoopHeader, memory.bindings.stack, bindHybridTop, arrayLastRead,
        memory.privateState.stack.array, privateStackValues] at header
    | cons top rest =>
      obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
      have first := sourceEntryStart_snapshotFrame headMemory frameRead nodeRead start
      have startedStorage := sourceMaintainedHistory_projection storage (sourceEntryStart_sourceHistory storage headMemory frameRead nodeRead start)
      obtain ⟨startedMemory, guard, nextFrame, nextNode⟩ := sourceEntryStart_projection headMemory frameRead nodeRead start
      have second := heapMutableClear_snapshotFrame startedMemory.hierarchy clear
      have clearedStorage := maintainedHistory_projection startedStorage (heapMutableClearRun_maintainedHistory startedStorage clear)
      have third := heapGraphCopy_snapshotFrame clearedStorage.core.live copy
      have original := (headMemory.privateState.stack.frames top (by simp)).owned
      have clearedOwner : cleared.owners top.address = some privateFrameRole := by
        rw [heapMutableClear_owners clear, sourceEntryStart_owners start]; exact original
      have copiedOwner := heapGraphCopy_oldOwner clearedStorage.core.live clearedOwner copy
      have fourth := sourceChildrenStatement_snapshotFrame nextFrame copiedOwner children
      exact snapshotPayloadFrame_trans first (snapshotPayloadFrame_trans second (snapshotPayloadFrame_trans third fourth))

end LNF.Reducible.DfsD3
