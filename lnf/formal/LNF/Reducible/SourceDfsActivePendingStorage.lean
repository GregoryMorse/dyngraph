module

public import LNF.Reducible.SourceDfsActivePrivateStatements

public section

/-! Existing literal pending entries derive maintained history using source
    memory already constructed by the reachable prefix. Frame owners at later
    writes follow actual owner-stable writes and fresh copy allocations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem sourceEntryStart_sourceHistory [DecidableEq N] {layout : SourceLoopLayout N} {root target : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree : HybridTree N} {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)} {mode : Bool}
    (storage : MaintainedBackendStorage before.storage layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceLoopMemory layout root target successors before env tree (top :: rest))
    (frameRead : env "f" = some (.reference top.address))
    (nodeRead : env "u" = some (.integer (layout.children.label top.frame.node)))
    (run : SourceEntryStartRun before.storage env mode after next) :
    SourceMaintainedHistory layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph before.storage after := by
  cases run with
  | @start visited timestamp flagged next visit time flag =>
    have visits := sourceVisitedStatement_maintainedHistory (tree := layout.children.tree)
      (children := layout.children.dictionary) (intervals := layout.intervals) (reverse := layout.reverse) (graph := layout.graph) visit
    have visitedMemory := sourceLoopMemory_visit memory nodeRead visit
    have optional := (sourceEntryTimestamp_projection top.frame.node target visitedMemory.clock
      nodeRead visitedMemory.bindings.target time).2.1
    have times := optionalTimestampRun_maintainedHistory (maintainedHistory_projection storage visits) optional
    obtain ⟨timestampMemory, locals⟩ := sourceLoopMemory_entryTimestamp visitedMemory nodeRead time
    have nextFrame := (locals "f" (by decide)).trans frameRead
    have topMemory := memory.privateState.stack.frames top (by simp)
    exact sourceMaintainedHistory_trans (sourceMaintainedHistory_ofPrimitives (maintainedBackendHistory_trans visits times))
      (sourceModeStatement_sourceHistory nextFrame topMemory.owned flag)

theorem sourceEntryStart_owners {before after : OwnedHeap} {env next : Environment} {mode : Bool}
    (run : SourceEntryStartRun before env mode after next) : after.owners = before.owners := by
  cases run
  rfl

theorem heapMutableClear_owners [DecidableEq N] {before after : OwnedHeap} {layout : ChildLayout N}
    {root node : N} {address index : Nat} {tree result : HybridTree N}
    (run : HeapMutableClearRun layout root node address index before tree after result) :
    after.owners = before.owners := by
  induction run with
  | done => rfl
  | step read remove rest ih => exact ih

theorem heapChildCopy_maintainedHistory {before after : OwnedHeap} {tree children intervals reverse graph token address : Nat}
    {receiver : Value} {node : Int} {values : List Value}
    (run : HeapChildCopyRun before receiver node token address values after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | copy read allocate => exact .allocate allocate (.done _)

theorem heapGraphCopy_maintainedHistory {before after : OwnedHeap} {tree children intervals reverse graph address : Nat}
    {env : Environment} {node : Int} {values : List Value}
    (run : HeapGraphCopyRun before env node address values after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | copy referenceRead cellRead setRead allocate => exact .allocate allocate (.done _)

theorem heapChildCopy_oldOwner {before after : OwnedHeap} {token address oldAddress : Nat}
    {receiver : Value} {node : Int} {values : List Value} {role : StorageRole}
    (live : StorageLive before) (owned : before.owners oldAddress = some role)
    (run : HeapChildCopyRun before receiver node token address values after) : after.owners oldAddress = some role := by
  cases run with
  | copy read allocate => exact (allocateOwned_old_frame live owned allocate).2.trans owned

theorem heapGraphCopy_oldOwner {before after : OwnedHeap} {address oldAddress : Nat}
    {env : Environment} {node : Int} {values : List Value} {role : StorageRole}
    (live : StorageLive before) (owned : before.owners oldAddress = some role)
    (run : HeapGraphCopyRun before env node address values after) : after.owners oldAddress = some role := by
  cases run with
  | copy referenceRead cellRead setRead allocate => exact (allocateOwned_old_frame live owned allocate).2.trans owned

theorem sourcePendingEntry_sourceHistory [DecidableEq N] {layout : SourceLoopLayout N} {root target node : N}
    {successors : N → List N} {before : HeapHybridState N} {after : OwnedHeap} {env next : Environment}
    {tree result : HybridTree N} {slots : List (PrivateFrameSlot N)}
    (storage : MaintainedBackendStorage before.storage layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceLoopMemory layout root target successors before env tree slots)
    (run : SourcePendingEntryRun layout root node before.storage env tree after next result) :
    SourceMaintainedHistory layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph before.storage after := by
  cases run with
  | @tree head next started copied heap address values continues header pending start copy children =>
    cases slots with
    | nil =>
      simp [sourceLoopHeader, memory.bindings.stack, bindHybridTop, arrayLastRead,
        memory.privateState.stack.array, privateStackValues] at header
    | cons top rest =>
      obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
      have starts := sourceEntryStart_sourceHistory storage headMemory frameRead nodeRead start
      have startedStorage := sourceMaintainedHistory_projection storage starts
      obtain ⟨startedMemory, guard, nextFrame, nextNode⟩ := sourceEntryStart_projection headMemory frameRead nodeRead start
      have topMemory := headMemory.privateState.stack.frames top (by simp)
      have startedOwner : started.owners top.address = some privateFrameRole := by
        rw [sourceEntryStart_owners start]; exact topMemory.owned
      have copiedOwner := heapChildCopy_oldOwner startedStorage.core.live startedOwner copy
      have copies : MaintainedBackendHistory layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph started copied :=
        heapChildCopy_maintainedHistory copy
      exact sourceMaintainedHistory_trans starts (sourceMaintainedHistory_trans (sourceMaintainedHistory_ofPrimitives copies)
        (sourceChildrenStatement_sourceHistory nextFrame copiedOwner children))
  | @graph head next started cleared copied result heap captureAddress address values continues header pending start capture clear nonRoot copy children =>
    cases slots with
    | nil =>
      simp [sourceLoopHeader, memory.bindings.stack, bindHybridTop, arrayLastRead,
        memory.privateState.stack.array, privateStackValues] at header
    | cons top rest =>
      obtain ⟨headMemory, frameRead, nodeRead⟩ := sourceLoopHeader_projection memory header
      have starts := sourceEntryStart_sourceHistory storage headMemory frameRead nodeRead start
      have startedStorage := sourceMaintainedHistory_projection storage starts
      obtain ⟨startedMemory, guard, nextFrame, nextNode⟩ := sourceEntryStart_projection headMemory frameRead nodeRead start
      have clears := heapMutableClearRun_maintainedHistory startedStorage clear
      have clearedStorage := maintainedHistory_projection startedStorage clears
      have topMemory := headMemory.privateState.stack.frames top (by simp)
      have clearedOwner : cleared.owners top.address = some privateFrameRole := by
        rw [heapMutableClear_owners clear, sourceEntryStart_owners start]; exact topMemory.owned
      have copiedOwner := heapGraphCopy_oldOwner clearedStorage.core.live clearedOwner copy
      have copies : MaintainedBackendHistory layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph cleared copied :=
        heapGraphCopy_maintainedHistory copy
      exact sourceMaintainedHistory_trans starts
        (sourceMaintainedHistory_trans (sourceMaintainedHistory_ofPrimitives (maintainedBackendHistory_trans clears copies))
          (sourceChildrenStatement_sourceHistory nextFrame copiedOwner children))

end LNF.Reducible.DfsD3
