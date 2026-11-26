module

public import LNF.Reducible.SourceFreshLnfNodeRecovery

public section

/-! Fresh graph dictionary keys and all five LNF fields recover across SAME
    single-node registration/reject/cleanup block. Intervening graph/LNF frames
    come from actual DFS, callback and mutable crosscheck operations. Tree,
    clock and original-set/domain clauses are NOT inferred from key recovery. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceGraphCellStore_otherObject {before after : OwnedHeap} {dictionary cell address : Nat} {key : Int} {values : List Value} {object : Object}
    (typed : before.heap address = some object) (different : address ≠ dictionary)
    (run : SourceGraphCellStoreRun dictionary key cell values before after) : after.heap address = before.heap address := by
  cases run with
  | store allocate assign =>
    exact (dictionaryWrite_addressFrame assign different).trans (allocateOwned_existingObjects allocate _ _ typed)

theorem sourceGraphCellStore_fresh_object {before after : OwnedHeap} {dictionary cell : Nat} {key : Int} {values : List Value}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap dictionary = some (.dictionary entries order)) (absent : entries key = none)
    (run : SourceGraphCellStoreRun dictionary key cell values before after) :
    after.heap dictionary = some (.dictionary (fun current => if current = key then some (.reference cell) else entries current) (order ++ [key])) := by
  cases run with
  | @store allocated afterHeap allocate assign =>
    have frame := allocateOwned_existingObjects allocate _ _ typed
    simpa only [absent,ite_eq_left] using dictionaryWrite_dictionary allocated.heap afterHeap dictionary entries order key (.reference cell) (frame.trans typed) assign

theorem sourceCallerInsertionRegisterRun_graphTail {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node : Int}
    (memory : SourceJointCallerMemory before layout) (run : SourceCallerInsertionRegisterRun layout node before after) :
    ∃ first prepared successor predecessor,
      SourceGraphCellStoreRun layout.successors node successor [] before first ∧
      SourceGraphCellStoreRun layout.predecessors node predecessor [] first prepared ∧
      SourceJointCallerMemory prepared layout ∧ GraphPayloadFrame prepared after := by
  cases run with
  | register succ pred operands dfs lnf =>
    have first := sourceJointCallerMemory_graphMutation memory (Or.inl rfl) (.freshEmpty succ)
    have second := sourceJointCallerMemory_graphMutation first (Or.inr rfl) (.freshEmpty pred)
    have dfsFrame := sourceAddNodeDfs_graphFrame (callerGraphStorage_successors second.storage) dfs
    have dfsMemory := sourceJointCallerMemory_dfsAddNode second dfs
    have lnfFrame := (sourceLnfMaintainedWriteHistory_result dfsMemory.storage dfsMemory.lnf (sourceLnfAddNodeRun_history dfsMemory.lnf lnf)).2.2
    exact ⟨_,_,_,_,succ,pred,second,graphPayloadFrame_trans dfsFrame (sourceLnfOutsideFrame_graphPayload lnfFrame)⟩

theorem sourceCallerInsertionCleanupRun_graphTail {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node : Int}
    (memory : SourceJointCallerMemory before layout) (run : SourceCallerInsertionCleanupRun layout node before after) :
    ∃ first second,
      dictionaryDelete before.heap (.reference layout.successors) node = some first ∧
      dictionaryDelete first (.reference layout.predecessors) node = some second ∧
      SourceJointCallerMemory ⟨second,before.owners⟩ layout ∧ GraphPayloadFrame ⟨second,before.owners⟩ after := by
  cases run with
  | cleanup succ pred operands dfs lnf =>
    have first := sourceJointCallerMemory_graphMutation memory (Or.inl rfl) (.deleteKey succ)
    have second := sourceJointCallerMemory_graphMutation (before := ⟨_,before.owners⟩) first (Or.inr rfl) (.deleteKey pred)
    have dfsFrame := sourceRemoveNodeDfs_graphFrame (callerGraphStorage_successors second.storage) dfs
    have dfsMemory := sourceJointCallerMemory_dfsRemoveNode (before := ⟨_,before.owners⟩) second dfs
    have lnfFrame := (sourceLnfMaintainedWriteHistory_result dfsMemory.storage dfsMemory.lnf (sourceLnfRemoveNodeCallRun_history dfsMemory.lnf lnf)).2.2
    exact ⟨_,_,succ,pred,second,graphPayloadFrame_trans dfsFrame (sourceLnfOutsideFrame_graphPayload lnfFrame)⟩

theorem sourceCallerSingleFreshReject_graphKeys {before registered inserted withdrawn after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {node source target : Int} {data : DfsSnapshotPayload}
    {successors predecessors : Int → Option Value} {successorOrder predecessorOrder : List Int}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (succTyped : before.heap layout.successors = some (.dictionary successors successorOrder))
    (predTyped : before.heap layout.predecessors = some (.dictionary predecessors predecessorOrder))
    (succAbsent : successors node = none) (predAbsent : predecessors node = none)
    (succOrderAbsent : node ∉ successorOrder) (predOrderAbsent : node ∉ predecessorOrder)
    (register : SourceCallerInsertionRegisterRun layout node before registered)
    (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target registered inserted)
    (rollback : SourceRedSeqInsertionRollbackRun layout capture source target data inserted withdrawn)
    (cleanup : SourceCallerInsertionCleanupRun layout node withdrawn after) :
    after.heap layout.successors = before.heap layout.successors ∧ after.heap layout.predecessors = before.heap layout.predecessors := by
  obtain ⟨first,prepared,successor,predecessor,succStore,predStore,preparedMemory,registerFrame⟩ := sourceCallerInsertionRegisterRun_graphTail memory register
  have firstPred := sourceGraphCellStore_otherObject predTyped (Ne.symm different) succStore
  have firstSuccTyped := sourceGraphCellStore_fresh_object succTyped succAbsent succStore
  have predSucc := sourceGraphCellStore_otherObject firstSuccTyped different predStore
  have secondPredTyped := sourceGraphCellStore_fresh_object (firstPred.trans predTyped) predAbsent predStore
  have tailSucc := (registerFrame layout.successors graphDictionaryRole preparedMemory.storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  have tailPred := (registerFrame layout.predecessors graphDictionaryRole preparedMemory.storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  have registeredMemory := sourceCallerInsertionRegisterRun_memory memory register
  have reads := sourceCallerEdgeRun_beforeDfsReads (sourceRedSeqInsertionRollbackRun_beforeReads rollback) insert
  have restored := sourceRedSeqInsertionRollbackRun_beforeEdgeData registeredMemory reads insert rollback
  obtain ⟨firstDeleted,secondDeleted,deleteSucc,deletePred,deletedMemory,cleanupFrame⟩ := sourceCallerInsertionCleanupRun_graphTail restored.1 cleanup
  have originalSucc : firstDeleted layout.successors = before.heap layout.successors := by
    cases succStore with
    | store allocate assign =>
      have allocationFrame := allocateOwned_existingObjects allocate _ _ succTyped
      exact (dictionaryWrite_delete_fresh_object (allocationFrame.trans succTyped) succAbsent succOrderAbsent assign
        (restored.2.2.2.2.1.trans (tailSucc.trans predSucc)) deleteSucc).trans allocationFrame
  have originalPred : secondDeleted layout.predecessors = before.heap layout.predecessors := by
    have firstDeleteFrame := dictionaryDelete_addressFrame deleteSucc (Ne.symm different)
    cases predStore with
    | store allocate assign =>
      have allocationFrame := allocateOwned_existingObjects allocate _ _ (firstPred.trans predTyped)
      exact (dictionaryWrite_delete_fresh_object (allocationFrame.trans (firstPred.trans predTyped)) predAbsent predOrderAbsent assign
        (firstDeleteFrame.trans (restored.2.2.2.2.2.trans tailPred)) deletePred).trans (allocationFrame.trans firstPred)
  have finalSucc := (cleanupFrame layout.successors graphDictionaryRole deletedMemory.storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  have finalPred := (cleanupFrame layout.predecessors graphDictionaryRole deletedMemory.storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  exact ⟨finalSucc.trans ((dictionaryDelete_addressFrame deletePred different).trans originalSucc),finalPred.trans originalPred⟩

theorem sourceJointCallerConstructor_singleFreshReject_keys {origin initialized before registered inserted withdrawn after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {root node source target : Int} {capture : SourceLnfClosureCapture} {data : DfsSnapshotPayload}
    {headers types successors predecessors : Int → Option Value} {headerOrder typeOrder successorOrder predecessorOrder : List Int}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout root origin initialized)
    (updates : SourceJointCallerWholeInsertionHistory layout initialized before)
    (headerTyped : before.heap layout.lnf.headers = some (.dictionary headers headerOrder))
    (typeTyped : before.heap layout.lnf.types = some (.dictionary types typeOrder))
    (succTyped : before.heap layout.successors = some (.dictionary successors successorOrder))
    (predTyped : before.heap layout.predecessors = some (.dictionary predecessors predecessorOrder))
    (headerAbsent : headers node = none) (typeAbsent : types node = none)
    (succAbsent : successors node = none) (predAbsent : predecessors node = none)
    (headerOrderAbsent : node ∉ headerOrder) (typeOrderAbsent : node ∉ typeOrder)
    (succOrderAbsent : node ∉ successorOrder) (predOrderAbsent : node ∉ predecessorOrder)
    (register : SourceCallerInsertionRegisterRun layout node before registered)
    (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target registered inserted)
    (rollback : SourceRedSeqInsertionRollbackRun layout capture source target data inserted withdrawn)
    (cleanup : SourceCallerInsertionCleanupRun layout node withdrawn after) :
    SourceJointCallerMemory after layout ∧ SourceLnfStateFrame before after layout.lnf ∧
      after.heap layout.successors = before.heap layout.successors ∧ after.heap layout.predecessors = before.heap layout.predecessors := by
  have memory := sourceJointCallerConstructorWholeInsertion_current live init updates
  have lnf := sourceCallerSingleFreshReject_lnfFields memory headerTyped typeTyped headerAbsent typeAbsent
    headerOrderAbsent typeOrderAbsent register insert rollback cleanup
  have graph := sourceCallerSingleFreshReject_graphKeys memory (Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2)
    succTyped predTyped succAbsent predAbsent succOrderAbsent predOrderAbsent register insert rollback cleanup
  exact ⟨lnf.1,lnf.2,graph.1,graph.2⟩

end LNF.Reducible.DfsD3
