module

public import LNF.Reducible.SourceCallerTwoFreshLnfRecovery

public section

/-! Actual graph registration/cleanup dictionary contents and key order.
    Derived source frames cover DFS/LNF tails and enabled rejection crosscheck;
    graph-set contents/native enumeration and outer caller domain stay separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerInsertionRegisterRun_graphObjects {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node : Int}
    {successors predecessors : Int → Option Value} {successorOrder predecessorOrder : List Int}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (succTyped : before.heap layout.successors = some (.dictionary successors successorOrder))
    (predTyped : before.heap layout.predecessors = some (.dictionary predecessors predecessorOrder))
    (succAbsent : successors node = none) (predAbsent : predecessors node = none)
    (run : SourceCallerInsertionRegisterRun layout node before after) :
    ∃ successor predecessor,
      after.heap layout.successors = some (.dictionary (fun key => if key = node then some (.reference successor) else successors key) (successorOrder ++ [node])) ∧
      after.heap layout.predecessors = some (.dictionary (fun key => if key = node then some (.reference predecessor) else predecessors key) (predecessorOrder ++ [node])) := by
  obtain ⟨first,prepared,successor,predecessor,succStore,predStore,preparedMemory,frame⟩ := sourceCallerInsertionRegisterRun_graphTail memory run
  have firstPred := sourceGraphCellStore_otherObject predTyped (Ne.symm different) succStore
  have firstSucc := sourceGraphCellStore_fresh_object succTyped succAbsent succStore
  have predSucc := sourceGraphCellStore_otherObject firstSucc different predStore
  have secondPred := sourceGraphCellStore_fresh_object (firstPred.trans predTyped) predAbsent predStore
  have succFrame := (frame layout.successors graphDictionaryRole preparedMemory.storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  have predFrame := (frame layout.predecessors graphDictionaryRole preparedMemory.storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  exact ⟨successor,predecessor,succFrame.trans (predSucc.trans firstSucc),predFrame.trans secondPred⟩

theorem sourceCallerInsertionCleanupRun_graphObjects {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node : Int}
    {successors predecessors : Int → Option Value} {successorOrder predecessorOrder : List Int}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (succTyped : before.heap layout.successors = some (.dictionary successors successorOrder))
    (predTyped : before.heap layout.predecessors = some (.dictionary predecessors predecessorOrder))
    (run : SourceCallerInsertionCleanupRun layout node before after) :
    after.heap layout.successors = some (.dictionary (fun key => if key = node then none else successors key) (successorOrder.erase node)) ∧
    after.heap layout.predecessors = some (.dictionary (fun key => if key = node then none else predecessors key) (predecessorOrder.erase node)) := by
  obtain ⟨first,second,deleteSucc,deletePred,deletedMemory,frame⟩ := sourceCallerInsertionCleanupRun_graphTail memory run
  have succFirst : first layout.successors = some (.dictionary (fun key => if key = node then none else successors key) (successorOrder.erase node)) := by
    rw [dictionaryDelete_result succTyped deleteSucc]; exact replaceObject_at _ _ _
  have predFirst := dictionaryDelete_addressFrame deleteSucc (Ne.symm different)
  have predSecond : second layout.predecessors = some (.dictionary (fun key => if key = node then none else predecessors key) (predecessorOrder.erase node)) := by
    rw [dictionaryDelete_result (predFirst.trans predTyped) deletePred]; exact replaceObject_at _ _ _
  have succSecond := dictionaryDelete_addressFrame deletePred different
  have succFrame := (frame layout.successors graphDictionaryRole deletedMemory.storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  have predFrame := (frame layout.predecessors graphDictionaryRole deletedMemory.storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  exact ⟨succFrame.trans (succSecond.trans succFirst),predFrame.trans predSecond⟩

theorem sourceCallerTwoFreshReject_graphKeys {before first added inserted withdrawn cleaned after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {saved : DfsSnapshotPayload} {one two source target : Int}
    {successors predecessors : Int → Option Value} {successorOrder predecessorOrder : List Int}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (succTyped : before.heap layout.successors = some (.dictionary successors successorOrder))
    (predTyped : before.heap layout.predecessors = some (.dictionary predecessors predecessorOrder))
    (differentNodes : one ≠ two)
    (succOne : successors one = none) (succTwo : successors two = none)
    (predOne : predecessors one = none) (predTwo : predecessors two = none)
    (succOrderOne : one ∉ successorOrder) (succOrderTwo : two ∉ successorOrder)
    (predOrderOne : one ∉ predecessorOrder) (predOrderTwo : two ∉ predecessorOrder)
    (firstAdd : SourceCallerInsertionRegisterRun layout one before first)
    (secondAdd : SourceCallerInsertionRegisterRun layout two first added)
    (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target added inserted)
    (rollback : SourceRedSeqInsertionRollbackRun layout capture source target saved inserted withdrawn)
    (firstRemove : SourceCallerInsertionCleanupRun layout one withdrawn cleaned)
    (secondRemove : SourceCallerInsertionCleanupRun layout two cleaned after) :
    after.heap layout.successors = before.heap layout.successors ∧ after.heap layout.predecessors = before.heap layout.predecessors := by
  obtain ⟨succOneCell,predOneCell,firstSucc,firstPred⟩ := sourceCallerInsertionRegisterRun_graphObjects memory different succTyped predTyped succOne predOne firstAdd
  have firstMemory := sourceCallerInsertionRegisterRun_memory memory firstAdd
  have succCurrent : (fun key => if key = one then some (Value.reference succOneCell) else successors key) two = none := by simp [Ne.symm differentNodes,succTwo]
  have predCurrent : (fun key => if key = one then some (Value.reference predOneCell) else predecessors key) two = none := by simp [Ne.symm differentNodes,predTwo]
  obtain ⟨succTwoCell,predTwoCell,secondSucc,secondPred⟩ := sourceCallerInsertionRegisterRun_graphObjects firstMemory different firstSucc firstPred succCurrent predCurrent secondAdd
  have addedMemory := sourceCallerInsertionRegisterRun_memory firstMemory secondAdd
  have reads := sourceCallerEdgeRun_beforeDfsReads (sourceRedSeqInsertionRollbackRun_beforeReads rollback) insert
  have restored := sourceRedSeqInsertionRollbackRun_beforeEdgeData addedMemory reads insert rollback
  have firstRemoved := sourceCallerInsertionCleanupRun_graphObjects restored.1 different
    (restored.2.2.2.2.1.trans secondSucc) (restored.2.2.2.2.2.trans secondPred) firstRemove
  have cleanedMemory := sourceCallerInsertionCleanupRun_memory restored.1 firstRemove
  have secondRemoved := sourceCallerInsertionCleanupRun_graphObjects cleanedMemory different firstRemoved.1 firstRemoved.2 secondRemove
  have succContent : (fun key => if key = two then none else if key = one then none else if key = two then some (Value.reference succTwoCell)
      else if key = one then some (.reference succOneCell) else successors key) = successors := by
    funext key
    by_cases atTwo : key = two
    · subst key; simp [succTwo]
    · by_cases atOne : key = one
      · subst key; simp [atTwo,succOne]
      · simp [atTwo,atOne]
  have predContent : (fun key => if key = two then none else if key = one then none else if key = two then some (Value.reference predTwoCell)
      else if key = one then some (.reference predOneCell) else predecessors key) = predecessors := by
    funext key
    by_cases atTwo : key = two
    · subst key; simp [predTwo]
    · by_cases atOne : key = one
      · subst key; simp [atTwo,predOne]
      · simp [atTwo,atOne]
  have succResult : after.heap layout.successors = some (.dictionary successors successorOrder) := by
    simpa only [succContent,nodeClock_firstOrder_erase succOrderOne,list_append_erase_fresh succOrderTwo] using secondRemoved.1
  have predResult : after.heap layout.predecessors = some (.dictionary predecessors predecessorOrder) := by
    simpa only [predContent,nodeClock_firstOrder_erase predOrderOne,list_append_erase_fresh predOrderTwo] using secondRemoved.2
  exact ⟨succResult.trans succTyped.symm,predResult.trans predTyped.symm⟩

end LNF.Reducible.DfsD3
