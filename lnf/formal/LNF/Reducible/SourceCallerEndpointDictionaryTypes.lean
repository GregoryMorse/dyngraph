module

public import LNF.Reducible.SourceCallerConstructorDictionaryTypes

public section

/-! Dictionary types through actual endpoint bodies and ordered loops. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerInsertionRegisterRun_dictionaryType {before after : OwnedHeap} {dictionary : Nat} {layout : SourceRedSeqStateLayout} {node : Int}
    (memory : SourceJointCallerMemory before layout)
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceCallerInsertionRegisterRun layout node before after) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | register succ pred operands dfs lnf =>
    have first := sourceJointCallerMemory_graphMutation memory (Or.inl rfl) (.freshEmpty succ)
    have second := sourceJointCallerMemory_graphMutation first (Or.inr rfl) (.freshEmpty pred)
    have third := sourceJointCallerMemory_dfsAddNode second dfs
    exact sourceLnfMaintainedWriteHistory_dictionaryType
      (sourceCallerAddNodeDfs_dictionaryType (graphCellStore_dictionaryType (graphCellStore_dictionaryType typed succ) pred) dfs)
      (sourceLnfAddNodeRun_history third.lnf lnf)

theorem sourceCallerInsertionCleanupRun_dictionaryType {before after : OwnedHeap} {dictionary : Nat} {layout : SourceRedSeqStateLayout} {node : Int}
    (memory : SourceJointCallerMemory before layout)
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceCallerInsertionCleanupRun layout node before after) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | cleanup succ pred operands dfs lnf =>
    have first := sourceJointCallerMemory_graphMutation memory (Or.inl rfl) (.deleteKey succ)
    have second := sourceJointCallerMemory_graphMutation (before := ⟨_,before.owners⟩) first (Or.inr rfl) (.deleteKey pred)
    have third := sourceJointCallerMemory_dfsRemoveNode (before := ⟨_,before.owners⟩) second dfs
    exact sourceLnfMaintainedWriteHistory_dictionaryType
      (maintainedHistory_dictionaryType
        (dictionaryType_dictionaryMutation (dictionaryType_dictionaryMutation typed (dictionaryDelete_mutation succ)) (dictionaryDelete_mutation pred))
        (sourceRemoveNodeDfs_history (callerGraphStorage_successors second.storage) dfs))
      (sourceLnfRemoveNodeCallRun_history third.lnf lnf)

theorem sourceCallerInsertionRegisterLoop_dictionaryType {before after : OwnedHeap} {dictionary : Nat} {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (memory : SourceJointCallerMemory before layout) (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order)) (run : SourceCallerInsertionRegisterLoop layout nodes before after) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  induction run with
  | done => exact typed
  | present guard tail ih => exact ih memory typed
  | fresh guard head tail ih =>
    exact ih (sourceCallerInsertionRegisterRun_memory memory head) (sourceCallerInsertionRegisterRun_dictionaryType memory typed head)

theorem sourceCallerInsertionCleanupLoop_dictionaryType {before after : OwnedHeap} {dictionary : Nat} {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (memory : SourceJointCallerMemory before layout) (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order)) (run : SourceCallerInsertionCleanupLoop layout nodes before after) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  induction run with
  | done => exact typed
  | skip guard tail ih => exact ih memory typed
  | remove guard head tail ih =>
    exact ih (sourceCallerInsertionCleanupRun_memory memory head) (sourceCallerInsertionCleanupRun_dictionaryType memory typed head)

theorem sourceCallerDeletionCleanupLoop_dictionaryType {before after : OwnedHeap} {dictionary : Nat} {layout : SourceRedSeqStateLayout} {root : Int} {nodes : List Int}
    (memory : SourceJointCallerMemory before layout) (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order)) (run : SourceCallerDeletionCleanupLoop layout root nodes before after) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  induction run with
  | done => exact typed
  | skip guard tail ih => exact ih memory typed
  | remove guard head tail ih =>
    exact ih (sourceCallerInsertionCleanupRun_memory memory head) (sourceCallerInsertionCleanupRun_dictionaryType memory typed head)

end LNF.Reducible.DfsD3
