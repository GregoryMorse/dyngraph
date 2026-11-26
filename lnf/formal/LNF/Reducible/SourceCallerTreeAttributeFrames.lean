module

public import LNF.Reducible.SourceCallerCompleteGraphHistory

public section

/-! Exact Tree attribute object frame through actual endpoint registration
    and cleanup bodies/loops. Child/parent/root/clock CONTENTS may change.
    Ordinary BEFORE storage and source operations derive the frame. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerInsertionRegisterRun_attributeFrame {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node : Int}
    (memory : SourceJointCallerMemory before layout) (run : SourceCallerInsertionRegisterRun layout node before after) :
    after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  cases run with
  | register succ pred operands dfs lnf =>
    obtain ⟨entries,order,typed⟩ := memory.storage.core.fields.attributes
    have firstFrame := graphCellStore_attributeFrame typed succ
    have first := sourceJointCallerMemory_graphMutation memory (Or.inl rfl) (.freshEmpty succ)
    have secondFrame := graphCellStore_attributeFrame (firstFrame.trans typed) pred
    have second := sourceJointCallerMemory_graphMutation first (Or.inr rfl) (.freshEmpty pred)
    have thirdFrame := sourceAddNodeDfs_attributeFrame (callerGraphStorage_successors second.storage) (secondFrame.trans (firstFrame.trans typed)) dfs
    have third := sourceJointCallerMemory_dfsAddNode second dfs
    have fourth := sourceLnfMaintainedWriteHistory_result third.storage third.lnf (sourceLnfAddNodeRun_history third.lnf lnf)
    have fourthFrame := (fourth.2.2 _ _ third.storage.core.fields.owned (by simp [SourceLnfOutsideRegion])).1
    exact fourthFrame.trans (thirdFrame.trans (secondFrame.trans firstFrame))

theorem sourceCallerInsertionCleanupRun_attributeFrame {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node : Int}
    (memory : SourceJointCallerMemory before layout) (run : SourceCallerInsertionCleanupRun layout node before after) :
    after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  cases run with
  | cleanup succ pred operands dfs lnf =>
    obtain ⟨entries,order,typed⟩ := memory.storage.core.fields.attributes
    have firstFrame := dictionaryMutation_attributeObjectFrame typed (dictionaryDelete_mutation succ)
    have first := sourceJointCallerMemory_graphMutation memory (Or.inl rfl) (.deleteKey succ)
    have secondFrame := dictionaryMutation_attributeObjectFrame (firstFrame.trans typed) (dictionaryDelete_mutation pred)
    have second := sourceJointCallerMemory_graphMutation (before := ⟨_,before.owners⟩) first (Or.inr rfl) (.deleteKey pred)
    have thirdFrame := maintainedHistory_attributeFrame (secondFrame.trans (firstFrame.trans typed))
      (sourceRemoveNodeDfs_history (callerGraphStorage_successors second.storage) dfs)
    have third := sourceJointCallerMemory_dfsRemoveNode (before := ⟨_,before.owners⟩) second dfs
    have fourth := sourceLnfMaintainedWriteHistory_result third.storage third.lnf (sourceLnfRemoveNodeCallRun_history third.lnf lnf)
    have fourthFrame := (fourth.2.2 _ _ third.storage.core.fields.owned (by simp [SourceLnfOutsideRegion])).1
    exact fourthFrame.trans (thirdFrame.trans (secondFrame.trans firstFrame))

theorem sourceCallerInsertionRegisterLoop_attributeFrame {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (memory : SourceJointCallerMemory before layout) (run : SourceCallerInsertionRegisterLoop layout nodes before after) :
    after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  induction run with
  | done => rfl
  | present guard tail ih => exact ih memory
  | fresh guard head tail ih =>
    exact (ih (sourceCallerInsertionRegisterRun_memory memory head)).trans
      (sourceCallerInsertionRegisterRun_attributeFrame memory head)

theorem sourceCallerInsertionCleanupLoop_attributeFrame {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (memory : SourceJointCallerMemory before layout) (run : SourceCallerInsertionCleanupLoop layout nodes before after) :
    after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  induction run with
  | done => rfl
  | skip guard tail ih => exact ih memory
  | remove guard head tail ih =>
    exact (ih (sourceCallerInsertionCleanupRun_memory memory head)).trans
      (sourceCallerInsertionCleanupRun_attributeFrame memory head)

theorem sourceCallerDeletionCleanupLoop_attributeFrame {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {root : Int} {nodes : List Int}
    (memory : SourceJointCallerMemory before layout) (run : SourceCallerDeletionCleanupLoop layout root nodes before after) :
    after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  induction run with
  | done => rfl
  | skip guard tail ih => exact ih memory
  | remove guard head tail ih =>
    exact (ih (sourceCallerInsertionCleanupRun_memory memory head)).trans
      (sourceCallerInsertionCleanupRun_attributeFrame memory head)

end LNF.Reducible.DfsD3
