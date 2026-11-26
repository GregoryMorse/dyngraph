module

public import LNF.Reducible.SourceCallerCrosscheckDictionaryTypes

public section

/-! Every modeled complete caller branch derives dictionary types from
    ordinary BEFORE types and SAME actual operations, without AFTER frames. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRedSeqInsertionRun_dictionaryType {before after : OwnedHeap} {dictionary : Nat} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target : Int} {outcome : SourceRedSeqInsertionOutcome}
    (memory : SourceJointCallerMemory before layout)
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceRedSeqInsertionRun layout capture source target before after outcome) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | rejected register insert rollback cleanup =>
    have first := sourceCallerInsertionRegisterLoop_memory memory register
    have firstType := sourceCallerInsertionRegisterLoop_dictionaryType memory typed register
    have second := sourceJointCallerMemory_edge first insert
    have secondType := sourceCallerEdgeRun_dictionaryType firstType insert
    have third := (sourceRedSeqInsertionRollbackRun_result second rollback).1
    exact sourceCallerInsertionCleanupLoop_dictionaryType third (sourceRedSeqInsertionRollbackRun_dictionaryType second secondType rollback) cleanup
  | accepted register insert reads probe applyOperands apply =>
    have first := sourceCallerInsertionRegisterLoop_memory memory register
    have firstType := sourceCallerInsertionRegisterLoop_dictionaryType memory typed register
    have second := sourceJointCallerMemory_edge first insert
    have secondType := sourceCallerEdgeRun_dictionaryType firstType insert
    have third := (sourceRedSeqInsertionProbeRun_result second reads probe).1
    exact sourceLnfInsertionCallbackRun_dictionaryType third.storage third.lnf
      (sourceRedSeqInsertionProbeRun_dictionaryType second secondType probe) apply
  | applyError register insert reads probe applyOperands apply =>
    have first := sourceCallerInsertionRegisterLoop_memory memory register
    have firstType := sourceCallerInsertionRegisterLoop_dictionaryType memory typed register
    have second := sourceJointCallerMemory_edge first insert
    have secondType := sourceCallerEdgeRun_dictionaryType firstType insert
    have third := (sourceRedSeqInsertionProbeRun_result second reads probe).1
    exact sourceLnfInsertionCallbackRun_dictionaryType third.storage third.lnf
      (sourceRedSeqInsertionProbeRun_dictionaryType second secondType probe) apply
  | falsePositive register insert reads probe restore crosscheck =>
    have first := sourceCallerInsertionRegisterLoop_memory memory register
    have firstType := sourceCallerInsertionRegisterLoop_dictionaryType memory typed register
    have second := sourceJointCallerMemory_edge first insert
    have secondType := sourceCallerEdgeRun_dictionaryType firstType insert
    have third := (sourceRedSeqInsertionProbeRestore_data second reads probe restore).1
    exact sourceCrosscheckInsertionRun_dictionaryType third
      (sourceDfsRestore_dictionaryType (sourceRedSeqInsertionProbeRun_dictionaryType second secondType probe) restore) crosscheck

theorem sourceRedSeqDeletionRun_dictionaryType {before after : OwnedHeap} {dictionary : Nat} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {root source target : Int} {outcome : SourceRedSeqDeletionOutcome}
    (memory : SourceJointCallerMemory before layout)
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceRedSeqDeletionRun layout capture root source target before after outcome) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | @accepted deleted bound final data childField reads remove binder cleanup =>
    have first := sourceJointCallerMemory_edge memory remove
    have firstType := sourceCallerEdgeRun_dictionaryType typed remove
    have field : readAttribute deleted.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors) := by
      obtain ⟨entries,order,treeTyped⟩ := memory.storage.core.fields.attributes
      simpa only [readAttribute,sourceCallerEdgeRun_nonSetFrame remove _ _ treeTyped trivial] using childField
    have second := (sourceRedSeqDeletionBinderRun_result first field (sourceCallerEdgeRun_dfsReads reads remove) binder).1
    exact sourceCallerDeletionCleanupLoop_dictionaryType second (sourceRedSeqDeletionBinderRun_dictionaryType first firstType binder) cleanup
  | caught reads remove binder reinsert crosscheck =>
    have first := sourceJointCallerMemory_edge memory remove
    have firstType := sourceCallerEdgeRun_dictionaryType typed remove
    have second := (sourceRedSeqDeletionBinderRun_rejectedResult first (sourceCallerEdgeRun_dfsReads reads remove) binder).1
    have secondType := sourceRedSeqDeletionBinderRun_dictionaryType first firstType binder
    exact sourceCrosscheckDeletionRun_dictionaryType (sourceJointCallerMemory_edge second reinsert)
      (sourceCallerEdgeRun_dictionaryType secondType reinsert) crosscheck

end LNF.Reducible.DfsD3
