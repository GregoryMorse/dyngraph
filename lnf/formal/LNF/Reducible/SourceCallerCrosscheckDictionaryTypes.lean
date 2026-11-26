module

public import LNF.Reducible.SourceCallerEndpointDictionaryTypes

public section

/-! Actual capture/probe/oracle/restore/verdict dictionary types. Contents
    may change throughout; current memory follows the SAME transitions. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRedSeqInsertionProbeRun_dictionaryType {before after : OwnedHeap} {dictionary : Nat} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target : Int} {snapshot : DfsRestoreInputs} {accepted : Bool}
    (memory : SourceJointCallerMemory before layout)
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceRedSeqInsertionProbeRun layout capture source target snapshot before after accepted) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | probe save dfsOperands dfs lnfOperands callback =>
    have first := sourceJointCallerMemory_snapshot memory save
    have second := sourceJointCallerMemory_insertionDfs first dfs
    exact sourceLnfInsertionCallbackRun_dictionaryType second.storage second.lnf
      (sourceCallerInsertionDfsRun_dictionaryType first.storage (sourceDfsSnapshot_dictionaryType typed save) dfs) callback

theorem sourceCrosscheckInsertionPrefixRun_dictionaryType {before after : OwnedHeap} {dictionary : Nat} {layout : SourceRedSeqStateLayout}
    {source target : Int} {verdict : Bool}
    (memory : SourceJointCallerMemory before layout)
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceCrosscheckInsertionPrefixRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse layout.successors layout.predecessors source target before after verdict) :
    SourceJointCallerMemory after layout ∧ (∃ entries order, after.heap dictionary = some (.dictionary entries order)) := by
  cases run with
  | replay save probe oracle restore =>
    have first := sourceJointCallerMemory_snapshot memory save
    have firstType := sourceDfsSnapshot_dictionaryType typed save
    have second := sourceJointCallerMemory_insertionDfs first probe
    have secondType := sourceCallerInsertionDfsRun_dictionaryType first.storage firstType probe
    have effect := sourceOfflineTarjanRun_memory second.storage.core.live oracle
    have third := (sourceJointCallerMemory_private second effect).1
    exact ⟨sourceJointCallerMemory_restore third restore,
      sourceDfsRestore_dictionaryType (existingObjectFrame_dictionaryType secondType effect.objects) restore⟩

theorem sourceCrosscheckInsertionRun_dictionaryType {before after : OwnedHeap} {dictionary : Nat} {layout : SourceRedSeqStateLayout}
    {source target : Int} {outcome : SourceCrosscheckOutcome}
    (memory : SourceJointCallerMemory before layout)
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceCrosscheckInsertionRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse layout.successors layout.predecessors source target before after outcome) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | check replay finish =>
    have first := sourceCrosscheckInsertionPrefixRun_dictionaryType memory typed replay
    exact existingObjectFrame_dictionaryType first.2 (sourceCrosscheckVerdictRun_memory first.1.storage.core.live finish).objects

theorem sourceCrosscheckDeletionPrefixRun_dictionaryType {before after : OwnedHeap} {dictionary : Nat} {layout : SourceRedSeqStateLayout}
    {source target : Int} {verdict : Bool}
    (memory : SourceJointCallerMemory before layout)
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceCrosscheckDeletionPrefixRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse layout.successors layout.predecessors source target before after verdict) :
    SourceJointCallerMemory after layout ∧ (∃ entries order, after.heap dictionary = some (.dictionary entries order)) := by
  cases run with
  | @replay captured deleted probed checked restored final verdict snapshot tuple childTemporary intervalTemporary save remove probe oracle restore reinsert =>
    have first := sourceJointCallerMemory_snapshot memory save
    have firstType := sourceDfsSnapshot_dictionaryType typed save
    have field : readAttribute captured.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors) := by
      have old := sourceDfsSnapshot_childField save
      obtain ⟨entries,order,treeTyped⟩ := memory.storage.core.fields.attributes
      simpa only [readAttribute,sourceDfsSnapshot_existingFrame save _ _ treeTyped] using old
    have second := sourceJointCallerMemory_edge first remove
    have secondType := sourceCallerEdgeRun_dictionaryType firstType remove
    have currentField : readAttribute deleted.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors) := by
      obtain ⟨entries,order,treeTyped⟩ := first.storage.core.fields.attributes
      simpa only [readAttribute,sourceCallerEdgeRun_nonSetFrame remove _ _ treeTyped trivial] using field
    have third := (sourceJointCallerMemory_deletionDfs second currentField probe).1
    have thirdType := sourceDeletionWhole_dictionaryType second.storage secondType probe
    have effect := sourceOfflineTarjanRun_memory third.storage.core.live oracle
    have fourth := (sourceJointCallerMemory_private third effect).1
    have fifth := sourceJointCallerMemory_restore fourth restore
    exact ⟨sourceJointCallerMemory_edge fifth reinsert,
      sourceCallerEdgeRun_dictionaryType
        (sourceDfsRestore_dictionaryType (existingObjectFrame_dictionaryType thirdType effect.objects) restore) reinsert⟩

theorem sourceCrosscheckDeletionRun_dictionaryType {before after : OwnedHeap} {dictionary : Nat} {layout : SourceRedSeqStateLayout}
    {source target : Int} {outcome : SourceCrosscheckOutcome}
    (memory : SourceJointCallerMemory before layout)
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceCrosscheckDeletionRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse layout.successors layout.predecessors source target before after outcome) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | check replay finish =>
    have first := sourceCrosscheckDeletionPrefixRun_dictionaryType memory typed replay
    exact existingObjectFrame_dictionaryType first.2 (sourceCrosscheckVerdictRun_memory first.1.storage.core.live finish).objects

theorem sourceRedSeqInsertionRollbackRun_dictionaryType {before after : OwnedHeap} {dictionary : Nat} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target : Int} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout)
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceRedSeqInsertionRollbackRun layout capture source target data before after) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | rollback reads probe restore crosscheck withdraw =>
    have restored := (sourceRedSeqInsertionProbeRestore_data memory reads probe restore).1
    have restoredType := sourceDfsRestore_dictionaryType (sourceRedSeqInsertionProbeRun_dictionaryType memory typed probe) restore
    exact sourceCallerEdgeRun_dictionaryType (sourceCrosscheckInsertionRun_dictionaryType restored restoredType crosscheck) withdraw

end LNF.Reducible.DfsD3
