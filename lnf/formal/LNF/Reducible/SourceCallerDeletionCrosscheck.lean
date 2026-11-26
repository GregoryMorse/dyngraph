module

public import LNF.Reducible.SourceCallerDeletionCleanup

public section

/-! Enabled rejection crosscheck: actual replay remove/probe/oracle/restore/
    reinsert/verdict. Derive memory and graph domain through SAME operations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceJointCallerMemory_private {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (memory : SourceJointCallerMemory before layout) (effects : SourceOfflinePrivateMemory before after) :
    SourceJointCallerMemory after layout ∧ GraphPayloadFrame before after := by
  have frame := sourceLnfPrivateMemory_payloadFrame memory.storage.core.live effects
  have tuple := frame _ _ memory.tupleOwned (by simp [SnapshotPayloadRegion])
  have graph : GraphPayloadFrame before after := by
    intro address role owned member
    obtain ⟨object,typed⟩ := memory.storage.core.live address role owned
    exact ⟨effects.objects _ _ typed,(effects.owners _ _ owned).trans owned.symm⟩
  exact ⟨⟨sourceLnfPrivateMemory_callerStorage memory.storage effects,
      sourceCallerDfsTupleMemory_afterPayloadFrame memory.dfsTuple frame,
      sourceLnfStateMemory_afterFrame memory.lnf (sourceLnfStateMemory_payloadFrame memory.lnf frame),
      tuple.2.trans memory.tupleOwned,tuple.1.trans memory.tupleTyped⟩,graph⟩

theorem sourceJointCallerMemory_crosscheckDeletion {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {source target : Int} {data : DfsSnapshotPayload} {outcome : SourceCrosscheckOutcome}
    (memory : SourceJointCallerMemory before layout)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (run : SourceCrosscheckDeletionRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse layout.successors layout.predecessors source target before after outcome) :
    SourceJointCallerMemory after layout := by
  have result := sourceCrosscheckDeletionRun_data memory.storage reads run
  have frame := sourceCrosscheckDeletionRun_payloadFrame memory.storage reads run
  have tuple := frame _ _ memory.tupleOwned (by simp [SnapshotPayloadRegion])
  exact ⟨result.2.2.2.2.2,sourceCallerDfsTupleMemory_afterPayloadFrame memory.dfsTuple frame,
    sourceLnfStateMemory_afterFrame memory.lnf (sourceLnfStateMemory_payloadFrame memory.lnf frame),
    tuple.2.trans memory.tupleOwned,tuple.1.trans memory.tupleTyped⟩

theorem sourceCrosscheckDeletionPrefixRun_graphDomain {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {source target : Int} {verdict : Bool}
    (memory : SourceJointCallerMemory before layout) (domain : SourceCallerGraphDomain before layout)
    (run : SourceCrosscheckDeletionPrefixRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse layout.successors layout.predecessors source target before after verdict) :
    SourceJointCallerMemory after layout ∧ SourceCallerGraphDomain after layout := by
  cases run with
  | @replay captured deleted probed checked restored final verdict snapshot tuple childTemporary intervalTemporary save remove probe oracle restore reinsert =>
    have first := sourceJointCallerMemory_snapshot memory save
    have firstDomain := graphPayloadFrame_callerGraphDomain memory domain (sourceDfsSnapshot_graphFrame (callerGraphStorage_successors memory.storage) save)
    have field : readAttribute captured.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors) := by
      have old := sourceDfsSnapshot_childField save
      obtain ⟨entries,order,typed⟩ := memory.storage.core.fields.attributes
      simpa only [readAttribute,sourceDfsSnapshot_existingFrame save _ _ typed] using old
    have second := sourceJointCallerMemory_edge first remove
    have secondDomain := sourceCallerEdgeRun_graphDomain first firstDomain remove
    have currentField : readAttribute deleted.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors) := by
      obtain ⟨entries,order,typed⟩ := first.storage.core.fields.attributes
      simpa only [readAttribute,sourceCallerEdgeRun_nonSetFrame remove _ _ typed trivial] using field
    have third := sourceJointCallerMemory_deletionDfs second currentField probe
    have thirdDomain := graphPayloadFrame_callerGraphDomain second secondDomain third.2.2.1
    have fourth := sourceJointCallerMemory_private third.1 (sourceOfflineTarjanRun_memory third.1.storage.core.live oracle)
    have fourthDomain := graphPayloadFrame_callerGraphDomain third.1 thirdDomain fourth.2
    have fifth := sourceJointCallerMemory_restore fourth.1 restore
    have fifthDomain := graphPayloadFrame_callerGraphDomain fourth.1 fourthDomain
      (sourceDfsRestore_graphFrame (callerGraphStorage_successors fourth.1.storage) restore)
    exact ⟨sourceJointCallerMemory_edge fifth reinsert,sourceCallerEdgeRun_graphDomain fifth fifthDomain reinsert⟩

theorem sourceCrosscheckDeletionRun_graphDomain {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {source target : Int} {outcome : SourceCrosscheckOutcome}
    (memory : SourceJointCallerMemory before layout) (domain : SourceCallerGraphDomain before layout)
    (run : SourceCrosscheckDeletionRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse layout.successors layout.predecessors source target before after outcome) :
    SourceCallerGraphDomain after layout := by
  cases run with
  | check replay finish =>
    have first := sourceCrosscheckDeletionPrefixRun_graphDomain memory domain replay
    have second := sourceJointCallerMemory_private first.1 (sourceCrosscheckVerdictRun_memory first.1.storage.core.live finish)
    exact graphPayloadFrame_callerGraphDomain first.1 first.2 second.2

end LNF.Reducible.DfsD3
