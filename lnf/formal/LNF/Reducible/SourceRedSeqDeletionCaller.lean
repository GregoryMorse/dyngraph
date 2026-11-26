module

public import LNF.Reducible.SourceCallerDeletionCrosscheck

public section

/-! Whole _red_seq_rem: paired removal, actual binder, either root-protected
    cleanup or reinsertion/enabled crosscheck. Ordinary BEFORE source domain
    reads are explicit; current metadata/graph domain are derived outputs. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceRedSeqDeletionOutcome where
  | returned (accepted : Bool)
  | falsePositive (source target : Int) (diagnostic : Nat)

@[expose] def sourceRedSeqDeletionOutcome : SourceCrosscheckOutcome → SourceRedSeqDeletionOutcome
  | .returnedNone => .returned false
  | .falsePositive source target diagnostic => .falsePositive source target diagnostic

inductive SourceRedSeqDeletionRun (layout : SourceRedSeqStateLayout) (capture : SourceLnfClosureCapture) (root source target : Int)
    (before : OwnedHeap) : OwnedHeap → SourceRedSeqDeletionOutcome → Prop where
  | accepted {deleted bound after : OwnedHeap} {data : DfsSnapshotPayload}
      (childField : readAttribute before.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors))
      (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
      (remove : SourceCallerEdgeRun .remove layout.successors layout.predecessors source target before deleted)
      (binder : SourceRedSeqDeletionBinderRun layout capture source target deleted bound .returnedNone)
      (cleanup : SourceCallerDeletionCleanupLoop layout root [source,target] bound after) :
      SourceRedSeqDeletionRun layout capture root source target before after (.returned true)
  | caught {deleted restored reinserted after : OwnedHeap} {data : DfsSnapshotPayload} {outcome : SourceCrosscheckOutcome}
      (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
      (remove : SourceCallerEdgeRun .remove layout.successors layout.predecessors source target before deleted)
      (binder : SourceRedSeqDeletionBinderRun layout capture source target deleted restored .irreducibleError)
      (reinsert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target restored reinserted)
      (crosscheck : SourceCrosscheckDeletionRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse layout.successors layout.predecessors source target reinserted after outcome) :
      SourceRedSeqDeletionRun layout capture root source target before after (sourceRedSeqDeletionOutcome outcome)

theorem sourceRedSeqDeletionRun_result {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {root source target : Int} {outcome : SourceRedSeqDeletionOutcome}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (domain : SourceCallerGraphDomain before layout)
    (run : SourceRedSeqDeletionRun layout capture root source target before after outcome) :
    SourceJointCallerMemory after layout ∧ SourceCallerGraphDomain after layout := by
  cases run with
  | @accepted deleted bound final data childField reads remove binder cleanup =>
    have deletedMemory := sourceJointCallerMemory_edge memory remove
    have deletedDomain := sourceCallerEdgeRun_graphDomain memory domain remove
    have deletedReads := sourceCallerEdgeRun_dfsReads reads remove
    have deletedField : readAttribute deleted.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors) := by
      obtain ⟨entries,order,typed⟩ := memory.storage.core.fields.attributes
      simpa only [readAttribute,sourceCallerEdgeRun_nonSetFrame remove _ _ typed trivial] using childField
    have bound := sourceRedSeqDeletionBinderRun_result deletedMemory deletedField deletedReads binder
    have boundDomain := graphPayloadFrame_callerGraphDomain deletedMemory deletedDomain bound.2.1
    exact ⟨sourceCallerDeletionCleanupLoop_memory bound.1 cleanup,
      sourceCallerDeletionCleanupLoop_graphDomain bound.1 different boundDomain cleanup⟩
  | caught reads remove binder reinsert crosscheck =>
    have deletedMemory := sourceJointCallerMemory_edge memory remove
    have deletedDomain := sourceCallerEdgeRun_graphDomain memory domain remove
    have deletedReads := sourceCallerEdgeRun_dfsReads reads remove
    have restored := sourceRedSeqDeletionBinderRun_rejectedResult deletedMemory deletedReads binder
    have restoredDomain := graphPayloadFrame_callerGraphDomain deletedMemory deletedDomain restored.2.1
    have reinsertedMemory := sourceJointCallerMemory_edge restored.1 reinsert
    have reinsertedDomain := sourceCallerEdgeRun_graphDomain restored.1 restoredDomain reinsert
    have reinsertedReads := sourceCallerEdgeRun_dfsReads restored.2.2.2.1 reinsert
    exact ⟨sourceJointCallerMemory_crosscheckDeletion reinsertedMemory reinsertedReads crosscheck,
      sourceCrosscheckDeletionRun_graphDomain reinsertedMemory reinsertedDomain crosscheck⟩

theorem sourceRedSeqDeletionRun_rejectionData {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target : Int} {data : DfsSnapshotPayload} {outcome : SourceCrosscheckOutcome}
    {deleted restored reinserted : OwnedHeap}
    (memory : SourceJointCallerMemory before layout)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (remove : SourceCallerEdgeRun .remove layout.successors layout.predecessors source target before deleted)
    (binder : SourceRedSeqDeletionBinderRun layout capture source target deleted restored .irreducibleError)
    (reinsert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target restored reinserted)
    (crosscheck : SourceCrosscheckDeletionRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse layout.successors layout.predecessors source target reinserted after outcome) :
    DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧
      after.heap layout.dfs.tree = before.heap layout.dfs.tree ∧
      after.heap layout.successors = before.heap layout.successors ∧ after.heap layout.predecessors = before.heap layout.predecessors ∧
      (∀ address, before.owners address = some graphSuccessorRole → nativeSetMembers after.heap address = nativeSetMembers before.heap address) ∧
      SourceLnfStateFrame before after layout.lnf := by
  obtain ⟨forward,moved,actual⟩ := sourceRedSeqDeletionBinderRun_rejected binder
  have caughtTrace : SourceRedSeqRejectionPrefixRun (sourceJointCallerCapture layout capture)
      ⟨source,target,forward,layout.lnf.counts,layout.lnf.types,moved⟩ layout.dfs.successors layout.reverse layout.successors before reinserted :=
    .reject remove actual reinsert
  have whole : SourceRedSeqDeletionRejectRun (sourceJointCallerCapture layout capture)
      ⟨source,target,forward,layout.lnf.counts,layout.lnf.types,moved⟩ layout.dfs.successors layout.reverse layout.successors before after (sourceRedSeqRejectionOutcome outcome) :=
    .caught caughtTrace crosscheck
  have result := sourceRedSeqDeletionRejectRun_data memory.storage reads whole
  have frame := sourceRedSeqDeletionRejectRun_payloadFrame memory.storage reads whole
  exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1,result.2.2.2.2.1,sourceLnfStateMemory_payloadFrame memory.lnf frame⟩

end LNF.Reducible.DfsD3
