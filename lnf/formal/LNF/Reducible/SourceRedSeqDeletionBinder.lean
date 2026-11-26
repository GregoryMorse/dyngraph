module

public import LNF.Reducible.SourceCallerDeletionMemory

public section

/-! Complete literal binder. Classifier output binds FORWARD_EDGE=2 and
    moved argument. Explicit ValueError restores own optional snapshot and
    rethrows; normal completion keeps the actual produced callback heap. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceRedSeqDeletionBinderRun (layout : SourceRedSeqStateLayout) (capture : SourceLnfClosureCapture)
    (source target : Int) (before : OwnedHeap) : OwnedHeap → SourceLnfDeletionOutcome → Prop where
  | returned {kind : Value} {moved : Option Nat} {snapshot : Option DfsRestoreInputs} {prepared probed after : OwnedHeap}
      (prepare : SourceCallerDeletionPrepareRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse source target before kind moved snapshot prepared)
      (dfsOperands : sourceCallerDfsOperands prepared.heap layout.dfsTuple = some (layout.dfs.tree,layout.intervals,layout.reverse))
      (probe : SourceDeletionWholeRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse layout.successors layout.predecessors source target prepared probed)
      (lnfOperands : sourceLnfCallOperands probed.heap layout.lnf.tuple = some (layout.lnf.counts,layout.lnf.headers,layout.lnf.types))
      (callback : SourceLnfDeletionCallbackRun (sourceJointCallerCapture layout capture) layout.lnf source target
        (decide (kind = .integer 2)) (sourceLnfMovedArgument moved) probed after .returnedNone) :
      SourceRedSeqDeletionBinderRun layout capture source target before after .returnedNone
  | rethrow {kind : Value} {moved : Option Nat} {snapshot : Option DfsRestoreInputs} {prepared probed rejected after : OwnedHeap}
      (prepare : SourceCallerDeletionPrepareRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse source target before kind moved snapshot prepared)
      (dfsOperands : sourceCallerDfsOperands prepared.heap layout.dfsTuple = some (layout.dfs.tree,layout.intervals,layout.reverse))
      (probe : SourceDeletionWholeRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse layout.successors layout.predecessors source target prepared probed)
      (lnfOperands : sourceLnfCallOperands probed.heap layout.lnf.tuple = some (layout.lnf.counts,layout.lnf.headers,layout.lnf.types))
      (callback : SourceLnfDeletionCallbackRun (sourceJointCallerCapture layout capture) layout.lnf source target
        (decide (kind = .integer 2)) (sourceLnfMovedArgument moved) probed rejected .irreducibleError)
      (restore : SourceCallerMaybeRestoreRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse snapshot rejected after) :
      SourceRedSeqDeletionBinderRun layout capture source target before after .irreducibleError

theorem sourceRedSeqDeletionBinderRun_rejected {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture} {source target : Int}
    (run : SourceRedSeqDeletionBinderRun layout capture source target before after .irreducibleError) :
    ∃ forward moved, SourceBindDeletionRejectRun (sourceJointCallerCapture layout capture)
      ⟨source,target,forward,layout.lnf.counts,layout.lnf.types,moved⟩ layout.dfs.successors layout.reverse layout.successors before after := by
  cases run with
  | rethrow prepare dfsOperands probe lnfOperands callback restore =>
    cases callback with
    | rejected run => exact ⟨_,_,.rethrow prepare probe rfl run restore⟩

theorem sourceRedSeqDeletionBinderRun_rejectedResult {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target : Int} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (run : SourceRedSeqDeletionBinderRun layout capture source target before after .irreducibleError) :
    SourceJointCallerMemory after layout ∧ GraphPayloadFrame before after ∧ after.heap layout.dfs.tree = before.heap layout.dfs.tree ∧
      DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧ SnapshotPayloadFrame before after := by
  obtain ⟨forward,moved,actual⟩ := sourceRedSeqDeletionBinderRun_rejected run
  have result := sourceBindDeletionReject_originalData memory.storage reads actual
  have frame := sourceBindDeletionReject_payloadFrame memory.storage actual
  have tuple := frame _ _ memory.tupleOwned (by simp [SnapshotPayloadRegion])
  exact ⟨⟨result.2.2.2,sourceCallerDfsTupleMemory_afterPayloadFrame memory.dfsTuple frame,
      sourceLnfStateMemory_afterFrame memory.lnf (sourceLnfStateMemory_payloadFrame memory.lnf frame),
      tuple.2.trans memory.tupleOwned,tuple.1.trans memory.tupleTyped⟩,
    result.2.2.1,result.2.1,result.1,frame⟩

theorem sourceRedSeqDeletionBinderRun_result {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target : Int} {outcome : SourceLnfDeletionOutcome} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout)
    (childField : readAttribute before.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors))
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (run : SourceRedSeqDeletionBinderRun layout capture source target before after outcome) :
    SourceJointCallerMemory after layout ∧ GraphPayloadFrame before after ∧ after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  cases run with
  | @returned kind moved snapshot prepared probed after prepare dfsOperands probe lnfOperands callback =>
    have first := sourceCallerDeletionPrepareRun_memory memory prepare
    have field : readAttribute prepared.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors) := by
      simpa only [readAttribute,first.2.2.2] using childField
    have second := sourceJointCallerMemory_deletionDfs first.1 field probe
    have third := sourceLnfDeletionCallbackRun_result second.1.storage second.1.lnf callback
    have graph := sourceLnfDeletionFrame_graph third.2.2
    have tree := (third.2.2 _ _ second.1.storage.core.fields.owned trivial).1
    exact ⟨sourceJointCallerMemory_deletion second.1 callback,
      graphPayloadFrame_trans first.2.2.1 (graphPayloadFrame_trans second.2.2.1 graph),tree.trans (second.2.2.2.trans first.2.2.2)⟩
  | rethrow prepare dfsOperands probe lnfOperands callback restore =>
    have result := sourceRedSeqDeletionBinderRun_rejectedResult memory reads (.rethrow prepare dfsOperands probe lnfOperands callback restore)
    exact ⟨result.1,result.2.1,result.2.2.1⟩

end LNF.Reducible.DfsD3
