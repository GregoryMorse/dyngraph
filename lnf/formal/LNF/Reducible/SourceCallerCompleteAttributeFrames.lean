module

public import LNF.Reducible.SourceCallerConstructorAttributes

public section

/-! EVERY modeled complete insertion/deletion outcome preserves the Tree
    attribute object. Private probes, SAME restore and actual error branches
    are retained; no final fields/frame or idempotence premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRedSeqInsertionRun_attributeFrame {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target : Int} {outcome : SourceRedSeqInsertionOutcome}
    (memory : SourceJointCallerMemory before layout)
    (run : SourceRedSeqInsertionRun layout capture source target before after outcome) : after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  cases run with
  | rejected register insert rollback cleanup =>
    have first := sourceCallerInsertionRegisterLoop_memory memory register
    have firstFrame := sourceCallerInsertionRegisterLoop_attributeFrame memory register
    obtain ⟨entries,order,typed⟩ := first.storage.core.fields.attributes
    have secondFrame := sourceCallerEdgeRun_nonSetFrame insert _ _ typed trivial
    have second := sourceJointCallerMemory_edge first insert
    have third := sourceRedSeqInsertionRollbackRun_result second rollback
    have final := sourceCallerInsertionCleanupLoop_attributeFrame third.1 cleanup
    exact final.trans (third.2.2.1.trans (secondFrame.trans firstFrame))
  | accepted register insert reads probe applyOperands apply =>
    have first := sourceCallerInsertionRegisterLoop_memory memory register
    have firstFrame := sourceCallerInsertionRegisterLoop_attributeFrame memory register
    obtain ⟨entries,order,typed⟩ := first.storage.core.fields.attributes
    have secondFrame := sourceCallerEdgeRun_nonSetFrame insert _ _ typed trivial
    have second := sourceJointCallerMemory_edge first insert
    obtain ⟨probed,saved,contents,graph,payload,treeFrame⟩ := sourceRedSeqInsertionProbeRun_result second reads probe
    have applied := sourceLnfInsertionCallbackRun_result probed.storage probed.lnf apply
    have final := (applied.2.2 _ _ probed.storage.core.fields.owned (by simp [SourceLnfOutsideRegion])).1
    exact final.trans (treeFrame.trans (secondFrame.trans firstFrame))
  | applyError register insert reads probe applyOperands apply =>
    have first := sourceCallerInsertionRegisterLoop_memory memory register
    have firstFrame := sourceCallerInsertionRegisterLoop_attributeFrame memory register
    obtain ⟨entries,order,typed⟩ := first.storage.core.fields.attributes
    have secondFrame := sourceCallerEdgeRun_nonSetFrame insert _ _ typed trivial
    have second := sourceJointCallerMemory_edge first insert
    obtain ⟨probed,saved,contents,graph,payload,treeFrame⟩ := sourceRedSeqInsertionProbeRun_result second reads probe
    have applied := sourceLnfInsertionCallbackRun_result probed.storage probed.lnf apply
    have final := (applied.2.2 _ _ probed.storage.core.fields.owned (by simp [SourceLnfOutsideRegion])).1
    exact final.trans (treeFrame.trans (secondFrame.trans firstFrame))
  | falsePositive register insert reads probe restore crosscheck =>
    have first := sourceCallerInsertionRegisterLoop_memory memory register
    have firstFrame := sourceCallerInsertionRegisterLoop_attributeFrame memory register
    obtain ⟨entries,order,typed⟩ := first.storage.core.fields.attributes
    have secondFrame := sourceCallerEdgeRun_nonSetFrame insert _ _ typed trivial
    have second := sourceJointCallerMemory_edge first insert
    have third := sourceRedSeqInsertionProbeRestore_data second reads probe restore
    have fourth := sourceCrosscheckInsertionRun_data third.1.storage third.2.1 crosscheck
    exact fourth.2.1.trans (third.2.2.1.trans (secondFrame.trans firstFrame))

theorem sourceRedSeqDeletionRun_attributeFrame {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {root source target : Int} {outcome : SourceRedSeqDeletionOutcome}
    (memory : SourceJointCallerMemory before layout)
    (run : SourceRedSeqDeletionRun layout capture root source target before after outcome) : after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  cases run with
  | @accepted deleted bound final data childField reads remove binder cleanup =>
    obtain ⟨entries,order,typed⟩ := memory.storage.core.fields.attributes
    have firstFrame := sourceCallerEdgeRun_nonSetFrame remove _ _ typed trivial
    have first := sourceJointCallerMemory_edge memory remove
    have field : readAttribute deleted.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors) := by
      simpa only [readAttribute,firstFrame] using childField
    have second := sourceRedSeqDeletionBinderRun_result first field (sourceCallerEdgeRun_dfsReads reads remove) binder
    exact (sourceCallerDeletionCleanupLoop_attributeFrame second.1 cleanup).trans (second.2.2.trans firstFrame)
  | caught reads remove binder reinsert crosscheck =>
    exact (sourceRedSeqDeletionRun_rejectionData memory reads remove binder reinsert crosscheck).2.1

end LNF.Reducible.DfsD3
