module

public import LNF.Reducible.SourceCallerTreeParentNil

public section

/-! Nil VALUES recovered from the caller's OWN saved data. All public source
    results derive AFTER reads/tree frame from actual probe/restore/replay;
    before nil/field/payload inputs retain their explicit semantic domain. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem dfsSnapshotReads_parentNilData {heap : Heap} {tree children intervals reverse parents : Nat} {root : Int} {data : DfsSnapshotPayload}
    (reads : DfsSnapshotReads heap tree children intervals reverse data)
    (field : readAttribute heap (.reference tree) "pred" = some (.reference parents))
    (nilParents : ParentNilContents heap parents root) :
    data.parents root = some .none ∧ ∀ key, data.parents key = some .none → key = root := by
  obtain ⟨address,actual,typed⟩ := reads.parentsData
  have same : address = parents := Value.reference.inj (Option.some.inj (actual.symm.trans field))
  subst address
  obtain ⟨entries,order,nilTyped,anchor,onlyRoot⟩ := nilParents
  have equal := Option.some.inj (nilTyped.symm.trans typed)
  cases equal
  exact ⟨anchor,onlyRoot⟩

theorem dfsSnapshotReads_parentNil_transfer {heap after : Heap} {tree children intervals reverse parents : Nat} {root : Int} {data : DfsSnapshotPayload}
    (reads : DfsSnapshotReads heap tree children intervals reverse data)
    (field : readAttribute heap (.reference tree) "pred" = some (.reference parents))
    (nilParents : ParentNilContents heap parents root)
    (afterReads : DfsSnapshotReads after tree children intervals reverse data)
    (treeFrame : after tree = heap tree) : ParentNilContents after parents root := by
  have semantics := dfsSnapshotReads_parentNilData reads field nilParents
  obtain ⟨address,actual,typed⟩ := afterReads.parentsData
  have finalField : readAttribute after (.reference tree) "pred" = some (.reference parents) := by
    simpa only [readAttribute,treeFrame] using field
  have same : address = parents := Value.reference.inj (Option.some.inj (actual.symm.trans finalField))
  exact ⟨data.parents,data.parentOrder,by simpa [same] using typed,semantics⟩

theorem sourceRedSeqInsertionProbeRestore_parentNil {before probed after : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target root : Int} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload} {childTemporary intervalTemporary : Nat} {accepted : Bool}
    (memory : SourceJointCallerMemory before layout)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (field : readAttribute before.heap (.reference layout.dfs.tree) "pred" = some (.reference layout.dfs.parents))
    (nilParents : ParentNilContents before.heap layout.dfs.parents root)
    (probe : SourceRedSeqInsertionProbeRun layout capture source target snapshot before probed accepted)
    (restore : SourceDfsRestoreRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse snapshot childTemporary intervalTemporary probed after) :
    ParentNilContents after.heap layout.dfs.parents root := by
  have result := sourceRedSeqInsertionProbeRestore_data memory reads probe restore
  exact dfsSnapshotReads_parentNil_transfer reads field nilParents result.2.1 result.2.2.1

theorem sourceRedSeqInsertionRollbackRun_parentNil {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target root : Int} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (field : readAttribute before.heap (.reference layout.dfs.tree) "pred" = some (.reference layout.dfs.parents))
    (nilParents : ParentNilContents before.heap layout.dfs.parents root)
    (run : SourceRedSeqInsertionRollbackRun layout capture source target data before after) : ParentNilContents after.heap layout.dfs.parents root := by
  have result := sourceRedSeqInsertionRollbackRun_result memory run
  exact dfsSnapshotReads_parentNil_transfer reads field nilParents result.2.1 result.2.2.1

theorem sourceRedSeqDeletionBinderRun_rejectedParentNil {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target root : Int} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (field : readAttribute before.heap (.reference layout.dfs.tree) "pred" = some (.reference layout.dfs.parents))
    (nilParents : ParentNilContents before.heap layout.dfs.parents root)
    (run : SourceRedSeqDeletionBinderRun layout capture source target before after .irreducibleError) : ParentNilContents after.heap layout.dfs.parents root := by
  have result := sourceRedSeqDeletionBinderRun_rejectedResult memory reads run
  exact dfsSnapshotReads_parentNil_transfer reads field nilParents result.2.2.2.1 result.2.2.1

theorem sourceCrosscheckInsertionRun_parentNil {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {source target root : Int} {data : DfsSnapshotPayload} {outcome : SourceCrosscheckOutcome}
    (memory : SourceJointCallerMemory before layout)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (field : readAttribute before.heap (.reference layout.dfs.tree) "pred" = some (.reference layout.dfs.parents))
    (nilParents : ParentNilContents before.heap layout.dfs.parents root)
    (run : SourceCrosscheckInsertionRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse layout.successors layout.predecessors source target before after outcome) :
    ParentNilContents after.heap layout.dfs.parents root := by
  have result := sourceCrosscheckInsertionRun_data memory.storage reads run
  exact dfsSnapshotReads_parentNil_transfer reads field nilParents result.1 result.2.1

theorem sourceCrosscheckDeletionRun_parentNil {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {source target root : Int} {data : DfsSnapshotPayload} {outcome : SourceCrosscheckOutcome}
    (memory : SourceJointCallerMemory before layout)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (field : readAttribute before.heap (.reference layout.dfs.tree) "pred" = some (.reference layout.dfs.parents))
    (nilParents : ParentNilContents before.heap layout.dfs.parents root)
    (run : SourceCrosscheckDeletionRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse layout.successors layout.predecessors source target before after outcome) :
    ParentNilContents after.heap layout.dfs.parents root := by
  have result := sourceCrosscheckDeletionRun_data memory.storage reads run
  exact dfsSnapshotReads_parentNil_transfer reads field nilParents result.1 result.2.1

theorem sourceRedSeqDeletionRun_rejectedParentNil {before after deleted restored reinserted : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target root : Int} {data : DfsSnapshotPayload} {outcome : SourceCrosscheckOutcome}
    (memory : SourceJointCallerMemory before layout)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (field : readAttribute before.heap (.reference layout.dfs.tree) "pred" = some (.reference layout.dfs.parents))
    (nilParents : ParentNilContents before.heap layout.dfs.parents root)
    (remove : SourceCallerEdgeRun .remove layout.successors layout.predecessors source target before deleted)
    (binder : SourceRedSeqDeletionBinderRun layout capture source target deleted restored .irreducibleError)
    (reinsert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target restored reinserted)
    (crosscheck : SourceCrosscheckDeletionRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse layout.successors layout.predecessors source target reinserted after outcome) :
    ParentNilContents after.heap layout.dfs.parents root := by
  have result := sourceRedSeqDeletionRun_rejectionData memory reads remove binder reinsert crosscheck
  exact dfsSnapshotReads_parentNil_transfer reads field nilParents result.1 result.2.1

end LNF.Reducible.DfsD3
