module

public import LNF.Reducible.SourceDfsSnapshotRelocatedRows

public section

/-! Actual native capture/probe/restore derives current child/interval row
addresses and the saved semantic tree/clock reads, with both graph registries.
Finite fixed-vertex probes; no desired AFTER reads or unchanged AFTER state. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {V : Type u}

theorem sourceCaptureInsertionRestore_outerRows [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before captured after : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {probed : SourceTreeEnvironment (Option V)} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    {pred tuple childTemporary intervalTemporary : Nat}
    (storage : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred)
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (reads : DfsSnapshotReads before.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data)
    (capture : SourceDfsSnapshotRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse before snapshot tuple captured)
    (probe : SourceInsertionLiteralRun layout none (some x) (some y) captured env tree probed)
    (restore : SourceDfsRestoreRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse snapshot
      childTemporary intervalTemporary probed.storage after) :
    RestoredOuterRows layout tree clock after.heap ∧
      DfsSnapshotReads after.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data ∧
      after.heap layout.children.tree = before.heap layout.children.tree ∧ GraphPayloadFrame before after ∧
      CallerGraphStorage after layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred := by
  obtain ⟨current, treeFrame, graphFrame, currentStorage⟩ :=
    sourceCaptureInsertionRestore_graphData storage memory parents pre post reads capture probe restore
  exact ⟨dfsSnapshotReads_relocatedOuterRows memory reads current treeFrame, current, treeFrame, graphFrame, currentStorage⟩

theorem sourceCaptureDeletionRestore_outerRows {N : Type u} {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {before captured probed after : OwnedHeap} {env : Environment}
    {tree : HybridTree N} {clock : HybridClock N} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    {pred tuple childTemporary intervalTemporary : Nat}
    (storage : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred)
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (reads : DfsSnapshotReads before.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data)
    (capture : SourceDfsSnapshotRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse before snapshot tuple captured)
    (probe : SourceDeletionWholeRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred
      (layout.children.label source) (layout.children.label target) captured probed)
    (restore : SourceDfsRestoreRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse snapshot
      childTemporary intervalTemporary probed after) :
    RestoredOuterRows layout tree clock after.heap ∧
      DfsSnapshotReads after.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data ∧
      after.heap layout.children.tree = before.heap layout.children.tree ∧ GraphPayloadFrame before after ∧
      CallerGraphStorage after layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred := by
  obtain ⟨current, treeFrame, graphFrame, currentStorage⟩ :=
    sourceCaptureDeletionRestore_graphData storage reads capture probe restore
  exact ⟨dfsSnapshotReads_relocatedOuterRows memory reads current treeFrame, current, treeFrame, graphFrame, currentStorage⟩

end LNF.Reducible.DfsD3
