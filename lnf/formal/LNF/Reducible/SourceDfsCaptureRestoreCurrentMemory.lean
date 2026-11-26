module

public import LNF.Reducible.SourceDfsRestoredOuterMemory

public section

/-! Actual native capture/probe/restore yields full current outer memory with
fresh row addresses and the saved semantic tree/clock. BEFORE mode is the
constructor-derived disabled-level invariant; enabled snapshots are supported.
No AFTER memory, reads, owners or frame is assumed by these source roots. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {V : Type u}

theorem sourceCaptureInsertionRestore_currentJungle [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before captured after : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {probed : SourceTreeEnvironment (Option V)} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    {pred tuple childTemporary intervalTemporary : Nat}
    (storage : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred)
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (reads : DfsSnapshotReads before.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data)
    (mode : readAttribute before.heap (.reference layout.children.tree) "use_depth" = some (.boolean false) →
      readAttribute before.heap (.reference layout.children.tree) "level" = none)
    (capture : SourceDfsSnapshotRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse before snapshot tuple captured)
    (probe : SourceInsertionLiteralRun layout none (some x) (some y) captured env tree probed)
    (restore : SourceDfsRestoreRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse snapshot
      childTemporary intervalTemporary probed.storage after) :
    ∃ childCell intervalCell : Option V → Nat,
      SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) none (some x) (some y) successors after env tree clock ∧
      tree.parent = jungleSourceParent J ∧ clock.pre = J.pre ∧ clock.post = J.post ∧
      GraphPayloadFrame before after ∧
      CallerGraphStorage after layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred := by
  obtain ⟨current, treeFrame, graphFrame, currentStorage⟩ :=
    sourceCaptureInsertionRestore_graphData storage memory parents pre post reads capture probe restore
  obtain ⟨childCell, intervalCell, restored⟩ :=
    dfsSnapshotReads_restoredOuterMemory memory reads current treeFrame currentStorage.core graphFrame mode
  exact ⟨childCell, intervalCell, restored, parents, pre, post, graphFrame, currentStorage⟩

theorem sourceCaptureDeletionRestore_currentMemory {N : Type u} {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {before captured probed after : OwnedHeap} {env : Environment}
    {tree : HybridTree N} {clock : HybridClock N} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    {pred tuple childTemporary intervalTemporary : Nat}
    (storage : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred)
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (reads : DfsSnapshotReads before.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data)
    (mode : readAttribute before.heap (.reference layout.children.tree) "use_depth" = some (.boolean false) →
      readAttribute before.heap (.reference layout.children.tree) "level" = none)
    (capture : SourceDfsSnapshotRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse before snapshot tuple captured)
    (probe : SourceDeletionWholeRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred
      (layout.children.label source) (layout.children.label target) captured probed)
    (restore : SourceDfsRestoreRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse snapshot
      childTemporary intervalTemporary probed after) :
    ∃ childCell intervalCell : N → Nat,
      SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) root source target successors after env tree clock ∧
      GraphPayloadFrame before after ∧
      CallerGraphStorage after layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred := by
  obtain ⟨current, treeFrame, graphFrame, currentStorage⟩ :=
    sourceCaptureDeletionRestore_graphData storage reads capture probe restore
  obtain ⟨childCell, intervalCell, restored⟩ :=
    dfsSnapshotReads_restoredOuterMemory memory reads current treeFrame currentStorage.core graphFrame mode
  exact ⟨childCell, intervalCell, restored, graphFrame, currentStorage⟩

end LNF.Reducible.DfsD3
