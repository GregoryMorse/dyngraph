module

public import LNF.Reducible.SourceDfsSnapshotInsertionRun
import LNF.Reducible.SourceDfsRestoreTargetData
import LNF.Reducible.SourceDfsRestoreTargetFrames

public section

/-! Actual capture constructs probe-entry memory; complete insertion supplies
    its OWN saved-payload frame; actual restore derives original input data.
    Caller graph edits/rejection decisions/new-node cleanup remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u
variable {N : Type u}

theorem sourceDfsSnapshot_ownedFrame {before after : OwnedHeap} {tree children intervals reverse graph tuple : Nat} {snapshot : DfsRestoreInputs}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDfsSnapshotRun tree children intervals reverse before snapshot tuple after) : StoredRegionFrame before after (fun _ => True) := by
  have frame := sourceDfsSnapshot_existingFrame run
  have owners := maintainedHistory_oldOwners storage (sourceDfsSnapshot_history storage run)
  intro address role owned member
  obtain ⟨object, typed⟩ := storage.core.live address role owned
  exact ⟨frame _ _ typed, (owners _ _ owned).trans owned.symm⟩

theorem sourceDfsSnapshot_outerMemory {layout : SourceLoopLayout N} {root source target : N} {successors : N → List N}
    {before after : OwnedHeap} {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    {snapshot : DfsRestoreInputs} {tuple : Nat}
    (storage : MaintainedBackendStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (run : SourceDfsSnapshotRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse before snapshot tuple after) :
    SourceOuterMemory layout root source target successors after env tree clock := by
  have current := sourceDfsSnapshot_maintained storage run
  have allFrame := sourceDfsSnapshot_ownedFrame storage run
  have treeFrame : OwnedTreeFrame before after := fun address role owned member => allFrame address role owned trivial
  have privateFrame : PrivateStorageFrame before after := fun address token owned => allFrame address (.privateStorage token) owned trivial
  have hierarchy := graphHierarchy_afterOwnedTreeFrame memory.hierarchy treeFrame
  have frame := sourceDfsSnapshot_existingFrame run
  obtain ⟨intervalEntries, intervalOrder, intervalTyped⟩ := clockEvent_intervalTyped memory.events
  obtain ⟨reverseEntries, reverseOrder, reverseTyped⟩ := memory.events.reverseTyped
  have intervalFrame := frame _ _ intervalTyped
  have reverseFrame := frame _ _ reverseTyped
  have events : ClockEventMemory after (loopClockLayout layout) clock :=
    ⟨current.core.clock, fun node => by simpa only [readSubscript, intervalFrame] using memory.events.cellRead node,
      fun node => (frame _ _ (memory.events.cells node)).trans (memory.events.cells node),
      ⟨reverseEntries, reverseOrder, reverseFrame.trans reverseTyped⟩,
      fun stamp => by simpa only [readSubscript, reverseFrame] using memory.events.reverseRead stamp⟩
  exact ⟨current.core.live, hierarchy, events, graphSource_afterFrame memory.graph privateFrame,
    (ownedTreeFrame_attribute treeFrame memory.hierarchy.hierarchy.children.treeOwned "virtual_root").trans memory.rootRead,
    memory.nilOnlyRoot, memory.bindings⟩

variable {V : Type u}

theorem sourceCaptureInsertionRestore_originalData [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before captured after : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {probed : SourceTreeEnvironment (Option V)} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    {tuple childTemporary intervalTemporary : Nat}
    (storage : MaintainedBackendStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph)
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (reads : DfsSnapshotReads before.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data)
    (capture : SourceDfsSnapshotRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse before snapshot tuple captured)
    (probe : SourceInsertionLiteralRun layout none (some x) (some y) captured env tree probed)
    (restore : SourceDfsRestoreRun layout.children.tree layout.children.dictionary layout.intervals layout.reverse snapshot
      childTemporary intervalTemporary probed.storage after) :
    DfsSnapshotReads after.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data ∧
      after.heap layout.children.tree = before.heap layout.children.tree := by
  have captureStorage := sourceDfsSnapshot_maintained storage capture
  have probeMemory := sourceDfsSnapshot_outerMemory storage memory capture
  have captureSaved := sourceDfsSnapshot_savedMemory storage capture
  have captureContents := sourceDfsSnapshot_contents reads capture
  have preserved := sourceInsertionLiteral_snapshotContents captureStorage probeMemory parents pre post captureSaved captureContents probe
  have history := sourceInsertionLiteral_sourceHistory captureStorage probeMemory parents pre post probe
  have probeStorage := sourceMaintainedHistory_projection captureStorage history
  obtain ⟨treeEntries, treeOrder, treeTyped⟩ := reads.treeTyped
  have captureFrame := sourceDfsSnapshot_existingFrame capture _ _ treeTyped
  have probeFrame := sourceMaintainedHistory_attributeFrame captureStorage (captureFrame.trans treeTyped) history
  have mode := snapshotDepthMode_attributeFrame (snapshotLevelReads_depthMode reads.levelData) (probeFrame.trans captureFrame)
  have restored := sourceDfsRestore_targetData probeStorage preserved.2 preserved.1
    reads.childKeysUnique reads.childKeysComplete reads.intervalKeysUnique reads.intervalKeysComplete mode restore
  exact ⟨restored.1, restored.2.trans (probeFrame.trans captureFrame)⟩

end LNF.Reducible.DfsD3
