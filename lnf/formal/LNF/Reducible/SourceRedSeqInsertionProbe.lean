module

public import LNF.Reducible.SourceCallerInsertionNodes
import LNF.Reducible.SourceDfsRestoreTargetData
import LNF.Reducible.SourceDfsRestoreTargetFrames

public section

/-! Source caller capture -> complete DFS insertion -> SAME false-mode LNF
    callback -> actual restore. Saved contents/owners and original six-field
    data are outputs. Capture occurs AFTER endpoint registration/edge insertion;
    pre-registration node/clock recovery is a separate exact data clause. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceJointCallerMemory_snapshot {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {snapshot : DfsRestoreInputs} {tuple : Nat}
    (memory : SourceJointCallerMemory before layout)
    (run : SourceDfsSnapshotRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse before snapshot tuple after) : SourceJointCallerMemory after layout := by
  have initial := callerGraphStorage_successors memory.storage
  have current := sourceDfsSnapshot_maintained initial run
  have graphFrame := sourceDfsSnapshot_graphFrame initial run
  have allFrame := sourceDfsSnapshot_ownedFrame initial run
  have frame : SnapshotPayloadFrame before after := fun address role owned member => allFrame address role owned trivial
  have tupleFrame := frame _ _ memory.tupleOwned (by simp [SnapshotPayloadRegion])
  exact ⟨⟨current.core,graphPayloadFrame_registry memory.storage.successors graphFrame,graphPayloadFrame_registry memory.storage.predecessors graphFrame⟩,
    sourceCallerDfsTupleMemory_afterPayloadFrame memory.dfsTuple frame,
    sourceLnfStateMemory_afterFrame memory.lnf (sourceLnfStateMemory_payloadFrame memory.lnf frame),
    tupleFrame.2.trans memory.tupleOwned,tupleFrame.1.trans memory.tupleTyped⟩

theorem sourceJointCallerMemory_restore {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {snapshot : DfsRestoreInputs} {childTemporary intervalTemporary : Nat}
    (memory : SourceJointCallerMemory before layout)
    (run : SourceDfsRestoreRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse snapshot childTemporary intervalTemporary before after) : SourceJointCallerMemory after layout := by
  have initial := callerGraphStorage_successors memory.storage
  have current := sourceDfsRestore_maintained initial run
  have graphFrame := sourceDfsRestore_graphFrame initial run
  have frame := sourceDfsRestore_snapshotPayloadFrame initial run
  have tupleFrame := frame _ _ memory.tupleOwned (by simp [SnapshotPayloadRegion])
  exact ⟨⟨current.core,graphPayloadFrame_registry memory.storage.successors graphFrame,graphPayloadFrame_registry memory.storage.predecessors graphFrame⟩,
    sourceCallerDfsTupleMemory_afterPayloadFrame memory.dfsTuple frame,
    sourceLnfStateMemory_afterFrame memory.lnf (sourceLnfStateMemory_payloadFrame memory.lnf frame),
    tupleFrame.2.trans memory.tupleOwned,tupleFrame.1.trans memory.tupleTyped⟩

theorem sourceJointCallerMemory_edge {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {method : NativeGraphSetMethod} {source target : Int}
    (memory : SourceJointCallerMemory before layout)
    (run : SourceCallerEdgeRun method layout.successors layout.predecessors source target before after) : SourceJointCallerMemory after layout := by
  have frame := sourceCallerEdgeRun_snapshotFrame memory.storage run
  have tupleFrame := frame _ _ memory.tupleOwned (by simp [SnapshotPayloadRegion])
  exact ⟨sourceCallerEdgeRun_storage memory.storage run,sourceCallerDfsTupleMemory_afterPayloadFrame memory.dfsTuple frame,
    sourceLnfStateMemory_afterFrame memory.lnf (sourceLnfStateMemory_payloadFrame memory.lnf frame),
    tupleFrame.2.trans memory.tupleOwned,tupleFrame.1.trans memory.tupleTyped⟩

inductive SourceRedSeqInsertionProbeRun (layout : SourceRedSeqStateLayout) (capture : SourceLnfClosureCapture) (source target : Int)
    (snapshot : DfsRestoreInputs) (before : OwnedHeap) : OwnedHeap → Bool → Prop where
  | probe {captured dfser after : OwnedHeap} {tuple : Nat} {accepted : Bool}
      (save : SourceDfsSnapshotRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse before snapshot tuple captured)
      (dfsOperands : sourceCallerDfsOperands captured.heap layout.dfsTuple = some (layout.dfs.tree,layout.intervals,layout.reverse))
      (dfs : SourceCallerInsertionDfsRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse layout.successors source target captured dfser)
      (lnfOperands : sourceLnfCallOperands dfser.heap layout.lnf.tuple = some (layout.lnf.counts,layout.lnf.headers,layout.lnf.types))
      (callback : SourceLnfInsertionCallbackRun (sourceJointCallerCapture layout capture) layout.lnf source target false dfser after (.returnedBool accepted)) :
      SourceRedSeqInsertionProbeRun layout capture source target snapshot before after accepted

theorem sourceRedSeqInsertionProbeRun_result {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target : Int} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload} {accepted : Bool}
    (memory : SourceJointCallerMemory before layout)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (run : SourceRedSeqInsertionProbeRun layout capture source target snapshot before after accepted) :
    SourceJointCallerMemory after layout ∧ SnapshotSavedMemory after snapshot ∧ DfsSnapshotContents after.heap snapshot data ∧
    GraphPayloadFrame before after ∧ SnapshotPayloadFrame before after ∧ after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  cases run with
  | probe save dfsOperands dfs lnfOperands callback =>
    have initial := callerGraphStorage_successors memory.storage
    have captured := sourceJointCallerMemory_snapshot memory save
    have saved := sourceDfsSnapshot_savedMemory initial save
    have contents := sourceDfsSnapshot_contents reads save
    have dfsResult := sourceCallerInsertionDfsRun_result captured.storage dfs
    have dfser := sourceJointCallerMemory_insertionDfs captured dfs
    have preserved := sourceCallerInsertionDfsRun_saved captured.storage saved contents dfs
    have allCallback := sourceLnfInsertionCallbackProbe_ownedFrame dfser.storage dfser.lnf callback
    have callbackFrame : SnapshotPayloadFrame _ _ := fun address role owned member => allCallback address role owned trivial
    have callbackGraph : GraphPayloadFrame _ _ := fun address role owned member => allCallback address role owned trivial
    have allCapture := sourceDfsSnapshot_ownedFrame initial save
    have captureFrame : SnapshotPayloadFrame before _ := fun address role owned member => allCapture address role owned trivial
    have captureGraph := sourceDfsSnapshot_graphFrame initial save
    obtain ⟨entries,order,typed⟩ := reads.treeTyped
    have captureTree := sourceDfsSnapshot_existingFrame save _ _ typed
    have dfsTree := dfsResult.2.2.2
    have callbackObjects := (sourceLnfInsertionCallbackRun_probe dfser.storage dfser.lnf callback rfl).2.1
    have callbackTree := callbackObjects _ _ (dfsTree.trans (captureTree.trans typed))
    exact ⟨sourceJointCallerMemory_insertion dfser callback,snapshotSavedMemory_payloadFrame preserved.1 callbackFrame,
      snapshotContents_payloadFrame preserved.1 preserved.2 callbackFrame,
      graphPayloadFrame_trans captureGraph (graphPayloadFrame_trans dfsResult.2.2.1 callbackGraph),
      snapshotPayloadFrame_trans captureFrame (snapshotPayloadFrame_trans dfsResult.2.1 callbackFrame),callbackTree.trans (dfsTree.trans captureTree)⟩

theorem sourceRedSeqInsertionProbeRestore_data {before probed after : OwnedHeap} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target : Int} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload} {childTemporary intervalTemporary : Nat} {accepted : Bool}
    (memory : SourceJointCallerMemory before layout)
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (probe : SourceRedSeqInsertionProbeRun layout capture source target snapshot before probed accepted)
    (restore : SourceDfsRestoreRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse snapshot childTemporary intervalTemporary probed after) :
    SourceJointCallerMemory after layout ∧ DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧
    after.heap layout.dfs.tree = before.heap layout.dfs.tree ∧ GraphPayloadFrame before after ∧ SnapshotPayloadFrame before after := by
  obtain ⟨current,saved,contents,graphFrame,payloadFrame,treeFrame⟩ := sourceRedSeqInsertionProbeRun_result memory reads probe
  have mode := snapshotDepthMode_attributeFrame (snapshotLevelReads_depthMode reads.levelData) treeFrame
  have result := sourceDfsRestore_targetData (callerGraphStorage_successors current.storage) saved contents
    reads.childKeysUnique reads.childKeysComplete reads.intervalKeysUnique reads.intervalKeysComplete mode restore
  exact ⟨sourceJointCallerMemory_restore current restore,result.1,result.2.trans treeFrame,
    graphPayloadFrame_trans graphFrame (sourceDfsRestore_graphFrame (callerGraphStorage_successors current.storage) restore),
    snapshotPayloadFrame_trans payloadFrame (sourceDfsRestore_snapshotPayloadFrame (callerGraphStorage_successors current.storage) restore)⟩

end LNF.Reducible.DfsD3
