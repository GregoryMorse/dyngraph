module

public import LNF.Reducible.SourceOfflineTarjanRun
import LNF.Reducible.SourceDfsRestoreTargetData
import LNF.Reducible.SourceDfsRestoreTargetFrames

public section

/-! Actual enabled deletion crosscheck prefix: capture BEFORE temporary paired
    remove, complete DFS replay, mutable offline verdict, restore and readd.
    Either verdict is allowed. The diagnostic raise/harness return are separate.
    No after storage/frame/data/accepted-oracle/idempotence premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCaptureRemoveDeletionOfflineRestore_originalData {before captured deleted probed checked after : OwnedHeap}
    {tree children intervals reverse graph pred tuple childTemporary intervalTemporary : Nat}
    {source target : Int} {verdict : Bool} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before tree children intervals reverse graph pred)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (save : SourceDfsSnapshotRun tree children intervals reverse before snapshot tuple captured)
    (remove : SourceCallerEdgeRun .remove graph pred source target captured deleted)
    (probe : SourceDeletionWholeRun tree children intervals reverse graph pred source target deleted probed)
    (oracle : SourceOfflineTarjanRun pred tree intervals reverse probed checked verdict)
    (restore : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary checked after) :
    DfsSnapshotReads after.heap tree children intervals reverse data ∧ after.heap tree = before.heap tree ∧
      GraphPayloadFrame deleted after ∧ CallerGraphStorage after tree children intervals reverse graph pred := by
  have initial := callerGraphStorage_successors storage
  have history := sourceDfsSnapshot_history initial save
  have capturedStorage := sourceDfsSnapshot_maintained initial save
  have childField := sourcePrimitiveHistory_succField initial (sourceDfsSnapshot_childField save) history
  have saved := sourceDfsSnapshot_savedMemory initial save
  have contents := sourceDfsSnapshot_contents reads save
  have f1 := sourceDfsSnapshot_graphFrame initial save
  have capturedCaller : CallerGraphStorage captured tree children intervals reverse graph pred :=
    ⟨capturedStorage.core, graphPayloadFrame_registry storage.successors f1, graphPayloadFrame_registry storage.predecessors f1⟩
  have deletedCaller := sourceCallerEdgeRun_storage capturedCaller remove
  have deletedStorage := callerGraphStorage_successors deletedCaller
  have deletedSaved := sourceCallerEdgeRun_snapshotContents capturedCaller saved contents remove
  obtain ⟨initialEntries, initialOrder, initialTyped⟩ := reads.treeTyped
  have captureTree := sourceDfsSnapshot_existingFrame save _ _ initialTyped
  have removeTree := sourceCallerEdgeRun_nonSetFrame remove _ _ (captureTree.trans initialTyped) trivial
  have deletedChildField : readAttribute deleted.heap (.reference tree) "succ" = some (.reference children) := by
    simpa only [readAttribute, removeTree] using childField
  have preserved := sourceDeletionWhole_snapshotContents deletedStorage deletedChildField deletedSaved.2 deletedSaved.1 probe
  have probedStorage := deletionEffect_storage deletedStorage (sourceDeletionWhole_effect deletedStorage probe)
  have f2 := sourceDeletionWhole_graphFrame deletedStorage deletedChildField probe
  have currentCaller : CallerGraphStorage probed tree children intervals reverse graph pred :=
    ⟨probedStorage.core, graphPayloadFrame_registry deletedCaller.successors f2, graphPayloadFrame_registry deletedCaller.predecessors f2⟩
  have oracleResult := sourceOfflineTarjanRun_callerStorage currentCaller oracle
  have checkedStorage := callerGraphStorage_successors oracleResult.1
  have checkedSaved := sourceOfflineTarjanRun_savedMemory probedStorage.core.live preserved.2 oracle
  have checkedContents := sourceOfflineTarjanRun_snapshotContents probedStorage.core.live preserved.1 oracle
  obtain ⟨treeEntries, treeOrder, treeTyped⟩ := reads.treeTyped
  have captureFrame := sourceDfsSnapshot_existingFrame save _ _ treeTyped
  have probeFrame := sourceMaintainedHistory_attributeFrame deletedStorage (removeTree.trans (captureFrame.trans treeTyped)) (sourceDeletionWhole_effect deletedStorage probe).1
  have oracleFrame := sourceOfflineTarjanRun_originalObjects probedStorage.core.live oracle _ _
    (probeFrame.trans (removeTree.trans (captureFrame.trans treeTyped)))
  have treeBefore := oracleFrame.trans (probeFrame.trans (removeTree.trans captureFrame))
  have mode := snapshotDepthMode_attributeFrame (snapshotLevelReads_depthMode reads.levelData) treeBefore
  have restored := sourceDfsRestore_targetData checkedStorage checkedSaved checkedContents
    reads.childKeysUnique reads.childKeysComplete reads.intervalKeysUnique reads.intervalKeysComplete mode restore
  have f4 := sourceDfsRestore_graphFrame checkedStorage restore
  have finalGraph := graphPayloadFrame_trans f2 (graphPayloadFrame_trans oracleResult.2 f4)
  have finalStorage := sourceDfsRestore_maintained checkedStorage restore
  exact ⟨restored.1, restored.2.trans treeBefore, finalGraph,
    ⟨finalStorage.core, graphPayloadFrame_registry deletedCaller.successors finalGraph, graphPayloadFrame_registry deletedCaller.predecessors finalGraph⟩⟩

theorem sourceCrosscheckDeletionReplay_data {before captured deleted probed checked restored after : OwnedHeap}
    {tree children intervals reverse succ pred tuple childTemporary intervalTemporary : Nat}
    {source target : Int} {verdict : Bool} {snapshot : DfsRestoreInputs}
    {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (save : SourceDfsSnapshotRun tree children intervals reverse before snapshot tuple captured)
    (remove : SourceCallerEdgeRun .remove succ pred source target captured deleted)
    (probe : SourceDeletionWholeRun tree children intervals reverse succ pred source target deleted probed)
    (oracle : SourceOfflineTarjanRun pred tree intervals reverse probed checked verdict)
    (restore : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary checked restored)
    (reinsert : SourceCallerEdgeRun .add succ pred source target restored after) :
    DfsSnapshotReads after.heap tree children intervals reverse data ∧ after.heap tree = before.heap tree ∧
      after.heap succ = before.heap succ ∧ after.heap pred = before.heap pred ∧
      (∀ address, before.owners address = some graphSuccessorRole →
        nativeSetMembers after.heap address = nativeSetMembers before.heap address) ∧
      CallerGraphStorage after tree children intervals reverse succ pred := by
  have initial := callerGraphStorage_successors storage
  have capturedStorage := sourceDfsSnapshot_maintained initial save
  have captureGraph := sourceDfsSnapshot_graphFrame initial save
  have capturedCaller : CallerGraphStorage captured tree children intervals reverse succ pred :=
    ⟨capturedStorage.core, graphPayloadFrame_registry storage.successors captureGraph, graphPayloadFrame_registry storage.predecessors captureGraph⟩
  have deletedStorage := sourceCallerEdgeRun_storage capturedCaller remove
  obtain ⟨restoredReads, restoredTree, graphFrame, restoredStorage⟩ :=
    sourceCaptureRemoveDeletionOfflineRestore_originalData storage reads save remove probe oracle restore
  have finalReads := sourceCallerEdgeRun_dfsReads restoredReads reinsert
  obtain ⟨treeEntries, treeOrder, treeTyped⟩ := reads.treeTyped
  obtain ⟨restoredEntries, restoredOrder, restoredTyped⟩ := restoredReads.treeTyped
  have finalTree := sourceCallerEdgeRun_nonSetFrame reinsert _ _ restoredTyped trivial
  obtain ⟨succEntries, succOrder, succTyped⟩ := storage.successors.typed
  obtain ⟨predEntries, predOrder, predTyped⟩ := storage.predecessors.typed
  have capturedSucc := (captureGraph _ _ storage.successors.owned (by simp [GraphPayloadRegion, graphDictionaryRole])).1
  have capturedPred := (captureGraph _ _ storage.predecessors.owned (by simp [GraphPayloadRegion, graphDictionaryRole])).1
  have removedSucc := sourceCallerEdgeRun_dictionaryFrame (capturedSucc.trans succTyped) remove
  have removedPred := sourceCallerEdgeRun_dictionaryFrame (capturedPred.trans predTyped) remove
  have restoredSucc := (graphFrame _ _ deletedStorage.successors.owned
    (by simp [GraphPayloadRegion, graphDictionaryRole])).1
  have restoredPred := (graphFrame _ _ deletedStorage.predecessors.owned
    (by simp [GraphPayloadRegion, graphDictionaryRole])).1
  have finalSucc := sourceCallerEdgeRun_dictionaryFrame ((restoredSucc.trans (removedSucc.trans capturedSucc)).trans succTyped) reinsert
  have finalPred := sourceCallerEdgeRun_dictionaryFrame ((restoredPred.trans (removedPred.trans capturedPred)).trans predTyped) reinsert
  obtain ⟨successor, predecessor, successorRead, predecessorRead, successorPresent, predecessorPresent⟩ :=
    sourceCallerEdgeRemove_originalMembership capturedCaller remove
  have currentSucc : readSubscript restored.heap (.reference succ) (.integer source) = some (.reference successor) := by
    simpa only [readSubscript, restoredSucc, removedSucc] using successorRead
  have currentPred : readSubscript restored.heap (.reference pred) (.integer target) = some (.reference predecessor) := by
    simpa only [readSubscript, restoredPred, removedPred] using predecessorRead
  have removedMembership := sourceCallerEdgeRun_membership capturedCaller successorRead predecessorRead remove
  have finalMembership := sourceCallerEdgeRun_membership restoredStorage currentSucc currentPred reinsert
  have cancelled := nativeGraphSetUpdate_remove_add_cancel successorPresent predecessorPresent
  rw [← removedMembership] at cancelled
  have members : ∀ address, before.owners address = some graphSuccessorRole →
      nativeSetMembers after.heap address = nativeSetMembers before.heap address := by
    intro address owned
    have deletedOwned : deleted.owners address = some graphSuccessorRole := by
      rw [sourceCallerEdgeRun_owners remove]
      exact (captureGraph address graphSuccessorRole owned (by simp [GraphPayloadRegion, graphSuccessorRole])).2.trans owned
    have heapFrame := (graphFrame address graphSuccessorRole deletedOwned (by simp [GraphPayloadRegion, graphSuccessorRole])).1
    have atAddress : nativeSetMembers restored.heap address = nativeSetMembers deleted.heap address := by
      funext candidate
      simp only [nativeSetMembers, nativeIntSetContains, heapFrame]
    have replacement : nativeGraphSetUpdate .add predecessor source
        (nativeGraphSetUpdate .add successor target (nativeSetMembers restored.heap)) address =
        nativeGraphSetUpdate .add predecessor source
        (nativeGraphSetUpdate .add successor target (nativeSetMembers deleted.heap)) address := by
      funext candidate
      simp only [nativeGraphSetUpdate]
      rw [atAddress]
    have atCapture : nativeSetMembers captured.heap address = nativeSetMembers before.heap address := by
      have frame := (captureGraph address graphSuccessorRole owned (by simp [GraphPayloadRegion, graphSuccessorRole])).1
      funext candidate
      simp only [nativeSetMembers, nativeIntSetContains, frame]
    exact (congrArg (fun membership => membership address) finalMembership).trans
      (replacement.trans ((congrArg (fun membership => membership address) cancelled).trans atCapture))
  exact ⟨finalReads, finalTree.trans restoredTree,
    finalSucc.trans (restoredSucc.trans (removedSucc.trans capturedSucc)), finalPred.trans (restoredPred.trans (removedPred.trans capturedPred)),
    members, sourceCallerEdgeRun_storage restoredStorage reinsert⟩

end LNF.Reducible.DfsD3
