module

public import LNF.Reducible.SourceDfsGraphRestoreComposition

public section

/-! Literal graph remove -> capture -> complete deletion -> restore -> graph
    reinsert fragment. Both graph registries, receivers and original edge
    presence follow actual source operations and ordinary BEFORE storage.
    LNF rejection control/callbacks, optional snapshot and new nodes are not
    erased or assumed by this fragment theorem. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerEdgeRemove_originalMembership {before deleted : OwnedHeap}
    {tree children intervals reverse succ pred : Nat} {x y : Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (remove : SourceCallerEdgeRun .remove succ pred x y before deleted) :
    ∃ successor predecessor,
      readSubscript before.heap (.reference succ) (.integer x) = some (.reference successor) ∧
      readSubscript before.heap (.reference pred) (.integer y) = some (.reference predecessor) ∧
      nativeSetMembers before.heap successor y ∧ nativeSetMembers before.heap predecessor x := by
  obtain ⟨successor, predecessor, middle, successorRead, predecessorRead, successorOwned, predecessorOwned, first, second⟩ :=
    sourceCallerEdgeRun_currentReceivers storage remove
  have present := sourceNativeGraphSetRemove_requiresMember first
  have currentPresent := sourceNativeGraphSetRemove_requiresMember second
  change nativeSetMembers middle predecessor x at currentPresent
  rw [sourceNativeGraphSetRun_allMembership first] at currentPresent
  have originalPresent : nativeSetMembers before.heap predecessor x := by
    by_cases same : predecessor = successor
    · simp [nativeGraphSetUpdate, same] at currentPresent
      simpa [same] using currentPresent.2
    · simpa [nativeGraphSetUpdate, same] using currentPresent
  exact ⟨successor, predecessor, successorRead, predecessorRead, present, originalPresent⟩

theorem sourceCallerDeletionRollback_fragmentData {before deleted captured probed restored after : OwnedHeap}
    {tree children intervals reverse succ pred tuple childTemporary intervalTemporary : Nat} {x y : Int}
    {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (remove : SourceCallerEdgeRun .remove succ pred x y before deleted)
    (capture : SourceDfsSnapshotRun tree children intervals reverse deleted snapshot tuple captured)
    (probe : SourceDeletionWholeRun tree children intervals reverse succ pred x y captured probed)
    (restore : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary probed restored)
    (reinsert : SourceCallerEdgeRun .add succ pred x y restored after) :
    DfsSnapshotReads after.heap tree children intervals reverse data ∧ after.heap tree = before.heap tree ∧
      after.heap succ = before.heap succ ∧ after.heap pred = before.heap pred ∧
      (∀ address, before.owners address = some graphSuccessorRole →
        nativeSetMembers after.heap address = nativeSetMembers before.heap address) ∧
      CallerGraphStorage after tree children intervals reverse succ pred := by
  have deletedStorage := sourceCallerEdgeRun_storage storage remove
  have deletedReads := sourceCallerEdgeRun_dfsReads reads remove
  obtain ⟨restoredReads, restoredTree, graphFrame, restoredStorage⟩ :=
    sourceCaptureDeletionRestore_graphData deletedStorage deletedReads capture probe restore
  have finalReads := sourceCallerEdgeRun_dfsReads restoredReads reinsert
  obtain ⟨treeEntries, treeOrder, treeTyped⟩ := reads.treeTyped
  obtain ⟨restoredEntries, restoredOrder, restoredTyped⟩ := restoredReads.treeTyped
  have removedTree := sourceCallerEdgeRun_nonSetFrame remove _ _ treeTyped trivial
  have finalTree := sourceCallerEdgeRun_nonSetFrame reinsert _ _ restoredTyped trivial
  obtain ⟨succEntries, succOrder, succTyped⟩ := storage.successors.typed
  obtain ⟨predEntries, predOrder, predTyped⟩ := storage.predecessors.typed
  have removedSucc := sourceCallerEdgeRun_dictionaryFrame succTyped remove
  have removedPred := sourceCallerEdgeRun_dictionaryFrame predTyped remove
  have restoredSucc := (graphFrame _ _ deletedStorage.successors.owned
    (by simp [GraphPayloadRegion, graphDictionaryRole])).1
  have restoredPred := (graphFrame _ _ deletedStorage.predecessors.owned
    (by simp [GraphPayloadRegion, graphDictionaryRole])).1
  have finalSucc := sourceCallerEdgeRun_dictionaryFrame ((restoredSucc.trans removedSucc).trans succTyped) reinsert
  have finalPred := sourceCallerEdgeRun_dictionaryFrame ((restoredPred.trans removedPred).trans predTyped) reinsert
  obtain ⟨successor, predecessor, successorRead, predecessorRead, successorPresent, predecessorPresent⟩ :=
    sourceCallerEdgeRemove_originalMembership storage remove
  have currentSucc : readSubscript restored.heap (.reference succ) (.integer x) = some (.reference successor) := by
    simpa only [readSubscript, restoredSucc, removedSucc] using successorRead
  have currentPred : readSubscript restored.heap (.reference pred) (.integer y) = some (.reference predecessor) := by
    simpa only [readSubscript, restoredPred, removedPred] using predecessorRead
  have removedMembership := sourceCallerEdgeRun_membership storage successorRead predecessorRead remove
  have finalMembership := sourceCallerEdgeRun_membership restoredStorage currentSucc currentPred reinsert
  have cancelled := nativeGraphSetUpdate_remove_add_cancel successorPresent predecessorPresent
  rw [← removedMembership] at cancelled
  have members : ∀ address, before.owners address = some graphSuccessorRole →
      nativeSetMembers after.heap address = nativeSetMembers before.heap address := by
    intro address owned
    have deletedOwned : deleted.owners address = some graphSuccessorRole := by
      rw [sourceCallerEdgeRun_owners remove]
      exact owned
    have heapFrame := (graphFrame address graphSuccessorRole deletedOwned (by simp [GraphPayloadRegion, graphSuccessorRole])).1
    have atAddress : nativeSetMembers restored.heap address = nativeSetMembers deleted.heap address := by
      funext candidate
      simp only [nativeSetMembers, nativeIntSetContains, heapFrame]
    have replacement : nativeGraphSetUpdate .add predecessor x
        (nativeGraphSetUpdate .add successor y (nativeSetMembers restored.heap)) address =
        nativeGraphSetUpdate .add predecessor x
        (nativeGraphSetUpdate .add successor y (nativeSetMembers deleted.heap)) address := by
      funext candidate
      simp only [nativeGraphSetUpdate]
      rw [atAddress]
    exact (congrArg (fun membership => membership address) finalMembership).trans
      (replacement.trans (congrArg (fun membership => membership address) cancelled))
  exact ⟨finalReads, finalTree.trans (restoredTree.trans removedTree),
    finalSucc.trans (restoredSucc.trans removedSucc), finalPred.trans (restoredPred.trans removedPred),
    members, sourceCallerEdgeRun_storage restoredStorage reinsert⟩

end LNF.Reducible.DfsD3
