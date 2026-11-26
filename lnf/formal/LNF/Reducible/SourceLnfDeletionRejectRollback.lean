module

public import LNF.Reducible.SourceLnfBinderRestore

public section

/-! Actual paired graph remove -> binder prepare/probe/callback/restore/rethrow
    -> graph reinsertion recovers original DFS and both graph data. Harness
    crosscheck/return, LNF alias/init and other rejection domains remain open. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerActualDeletionRejectRollback_data {before deleted restored after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {args : SourceLnfDeletionArguments} {children reverse succ : Nat}
    {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred)
    (reads : DfsSnapshotReads before.heap capture.tree children capture.overlay.intervals reverse data)
    (remove : SourceCallerEdgeRun .remove succ capture.pred args.source args.target before deleted)
    (reject : SourceBindDeletionRejectRun capture args children reverse succ deleted restored)
    (reinsert : SourceCallerEdgeRun .add succ capture.pred args.source args.target restored after) :
    DfsSnapshotReads after.heap capture.tree children capture.overlay.intervals reverse data ∧ after.heap capture.tree = before.heap capture.tree ∧
      after.heap succ = before.heap succ ∧ after.heap capture.pred = before.heap capture.pred ∧
      (∀ address, before.owners address = some graphSuccessorRole →
        nativeSetMembers after.heap address = nativeSetMembers before.heap address) ∧
      CallerGraphStorage after capture.tree children capture.overlay.intervals reverse succ capture.pred := by
  have deletedStorage := sourceCallerEdgeRun_storage storage remove
  have deletedReads := sourceCallerEdgeRun_dfsReads reads remove
  obtain ⟨restoredReads, restoredTree, graphFrame, restoredStorage⟩ :=
    sourceBindDeletionReject_originalData deletedStorage deletedReads reject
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
  have currentSucc : readSubscript restored.heap (.reference succ) (.integer args.source) = some (.reference successor) := by
    simpa only [readSubscript, restoredSucc, removedSucc] using successorRead
  have currentPred : readSubscript restored.heap (.reference capture.pred) (.integer args.target) = some (.reference predecessor) := by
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
    have replacement : nativeGraphSetUpdate .add predecessor args.source
        (nativeGraphSetUpdate .add successor args.target (nativeSetMembers restored.heap)) address =
        nativeGraphSetUpdate .add predecessor args.source
        (nativeGraphSetUpdate .add successor args.target (nativeSetMembers deleted.heap)) address := by
      funext candidate
      simp only [nativeGraphSetUpdate]
      rw [atAddress]
    exact (congrArg (fun membership => membership address) finalMembership).trans
      (replacement.trans (congrArg (fun membership => membership address) cancelled))
  exact ⟨finalReads, finalTree.trans (restoredTree.trans removedTree),
    finalSucc.trans (restoredSucc.trans removedSucc), finalPred.trans (restoredPred.trans removedPred),
    members, sourceCallerEdgeRun_storage restoredStorage reinsert⟩


end LNF.Reducible.DfsD3
