module

public import LNF.Reducible.SourceDfsCallerMovedCapture

public section

/-! Both actual snapshot branches. The skipped path excludes the active
    deletion from the evaluated classifier and keeps all original data.
    The captured path includes actual pre-deletion subTree allocations and
    composes full capture/probe/restore. No after/frame/caller certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerOptionalDeletion_restoreData {before prepared probed after : OwnedHeap}
    {tree children intervals reverse graph pred : Nat} {x y : Int} {kind : Value}
    {moved : Option Nat} {snapshot : Option DfsRestoreInputs} {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before tree children intervals reverse graph pred)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (prepare : SourceCallerDeletionPrepareRun tree children intervals reverse x y before kind moved snapshot prepared)
    (probe : SourceDeletionWholeRun tree children intervals reverse graph pred x y prepared probed)
    (restore : SourceCallerMaybeRestoreRun tree children intervals reverse snapshot probed after) :
    DfsSnapshotReads after.heap tree children intervals reverse data ∧ after.heap tree = before.heap tree ∧
      GraphPayloadFrame before after ∧ CallerGraphStorage after tree children intervals reverse graph pred := by
  have initial := callerGraphStorage_successors storage
  cases prepare with
  | skipped classify notTree =>
    cases restore with
    | skipped =>
      obtain ⟨frame, graphFrame⟩ := sourceDeletionWhole_classifierNonTree_frames initial classify notTree probe
      have finalReads := dfsSnapshotReads_nonSetFrame reads (fun address object typed nonSet => frame address object typed)
      have current := deletionEffect_storage initial (sourceDeletionWhole_effect initial probe)
      obtain ⟨entries, order, typed⟩ := reads.treeTyped
      exact ⟨finalReads, frame _ _ typed, graphFrame,
        ⟨current.core, graphPayloadFrame_registry storage.successors graphFrame, graphPayloadFrame_registry storage.predecessors graphFrame⟩⟩
  | captured classify subtree capture =>
    have beforeFrame := sourceCallerSubtree_existingFrame subtree
    have beforeGraph := sourceDeletionSubtree_graphFrame initial subtree
    have current := maintainedHistory_projection initial (sourceDeletionSubtree_history subtree)
    have movedStorage : CallerGraphStorage _ tree children intervals reverse graph pred :=
      ⟨current.core, graphPayloadFrame_registry storage.successors beforeGraph, graphPayloadFrame_registry storage.predecessors beforeGraph⟩
    have movedReads := dfsSnapshotReads_nonSetFrame reads (fun address object typed nonSet => beforeFrame address object typed)
    cases restore with
    | restored actual =>
      obtain ⟨finalReads, treeFrame, graphFrame, finalStorage⟩ :=
        sourceCaptureDeletionRestore_graphData movedStorage movedReads capture probe actual
      obtain ⟨entries, order, typed⟩ := reads.treeTyped
      exact ⟨finalReads, treeFrame.trans (beforeFrame _ _ typed), graphPayloadFrame_trans beforeGraph graphFrame, finalStorage⟩

end LNF.Reducible.DfsD3
