module

public import LNF.Reducible.SourceLnfRejectionRestore

public section

/-! Actual binder optional prepare, full probe, SAME callback, optional restore
    and rethrow. Explicit rejection excludes the skipped snapshot path; no
    callback/frame/current owner/restore data certificate is supplied. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceBindDeletionReject_originalData {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {args : SourceLnfDeletionArguments} {children reverse graph : Nat} {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse graph capture.pred)
    (reads : DfsSnapshotReads before.heap capture.tree children capture.overlay.intervals reverse data)
    (run : SourceBindDeletionRejectRun capture args children reverse graph before after) :
    DfsSnapshotReads after.heap capture.tree children capture.overlay.intervals reverse data ∧
      after.heap capture.tree = before.heap capture.tree ∧ GraphPayloadFrame before after ∧
      CallerGraphStorage after capture.tree children capture.overlay.intervals reverse graph capture.pred := by
  cases run with
  | rethrow prepare probe movedBinding callback restore =>
    cases prepare with
    | skipped classify notTree =>
      have impossible := sourceLnfDeletionRejectRun_moved callback
      simp [sourceLnfMovedArgument] at movedBinding
      exact False.elim (impossible movedBinding)
    | captured classify subtree save =>
      have initial := callerGraphStorage_successors storage
      have first := sourceCallerSubtree_existingFrame subtree
      have firstGraph := sourceDeletionSubtree_graphFrame initial subtree
      have current := maintainedHistory_projection initial (sourceDeletionSubtree_history subtree)
      have movedStorage : CallerGraphStorage _ capture.tree children capture.overlay.intervals reverse graph capture.pred :=
        ⟨current.core, graphPayloadFrame_registry storage.successors firstGraph, graphPayloadFrame_registry storage.predecessors firstGraph⟩
      have movedReads := dfsSnapshotReads_nonSetFrame reads (fun address object typed _ => first address object typed)
      cases restore with
      | restored actual =>
        have result := sourceCaptureDeletionCallbackRestore_originalData movedStorage movedReads save probe callback actual
        obtain ⟨entries, order, typed⟩ := reads.treeTyped
        exact ⟨result.1, result.2.1.trans (first _ _ typed), graphPayloadFrame_trans firstGraph result.2.2.1, result.2.2.2⟩

end LNF.Reducible.DfsD3
