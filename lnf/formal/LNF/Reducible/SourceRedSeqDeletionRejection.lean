module

public import LNF.Reducible.SourceCrosscheckDeletionControl

@[expose] public section

/-! Actual _red_seq_rem explicit rejecting binder branch, including enabled
    crosscheck BEFORE False return. A false-positive error propagates instead
    of returning False. Accepted cleanup and other exception/native domains
    are outside this branch; no oracle verdict is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceRedSeqRejectionPrefixRun (capture : SourceLnfClosureCapture) (args : SourceLnfDeletionArguments)
    (children reverse succ : Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | reject {deleted restored after : OwnedHeap}
      (remove : SourceCallerEdgeRun .remove succ capture.pred args.source args.target before deleted)
      (binder : SourceBindDeletionRejectRun capture args children reverse succ deleted restored)
      (reinsert : SourceCallerEdgeRun .add succ capture.pred args.source args.target restored after) :
      SourceRedSeqRejectionPrefixRun capture args children reverse succ before after

theorem sourceRedSeqRejectionPrefixRun_data {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {args : SourceLnfDeletionArguments} {children reverse succ : Nat} {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred)
    (reads : DfsSnapshotReads before.heap capture.tree children capture.overlay.intervals reverse data)
    (run : SourceRedSeqRejectionPrefixRun capture args children reverse succ before after) :
    DfsSnapshotReads after.heap capture.tree children capture.overlay.intervals reverse data ∧ after.heap capture.tree = before.heap capture.tree ∧
      after.heap succ = before.heap succ ∧ after.heap capture.pred = before.heap capture.pred ∧
      (∀ address, before.owners address = some graphSuccessorRole → nativeSetMembers after.heap address = nativeSetMembers before.heap address) ∧
      CallerGraphStorage after capture.tree children capture.overlay.intervals reverse succ capture.pred := by
  cases run with
  | reject remove binder reinsert => exact sourceCallerActualDeletionRejectRollback_data storage reads remove binder reinsert

theorem sourceRedSeqRejectionPrefixRun_oldGraphOwners {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {args : SourceLnfDeletionArguments} {children reverse succ : Nat} {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred)
    (reads : DfsSnapshotReads before.heap capture.tree children capture.overlay.intervals reverse data)
    (run : SourceRedSeqRejectionPrefixRun capture args children reverse succ before after) :
    ∀ address, before.owners address = some graphSuccessorRole → after.owners address = some graphSuccessorRole := by
  cases run with
  | reject remove binder reinsert =>
    have deletedStorage := sourceCallerEdgeRun_storage storage remove
    have deletedReads := sourceCallerEdgeRun_dfsReads reads remove
    have graphFrame := (sourceBindDeletionReject_originalData deletedStorage deletedReads binder).2.2.1
    intro address owned
    have current := owned
    rw [← sourceCallerEdgeRun_owners remove] at current
    have restored := (graphFrame address graphSuccessorRole current (by simp [GraphPayloadRegion, graphSuccessorRole])).2.trans current
    rw [sourceCallerEdgeRun_owners reinsert]
    exact restored

inductive SourceRedSeqRejectionOutcome where
  | returnedFalse
  | raisedFalsePositive (source target : Int) (diagnostic : Nat)
  deriving DecidableEq

def sourceRedSeqRejectionOutcome : SourceCrosscheckOutcome → SourceRedSeqRejectionOutcome
  | .returnedNone => .returnedFalse
  | .falsePositive source target diagnostic => .raisedFalsePositive source target diagnostic

inductive SourceRedSeqDeletionRejectRun (capture : SourceLnfClosureCapture) (args : SourceLnfDeletionArguments)
    (children reverse succ : Nat) (before : OwnedHeap) : OwnedHeap → SourceRedSeqRejectionOutcome → Prop where
  | caught {reinserted after : OwnedHeap} {outcome : SourceCrosscheckOutcome}
      (binder : SourceRedSeqRejectionPrefixRun capture args children reverse succ before reinserted)
      (crosscheck : SourceCrosscheckDeletionRun capture.tree children capture.overlay.intervals reverse succ capture.pred
        args.source args.target reinserted after outcome) :
      SourceRedSeqDeletionRejectRun capture args children reverse succ before after (sourceRedSeqRejectionOutcome outcome)

theorem sourceRedSeqDeletionRejectRun_data {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {args : SourceLnfDeletionArguments} {children reverse succ : Nat} {outcome : SourceRedSeqRejectionOutcome} {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred)
    (reads : DfsSnapshotReads before.heap capture.tree children capture.overlay.intervals reverse data)
    (run : SourceRedSeqDeletionRejectRun capture args children reverse succ before after outcome) :
    DfsSnapshotReads after.heap capture.tree children capture.overlay.intervals reverse data ∧ after.heap capture.tree = before.heap capture.tree ∧
      after.heap succ = before.heap succ ∧ after.heap capture.pred = before.heap capture.pred ∧
      (∀ address, before.owners address = some graphSuccessorRole → nativeSetMembers after.heap address = nativeSetMembers before.heap address) ∧
      CallerGraphStorage after capture.tree children capture.overlay.intervals reverse succ capture.pred := by
  cases run with
  | caught binder crosscheck =>
    obtain ⟨currentReads, currentTree, currentSucc, currentPred, currentMembers, currentStorage⟩ := sourceRedSeqRejectionPrefixRun_data storage reads binder
    have owners := sourceRedSeqRejectionPrefixRun_oldGraphOwners storage reads binder
    obtain ⟨finalReads, finalTree, finalSucc, finalPred, finalMembers, finalStorage⟩ := sourceCrosscheckDeletionRun_data currentStorage currentReads crosscheck
    exact ⟨finalReads, finalTree.trans currentTree, finalSucc.trans currentSucc, finalPred.trans currentPred,
      fun address owned => (finalMembers address (owners address owned)).trans (currentMembers address owned), finalStorage⟩

theorem sourceRedSeqDeletionRejectRun_return_requires_false {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {args : SourceLnfDeletionArguments} {children reverse succ : Nat}
    (run : SourceRedSeqDeletionRejectRun capture args children reverse succ before after .returnedFalse) :
    ∃ reinserted replayed,
      SourceRedSeqRejectionPrefixRun capture args children reverse succ before reinserted ∧
      SourceCrosscheckDeletionPrefixRun capture.tree children capture.overlay.intervals reverse succ capture.pred
        args.source args.target reinserted replayed false ∧ after = replayed := by
  generalize resultEq : SourceRedSeqRejectionOutcome.returnedFalse = result at run
  cases run with
  | @caught reinserted after outcome binder crosscheck =>
    cases outcome <;> simp [sourceRedSeqRejectionOutcome] at resultEq
    cases crosscheck with
    | check replay finish =>
      cases finish
      exact ⟨reinserted, after, binder, replay, rfl⟩

theorem sourceRedSeqDeletionRejectRun_error_requires_true {before after : OwnedHeap} {capture : SourceLnfClosureCapture}
    {args : SourceLnfDeletionArguments} {children reverse succ diagnostic : Nat}
    (run : SourceRedSeqDeletionRejectRun capture args children reverse succ before after
      (.raisedFalsePositive args.source args.target diagnostic)) :
    ∃ reinserted replayed,
      SourceRedSeqRejectionPrefixRun capture args children reverse succ before reinserted ∧
      SourceCrosscheckDeletionPrefixRun capture.tree children capture.overlay.intervals reverse succ capture.pred
        args.source args.target reinserted replayed true ∧ SourceCrosscheckDiagnosticRun succ replayed diagnostic after := by
  generalize resultEq : SourceRedSeqRejectionOutcome.raisedFalsePositive args.source args.target diagnostic = result at run
  cases run with
  | @caught reinserted after outcome binder crosscheck =>
    cases outcome with
    | returnedNone => simp [sourceRedSeqRejectionOutcome] at resultEq
    | falsePositive source target actualDiagnostic =>
      have same : args.source = source ∧ args.target = target ∧ diagnostic = actualDiagnostic := by
        simpa [sourceRedSeqRejectionOutcome] using resultEq
      rcases same with ⟨sourceEq, targetEq, diagnosticEq⟩
      subst source
      subst target
      subst actualDiagnostic
      cases crosscheck with
      | check replay finish =>
        cases finish with
        | raised message => exact ⟨reinserted, _, binder, replay, message⟩

end LNF.Reducible.DfsD3
