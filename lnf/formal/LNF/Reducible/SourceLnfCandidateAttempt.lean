module

public import LNF.Reducible.SourceLnfCandidateSeeds

public section

/-! Actual len(b)!=0 AND collapse(head,b) is None control, after both
    source seed comprehensions. Empty skips the call; None rejects with
    produced private state, body reference continues with produced state. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceLnfCandidateAttemptRun (capture : SourceLnfClosureCapture) (excludeHead : Bool) (head : Int)
    (before : OwnedHeap) : OwnedHeap → Bool → Prop where
  | empty {seeds : Nat} {after : OwnedHeap}
      (build : SourceLnfCandidateSeedsRun capture excludeHead head before seeds after)
      (empty : deletionSetLength after.heap seeds = some 0) : SourceLnfCandidateAttemptRun capture excludeHead head before after true
  | rejected {seeds : Nat} {built after : OwnedHeap} {size : Nat}
      (build : SourceLnfCandidateSeedsRun capture excludeHead head before seeds built)
      (length : deletionSetLength built.heap seeds = some size) (positive : 0 < size)
      (call : SourceLnfCollapseCallRun capture (.local capture.overlay.collapseToken) head seeds built after .none) :
      SourceLnfCandidateAttemptRun capture excludeHead head before after false
  | accepted {seeds body : Nat} {built after : OwnedHeap} {size : Nat}
      (build : SourceLnfCandidateSeedsRun capture excludeHead head before seeds built)
      (length : deletionSetLength built.heap seeds = some size) (positive : 0 < size)
      (call : SourceLnfCollapseCallRun capture (.local capture.overlay.collapseToken) head seeds built after (.reference body)) :
      SourceLnfCandidateAttemptRun capture excludeHead head before after true

theorem sourceLnfCandidateAttemptRun_protect {origin : Heap} {before after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {excludeHead : Bool} {head : Int} {accepted : Bool}
    (memory : SourceLnfOverlayMemory origin before capture.overlay) (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfCandidateAttemptRun capture excludeHead head before after accepted) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after capture.overlay := by
  cases run with
  | empty build empty =>
    have first := sourceLnfCandidateSeedsRun_protect memory oldFrame build
    exact ⟨first.1, first.2.1⟩
  | rejected build length positive call =>
    have first := sourceLnfCandidateSeedsRun_protect memory oldFrame build
    exact sourceLnfCollapseCallRun_protect first.2.1 first.1 call
  | accepted build length positive call =>
    have first := sourceLnfCandidateSeedsRun_protect memory oldFrame build
    exact sourceLnfCollapseCallRun_protect first.2.1 first.1 call

end LNF.Reducible.DfsD3
