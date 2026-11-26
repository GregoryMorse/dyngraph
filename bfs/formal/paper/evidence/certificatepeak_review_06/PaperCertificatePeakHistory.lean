module
public import PaperCertificatePeakBound

@[expose] public section

/-! D4: instantiate the certificate ownership/size bound at every state
of the existing initialized history. No space invariant is supplied. -/
namespace DynamicLexBFS.PaperCertificatePeakHistory
open History Completion PaperGrowingStored PaperRawHistoryModel

theorem boundary (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat) (source : State Nat)
    (model : Model E r V order source) (root : r∈V) (unique : V.Nodup) (support : PaperGraphSupport.Support E V) :
    PaperCertificatePeakModel.boundary E V source := by
  exact PaperCertificatePeakBound.model_bound E r V order source.bfs.base.base.base.core
    model.2.1.core.core.core.core root unique (PaperGraphSupport.support_closed E V support)

theorem boundaries {r : Nat} {E : Nat → Nat → Bool} {V : List Nat} {source : State Nat}
    {actions : List (Action Nat)} {final : State Nat} {cost work : Nat}
    (schedule : Schedule r E V source actions final cost work)
    (root : r∈V) (unique : V.Nodup) (support : PaperGraphSupport.Support E V) :
    PaperCertificatePeakModel.BoundaryTree schedule := by
  induction schedule with
  | nil model => exact boundary _ _ _ _ _ model root unique support
  | @cons E V order source action rest final cost work nextOrder model hr hn hs nextModel tail ih =>
    obtain ⟨_,_,nextRoot,nextUnique,nextSupport⟩:=(step_correct_bound action E r V order source model hr hn hs).1
    exact ⟨boundary E r V order source model root unique support,ih nextRoot nextUnique nextSupport⟩

end DynamicLexBFS.PaperCertificatePeakHistory
