module
public import PaperCertificateSpaceDictionary

@[expose] public section

/-! D4: resident member/index support and word layout on the SAME
initialized history. No next-state ownership or space premise is supplied. -/
namespace DynamicLexBFS.PaperCertificateSpaceHistory
open History Completion PaperGrowingStored PaperRawHistoryModel

theorem boundaries {r : Nat} {E : Nat → Nat → Bool} {V : List Nat} {source : State Nat}
    {actions : List (Action Nat)} {final : State Nat} {cost work : Nat}
    (schedule : Schedule r E V source actions final cost work)
    (root : r∈V) (unique : V.Nodup) (support : PaperGraphSupport.Support E V) :
    PaperCertificateSpaceModel.ResidentTree schedule := by
  induction schedule with
  | nil model =>
    exact PaperCertificateSpaceResident.bound _ _ _ _ _ model.2.1.core.core.core.core root unique
      (PaperGraphSupport.support_closed _ _ support)
  | @cons E V order source action rest final cost work nextOrder model hr hn hs nextModel tail ih =>
    obtain ⟨_,_,nextRoot,nextUnique,nextSupport⟩:=(step_correct_bound action E r V order source model hr hn hs).1
    exact ⟨PaperCertificateSpaceResident.bound E r V order source.bfs.base.base.base.core model.2.1.core.core.core.core
      root unique (PaperGraphSupport.support_closed E V support),ih nextRoot nextUnique nextSupport⟩

end DynamicLexBFS.PaperCertificateSpaceHistory
