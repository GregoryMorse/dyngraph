module
public import PaperWholeSpaceActiveBankPoints
public import PaperWholeSpaceEntryScratch

@[expose] public section

/-! LEX:complexity:certificate_space. Charge simultaneous ownership on
the same action history with the fixed theorem coefficient. The product
of bank, heap and scratch observations overapproximates their aligned
execution points. Each coordinate comes from actual clients; each tail
uses the returned stores for the same seed. -/
namespace DynamicLexBFS.PaperWholeSpaceHistory
open PaperGrowingStored PaperRawHistoryModel PaperVerifierMeter
open PaperCertificatePeakProgram (Snapshot bounded nodes)
open PaperWholeSpaceCorrectionPoints (Within)
open PaperTimeClausesModel (globalMeasure)

def BankTree {width bits r : Nat}
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State) :
    {E : Nat → Nat → Bool} → {V : List Nat} → {source : State Nat} →
    {actions : List (Action Nat)} → {final : State Nat} → {cost work : Nat} →
    Schedule r E V source actions final cost work → Prop
  | _,_,_,_,_,_,_,.nil _ => True
  | _,_,_,_,_,_,_,@Schedule.cons _ E V _ _ action _ _ _ _ _ _ _ _ _ _ tail =>
    (∀ seed, Within (350000*(globalMeasure action E V+1))
      (PaperWholeSpaceDispatch.stepBankPoints bits r action seed (old seed))) ∧
    BankTree (bits:=bits) (fun seed => (PaperWholeSpaceDispatch.step bits r action seed (old seed)).value) tail

def UpdateSpaceTree {width bits r : Nat}
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State) :
    {E : Nat → Nat → Bool} → {V : List Nat} → {source : State Nat} →
    {actions : List (Action Nat)} → {final : State Nat} → {cost work : Nat} →
    Schedule r E V source actions final cost work → Prop
  | _,_,_,_,_,_,_,.nil _ => True
  | _,_,_,_,_,_,_,@Schedule.cons _ E V order source action _ _ _ _ _ model root unique support _ tail =>
    (∀ seed bankWords, bankWords∈PaperWholeSpaceDispatch.stepBankPoints bits r action seed (old seed) →
      ∀ heap : Snapshot, heap∈PaperWholeSpaceEntryHeap.points action E r V order source model root unique support →
        ∀ scratch, scratch∈PaperWholeSpaceEntryScratch.points action E r V order source model root unique support →
          bounded heap ∧ bankWords+8*nodes heap+scratch+16≤1048576*(globalMeasure action E V+1)) ∧
    UpdateSpaceTree (bits:=bits) (fun seed => (PaperWholeSpaceDispatch.step bits r action seed (old seed)).value) tail

theorem update_space_from_banks {width bits r : Nat}
    {E : Nat → Nat → Bool} {V : List Nat} {source : State Nat}
    {actions : List (Action Nat)} {final : State Nat} {cost work : Nat}
    (schedule : Schedule r E V source actions final cost work)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State) (banks : BankTree (bits:=bits) old schedule) :
    UpdateSpaceTree (bits:=bits) old schedule := by
  induction schedule generalizing old with
  | nil model => exact True.intro
  | @cons E V order source action rest final cost work nextOrder model root unique support nextModel tail ih =>
    refine ⟨?_,ih _ banks.2⟩
    intro seed bankWords member heap native scratch space
    have used := banks.1 seed bankWords member
    obtain ⟨valid,count⟩ := PaperWholeSpaceEntryHeapBound.step_bound action E r V order source model root unique support heap native
    have temporary := PaperWholeSpaceEntryScratch.bounded_points action E r V order source model root unique support scratch space
    exact ⟨valid,by omega⟩

end DynamicLexBFS.PaperWholeSpaceHistory
