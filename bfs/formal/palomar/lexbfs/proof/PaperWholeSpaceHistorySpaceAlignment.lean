module
public import PaperWholeSpaceHistorySchedule
public import PaperWholeSpaceStepBankJoin
public import PaperWholeSpaceHistoryModel

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 3500000

/-! LEX:complexity:certificate_space. Carry the dictionary bound across
the checked schedule. At each action the current representation and the
schedule's word margin give the local bound and the next lawful entry. -/
namespace DynamicLexBFS.PaperWholeSpaceHistoryCalls
open PaperGrowingStored PaperRawHistoryModel
open PaperWholeSpaceHistoryAlignment

theorem bank_tree_and_alignment {width bits r : Nat}
    {E : Nat → Nat → Bool} {V : List Nat} {reference : State Nat} {actions : List (Action Nat)}
    {final : State Nat} {cost work : Nat} (schedule : Schedule r E V reference actions final cost work)
    (actual : State Nat) (order : List Nat) (data : Witness) (foot : Footprint)
    (stores : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (start : Entry bits E r V order actual data (fun _ => none) stores)
    (referenceModel : Model E r V order reference) (matched : Aligned actual reference)
    (legal : Fits width bits foot schedule) (below : Below data foot) (reserved : Reserve E V foot) :
    PaperWholeSpaceHistory.BankTree (bits:=bits) stores schedule ∧
      PaperWholeSpaceHistory.AlignedTree (bits:=bits) stores schedule := by
  induction schedule generalizing actual order data stores foot with
  | @nil E V referenceOrder reference model =>
    have equal : order = referenceOrder :=
      selected_agrees E r V order referenceOrder actual reference matched start.invariant.logical model
    subst order
    exact ⟨True.intro,actual,data,start,matched⟩
  | @cons E V referenceOrder reference action rest final cost work nextOrder model root unique support nextModel tail ih =>
    have equal : order = referenceOrder := selected_agrees E r V order referenceOrder actual reference
      matched start.invariant.logical model
    subst order
    let B := PaperRawEntryModel.budget action V referenceOrder reference
    have sameBudget : PaperRawEntryModel.budget action V referenceOrder actual = B :=
      budget_agrees action V referenceOrder actual reference matched
    have room := transfer_entry_room width bits action V referenceOrder actual reference matched data foot below legal.1
    obtain ⟨registration,selected,next,returned,invariant,newRoot,newUnique,newSupport,modeled,keys,mean,growth,comparison⟩ :=
      PaperWholeSpaceDispatch.step_with_agreement bits action E r V referenceOrder actual root unique support
        data (fun _ => none) stores start.modeled start.invariant start.keys room
    have nextMatched := comparison reference model matched
    have equalNext : selected = nextOrder := selected_agrees _ r _ _ _ next _ nextMatched invariant.logical nextModel
    subst selected
    let calls := fun seed => (PaperWholeSpaceDispatch.step bits r action seed (stores seed)).value
    have nextEntry : Entry bits (nextGraph E action) r (nextUniverse V action) nextOrder next returned (fun _ => none) calls :=
      ⟨invariant,newRoot,newUnique,newSupport,modeled,keys⟩
    have positive : 1 ≤ B := by
      cases action with
      | register v => exact Nat.le_refl _
      | arc ins x y => simp only [B,PaperRawEntryModel.budget]; omega
    have nextReserve := advance_reserve action E V r root unique support foot reserved B positive
    have nextGrowth : PaperTreeCallGrowth.Growth data.tree returned.tree (256 * B) := by rw [← sameBudget]; exact growth
    have nextBelow := returned_below bits _ r _ nextOrder data returned foot B below nextReserve next (fun _ => none)
      invariant keys newRoot newUnique newSupport calls modeled nextGrowth
    have later := ih next nextOrder returned (advance foot B) calls nextEntry nextModel nextMatched legal.2 nextBelow nextReserve
    have bank := PaperWholeSpaceDispatch.step_bank_peak bits action E r V referenceOrder actual root unique support
      data (fun _ => none) stores start.modeled start.invariant start.keys room registration
    exact ⟨⟨bank,later.1⟩,⟨⟨actual,data,start,matched⟩,later.2⟩⟩

end DynamicLexBFS.PaperWholeSpaceHistoryCalls
