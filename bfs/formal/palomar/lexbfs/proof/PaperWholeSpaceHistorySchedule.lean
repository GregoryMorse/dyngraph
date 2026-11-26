module
public import PaperWholeSpaceHistoryCalls
public import PaperWholeSpaceHistoryObserve
public import PaperWholeSpaceHistoryReserve

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 3500000

/-! LEX:thm:correct, LEX:thm:complexity and LEX:extra:mixed_sequences.
Construct the actual release-aware action trace from a checked schedule.
The expected charge uses the schedule's exact suffix work. Old word
margins give executable legality at each cut through proved occupancy. -/
namespace DynamicLexBFS.PaperWholeSpaceHistoryCalls
open PaperGrowingStored PaperRawHistoryModel
open PaperWholeSpaceHistoryAlignment

theorem from_schedule {width bits r : Nat} {bounds : Nat → Option Nat}
    {E : Nat → Nat → Bool} {V : List Nat} {reference : State Nat} {actions : List (Action Nat)}
    {final : State Nat} {cost work : Nat} (schedule : Schedule r E V reference actions final cost work)
    (actual : State Nat) (order : List Nat) (data : Witness) (foot : Footprint)
    (stores : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (start : Entry bits E r V order actual data bounds stores)
    (referenceModel : Model E r V order reference) (matched : Aligned actual reference)
    (legal : Fits width bits foot schedule) (below : Below data foot) (reserved : Reserve E V foot) :
    Trace bits r bounds E V order actual data stores actions work := by
  induction schedule generalizing actual order data stores foot with
  | nil model => exact .nil start
  | @cons E V referenceOrder reference action rest final cost work nextOrder model root unique support nextModel tail ih =>
    have equal : order = referenceOrder := selected_agrees E r V order referenceOrder actual reference
      matched start.invariant.logical model
    subst order
    let B := PaperRawEntryModel.budget action V referenceOrder reference
    have sameBudget : PaperRawEntryModel.budget action V referenceOrder actual = B :=
      budget_agrees action V referenceOrder actual reference matched
    have price := step_budget_agrees action E V referenceOrder actual reference matched
    have room := transfer_entry_room width bits action V referenceOrder actual reference matched data foot below legal.1
    obtain ⟨registration,selected,next,returned,invariant,newRoot,newUnique,newSupport,modeled,keys,mean,growth,comparison⟩ :=
      PaperWholeSpaceDispatch.step_with_agreement bits action E r V referenceOrder actual root unique support
        data bounds stores start.modeled start.invariant start.keys room
    have nextMatched := comparison reference model matched
    have equalNext : selected = nextOrder := selected_agrees _ r _ _ _ next _ nextMatched invariant.logical nextModel
    subst selected
    let calls := fun seed => (PaperWholeSpaceDispatch.step bits r action seed (stores seed)).value
    have nextEntry : Entry bits (nextGraph E action) r (nextUniverse V action) nextOrder next returned bounds calls :=
      ⟨invariant,newRoot,newUnique,newSupport,modeled,keys⟩
    have positive : 1 ≤ B := by
      cases action with
      | register v => exact Nat.le_refl _
      | arc ins x y => simp only [B,PaperRawEntryModel.budget]; omega
    have nextReserve := advance_reserve action E V r root unique support foot reserved B positive
    have nextGrowth : PaperTreeCallGrowth.Growth data.tree returned.tree (256 * B) := by rw [← sameBudget]; exact growth
    have nextBelow := returned_below bits _ r _ nextOrder data returned foot B below nextReserve next bounds
      invariant keys newRoot newUnique newSupport calls modeled nextGrowth
    have later := ih next nextOrder returned (advance foot B) calls nextEntry nextModel nextMatched legal.2 nextBelow nextReserve
    rw [← price]
    exact .cons start registration mean later

end DynamicLexBFS.PaperWholeSpaceHistoryCalls
