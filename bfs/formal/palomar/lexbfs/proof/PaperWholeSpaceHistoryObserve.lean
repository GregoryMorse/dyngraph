module
public import PaperWholeSpaceHistoryAlignment
public import PaperRawEntryFacts

@[expose] public section

/-! LEX:thm:correct and LEX:thm:complexity. A history step can use the
checked schedule's exact order and charge. Its rank index identifies each
selected vertex, and the suffix envelope is unchanged by releasing records. -/
namespace DynamicLexBFS.PaperWholeSpaceHistoryAlignment
open PaperGrowingStored

theorem selected_agrees (E : Nat → Nat → Bool) (r : Nat) (V xs ys : List Nat)
    (actual reference : State Nat) (same : Aligned actual reference)
    (actualModel : Model E r V xs actual) (referenceModel : Model E r V ys reference) : xs = ys := by
  have left := actualModel.2.1.core.core.core.rank
  have right := referenceModel.2.1.core.core.core.rank
  apply List.ext_getElem
  · exact actualModel.2.1.core.core.core.core.globalOrder.2.2.symm.trans
      ((congrArg GlobalOrder.State.count same.order).trans referenceModel.2.1.core.core.core.core.globalOrder.2.2)
  · intro i hx hy
    have a := left.2 i
    have b := right.2 i
    change actual.bfs.base.base.base.rank (i+1) = xs[i]? at a
    change reference.bfs.base.base.base.rank (i+1) = ys[i]? at b
    rw [same.rank, List.getElem?_eq_getElem hx] at a
    rw [List.getElem?_eq_getElem hy] at b
    exact Option.some.inj (a.symm.trans b)

private theorem prepared_order (ins : Bool) (state : PaperStoredRegistration.State Nat) (x y : Nat) :
    (PaperEndpointRegistration.prepare ins state x y).1.base.base.base.core.globalOrder =
      state.base.base.base.core.globalOrder := by
  rw [← PaperRawEntryFacts.prepared_apply ins state x y]
  exact congrArg Prod.fst (PaperRegistrationBatchSource.native state (if ins then [x,y] else []))

theorem step_budget_agrees (action : Action Nat) (E : Nat → Nat → Bool) (V order : List Nat)
    (actual reference : State Nat) (same : Aligned actual reference) :
    stepBudget action E V order actual = stepBudget action E V order reference := by
  cases action with
  | register v => rfl
  | arc ins x y =>
    simp only [stepBudget,arcBudget,PaperAllEntry.arcBudget,prepared_order,same.graph,same.order]

end DynamicLexBFS.PaperWholeSpaceHistoryAlignment
