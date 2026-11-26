module
public import LayerPlainProductionInitialUnplaced

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

/-- The virtual marker total in an actual count state is the literal
number of named return vertices, irrespective of its physical degree. -/
theorem layer_plain_actual_virtual_marker_count (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) :
    layerPlainVirtualCount (layerPlainCountStateOfPlan frees plan value) =
      selectionSize frees.elements (fun f => plan.ret = some f) := by
  let tag := layerFreeCohortValueTag plan (fun f => layerDegreePositiveBit (value.degree f))
  have grouped := color_population_weighted_sum frees layerPlainMergedSourceTagListing tag
    (fun t => if t.fst.snd then 1 else 0)
  have terms : (layerPlainMergedSourceTagListing.elements.map (fun t =>
      (colorPopulationVector frees tag t).val * (if t.fst.snd then 1 else 0))).sum =
      layerPlainVirtualCount (layerPlainCountStateOfPlan frees plan value) := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    change layerPlainPlanPopulations frees plan value t * (if t.fst.snd then 1 else 0) =
      if t.fst.snd then layerPlainPlanPopulations frees plan value t else 0
    cases t.fst.snd <;> simp
  have marks : (frees.elements.map (fun f => if (tag f).fst.snd then 1 else 0)).sum =
      selectionSize frees.elements (fun f => plan.ret = some f) := by
    rw [selection_size_computable_filter, boolean_marked_filter_length]
    rfl
  exact terms.symm.trans (grouped.symm.trans marks)

theorem layer_plain_zero_degree_pending_tag (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (zero : ∀ f, value.degree f = 0) (f : F) :
    layerFreeCohortValueTag plan (fun g => layerDegreePositiveBit (value.degree g)) f =
      ((.unplaced, true), false) ↔ plan.ret = some f ∧ plan.position (.inr f) = 0 := by
  constructor
  · intro same
    have cohort := congrArg (fun tag : LayerPlainMergedSourceTag => tag.fst.fst) same
    have marked := congrArg (fun tag : LayerPlainMergedSourceTag => tag.fst.snd) same
    change layerPlacementCohort plan (.inr f) = .unplaced at cohort
    change decide (plan.ret = some f) = true at marked
    exact ⟨of_decide_eq_true marked, (layer_placement_cohort_unplaced plan (.inr f)).mp cohort⟩
  · intro pending
    have cohort := (layer_placement_cohort_unplaced plan (.inr f)).mpr pending.2
    simp [layerFreeCohortValueTag, layerFreeCohortTag, cohort, pending.1, zero f, layerDegreePositiveBit]

theorem layer_plain_zero_degree_pending_population (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (zero : ∀ f, value.degree f = 0) :
    layerPlainVirtualCohortCount (layerPlainCountStateOfPlan frees plan value) .unplaced =
      selectionSize frees.elements (fun f => plan.ret = some f ∧ plan.position (.inr f) = 0) := by
  change (subtypeListing frees (fun f => layerFreeCohortValueTag plan
    (fun g => layerDegreePositiveBit (value.degree g)) f = ((.unplaced, true), false))).elements.length = _
  rw [selection_size_listing]
  have predicates : (fun f => layerFreeCohortValueTag plan
      (fun g => layerDegreePositiveBit (value.degree g)) f = ((.unplaced, true), false)) =
        (fun f => plan.ret = some f ∧ plan.position (.inr f) = 0) :=
    funext (fun f => propext (layer_plain_zero_degree_pending_tag plan value zero f))
  rw [predicates]

/-- In the zero-degree initial branch, absent/pending/placed status is
exactly the optional return's literal placement status. -/
theorem layer_plain_zero_degree_return_status (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (zero : ∀ f, value.degree f = 0) :
    layerPlainReturnStatus (layerPlainCountStateOfPlan frees plan value) =
      match plan.ret with
      | none => 0
      | some r => if plan.position (.inr r) = 0 then 1 else 2 := by
  unfold layerPlainReturnStatus
  rw [layer_plain_actual_virtual_marker_count, layer_plain_zero_degree_pending_population frees plan value zero]
  cases named : plan.ret with
  | none =>
    simp [selectionSize]
  | some r =>
    have total := selection_size_unique_bit_indicator frees (fun f => plan.ret = some f)
      (fun a b left right => Option.some.inj (left.symm.trans right))
    have pending := selection_size_unique_bit_indicator frees
      (fun f => plan.ret = some f ∧ plan.position (.inr f) = 0)
      (fun a b left right => Option.some.inj (left.1.symm.trans right.1))
    rw [named] at total pending
    rw [total, pending]
    by_cases idle : plan.position (.inr r) = 0 <;> simp [idle, bitValue]

/-- Choosing the pending return is exactly the status update used by
the production cache; leaving it unchosen preserves absent/pending. -/
theorem layer_plain_zero_degree_initial_return_update (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (first : plan.depth = 0) (selected : LayerNextSelection plan)
    (before after : LayerTrackedValues F) (beforeZero : ∀ f, before.degree f = 0)
    (afterZero : ∀ f, after.degree f = 0) :
    layerPlainReturnStatus (layerPlainCountStateOfPlan frees (layerSelectionSuccessor plan selected) after) =
      if layerSelectionReturnBit plan selected.val then 2
        else layerPlainReturnStatus (layerPlainCountStateOfPlan frees plan before) := by
  rw [layer_plain_zero_degree_return_status frees _ after afterZero,
    layer_plain_zero_degree_return_status frees _ before beforeZero]
  cases named : plan.ret with
  | none =>
    have notSelected : layerSelectionReturnBit plan selected.val = false := by
      simp [layerSelectionReturnBit, named]
    simp [layerSelectionSuccessor, layerPrefixNextPlan, named, notSelected]
  | some r =>
    have oldZero : plan.position (.inr r) = 0 := by
      have bound := plan.bounded (.inr r)
      omega
    by_cases selectedReturn : selected.val (.inr r)
    · have bit := (layer_selection_return_bit_at plan selected.val r named).mpr selectedReturn
      simp [layerSelectionSuccessor, layerPrefixNextPlan, layerPlacementNextPosition,
        named, selectedReturn, bit]
    · have bit : layerSelectionReturnBit plan selected.val = false := by
        apply Bool.eq_false_iff.mpr
        exact fun yes => selectedReturn ((layer_selection_return_bit_at plan selected.val r named).mp yes)
      simp [layerSelectionSuccessor, layerPrefixNextPlan, layerPlacementNextPosition,
        named, oldZero, selectedReturn, bit]

end ReducibleFlow.Formal

