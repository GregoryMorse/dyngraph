module
public import LayerPlainCountState

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

noncomputable def layerPlainPlanPopulations (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (tag : LayerPlainMergedSourceTag) : Nat :=
  (tagFiberListing frees (layerFreeCohortValueTag plan (fun f => layerDegreePositiveBit (value.degree f))) tag).elements.length

theorem layer_plain_actual_cohort_depth (plan : LayerPrefixPlan C F) (f : F) :
    LayerPlainCohortDepthSupport plan.depth (layerPlacementCohort plan (.inr f)) := by
  unfold layerPlacementCohort
  by_cases zero : plan.position (.inr f) = 0
  · simp [zero, LayerPlainCohortDepthSupport]
  · rw [if_neg zero]
    by_cases previous : plan.position (.inr f) = plan.depth
    · rw [if_pos previous]
      change 0 < plan.depth
      omega
    · rw [if_neg previous]
      change 1 < plan.depth
      have bound := plan.bounded (.inr f)
      omega

theorem layer_plain_actual_population_cohort_depth (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (tag : LayerPlainMergedSourceTag)
    (positive : 0 < layerPlainPlanPopulations frees plan value tag) :
    LayerPlainCohortDepthSupport plan.depth tag.fst.fst := by
  let fiber := tagFiberListing frees (layerFreeCohortValueTag plan (fun f => layerDegreePositiveBit (value.degree f))) tag
  change 0 < fiber.elements.length at positive
  cases entries : fiber.elements with
  | nil => simp only [entries, List.length_nil] at positive; omega
  | cons first rest =>
    have same := congrArg (fun t : LayerPlainMergedSourceTag => t.fst.fst) first.property
    change layerPlacementCohort plan (.inr first.val) = tag.fst.fst at same
    rw [← same]
    exact layer_plain_actual_cohort_depth plan first.val

theorem layer_plain_actual_population_return_bound (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) :
    numericPopulationMarkedCount layerPlainMergedSourceTagListing (layerPlainPlanPopulations frees plan value)
      (fun tag => tag.fst.snd) ≤ 1 := by
  classical
  let tag := layerFreeCohortValueTag plan (fun f => layerDegreePositiveBit (value.degree f))
  have grouped := color_population_weighted_sum frees layerPlainMergedSourceTagListing tag
    (fun t => if t.fst.snd then 1 else 0)
  have terms : (layerPlainMergedSourceTagListing.elements.map (fun t =>
      (colorPopulationVector frees tag t).val * (if t.fst.snd then 1 else 0))).sum =
      numericPopulationMarkedCount layerPlainMergedSourceTagListing (layerPlainPlanPopulations frees plan value)
        (fun t => t.fst.snd) := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    change layerPlainPlanPopulations frees plan value t * (if t.fst.snd then 1 else 0) =
      if t.fst.snd then layerPlainPlanPopulations frees plan value t else 0
    cases t.fst.snd <;> simp
  have markCounts : (frees.elements.map (fun f => if (tag f).fst.snd then 1 else 0)).sum =
      selectionSize frees.elements (fun f => plan.ret = some f) := by
    rw [selection_size_computable_filter, boolean_marked_filter_length]
    rfl
  have bound := layer_unique_selection_bound frees (fun f => plan.ret = some f)
    (fun first second firstHit secondHit => Option.some.inj (firstHit.symm.trans secondHit))
  rw [← terms, ← grouped, markCounts]
  exact bound

/-- Every actual state yields count data with proved support guards.
The canonical successor does not choose or retain a free-vertex sample. -/
noncomputable def layerPlainCountStateOfPlan (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) : LayerPlainCountState C where
  focus := plan.focus
  acyclic := plan.acyclic
  depth := plan.depth
  conePosition c := plan.position (.inl c)
  coneBounded c := plan.bounded (.inl c)
  coneEarlier := plan.focusEarlier
  populations := layerPlainPlanPopulations frees plan value
  cohortSupport := layer_plain_actual_population_cohort_depth frees plan value
  returnBound := layer_plain_actual_population_return_bound frees plan value

theorem layer_plain_count_state_of_plan_cones (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (c : C) :
    layerPlacementCohort (layerPlainCountPlan (layerPlainCountStateOfPlan frees plan value)) (.inl c) =
      layerPlacementCohort plan (.inl c) := rfl

theorem layer_plain_count_state_of_plan_populations (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (tag : LayerPlainMergedSourceTag) :
    (tagFiberListing (layerPlainCountFreeListing (layerPlainCountStateOfPlan frees plan value))
      (layerFreeCohortValueTag (layerPlainCountPlan (layerPlainCountStateOfPlan frees plan value))
        (fun f => layerDegreePositiveBit ((layerPlainCountValues (layerPlainCountStateOfPlan frees plan value)).degree f)))
      tag).elements.length = layerPlainPlanPopulations frees plan value tag :=
  layer_plain_count_state_population (layerPlainCountStateOfPlan frees plan value) tag

end ReducibleFlow.Formal


