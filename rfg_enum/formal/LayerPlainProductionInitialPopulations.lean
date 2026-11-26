module
public import LayerPlainProductionSelectionSizes

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

/-- Re-reading the literal canonical count plan and its bit values
recovers the original count state exactly. -/
theorem layer_plain_count_state_roundtrip (state : LayerPlainCountState C) :
    layerPlainCountStateOfPlan (layerPlainCountFreeListing state)
      (layerPlainCountPlan state) (layerPlainCountValues state) = state := by
  unfold layerPlainCountStateOfPlan
  apply layer_plain_count_state_ext
  · rfl
  · rfl
  · funext c
    change (layerPlainCountPlan state).position (.inl c) = state.conePosition c
    dsimp only [layerPlainCountPlan]
  · funext tag
    dsimp only [layerPlainPlanPopulations]
    exact layer_plain_count_state_population state tag

theorem layer_plain_zero_degree_population_guard (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (zero : ∀ f, value.degree f = 0) :
    LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan value).populations := by
  intro tag positive _
  obtain ⟨f, same⟩ := finite_tag_positive_fiber_witness frees
    (layerFreeCohortValueTag plan (fun f => layerDegreePositiveBit (value.degree f))) tag positive
  have bit := congrArg Prod.snd same
  change layerDegreePositiveBit (value.degree f) = tag.snd at bit
  rw [zero f] at bit
  exact bit.symm

theorem layer_plain_zero_degree_previous_tag (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (value : LayerTrackedValues F)
    (zero : ∀ f, value.degree f = 0) (f : F) :
    layerFreeCohortValueTag (layerSelectionSuccessor plan selected)
      (fun g => layerDegreePositiveBit (value.degree g)) f = ((.previous, false), false) ↔
        LayerRegimeFreshAllowed plan selected f := by
  constructor
  · intro same
    have cohort := congrArg (fun tag : LayerPlainMergedSourceTag => tag.fst.fst) same
    have marked := congrArg (fun tag : LayerPlainMergedSourceTag => tag.fst.snd) same
    change layerPlacementCohort (layerSelectionSuccessor plan selected) (.inr f) = .previous at cohort
    change decide (plan.ret = some f) = false at marked
    exact ⟨(layer_successor_previous_iff_selected plan selected f).mp cohort, of_decide_eq_false marked⟩
  · intro fresh
    have cohort := (layer_successor_previous_iff_selected plan selected f).mpr fresh.1
    change ((layerPlacementCohort (layerSelectionSuccessor plan selected) (.inr f),
      decide (plan.ret = some f)), layerDegreePositiveBit (value.degree f)) = _
    simp [cohort, fresh.2, zero f, layerDegreePositiveBit]

/-- Zero-degree child physical nodes are counted by the ordinary fresh
selection, not by the optional virtual return. -/
theorem layer_plain_zero_degree_previous_population (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (value : LayerTrackedValues F) (zero : ∀ f, value.degree f = 0) :
    (layerPlainProductionCacheData
      (layerPlainCountStateOfPlan frees (layerSelectionSuccessor plan selected) value)).previousPhysical =
        layerFreshSelectedCount frees plan selected.val := by
  change (subtypeListing frees (fun f =>
    layerFreeCohortValueTag (layerSelectionSuccessor plan selected)
      (fun g => layerDegreePositiveBit (value.degree g)) f = ((.previous, false), false))).elements.length = _
  rw [selection_size_listing]
  have predicates : (fun f => layerFreeCohortValueTag (layerSelectionSuccessor plan selected)
      (fun g => layerDegreePositiveBit (value.degree g)) f = ((.previous, false), false)) =
        LayerRegimeFreshAllowed plan selected :=
    funext (fun f => propext (layer_plain_zero_degree_previous_tag plan selected value zero f))
  rw [predicates, layer_plain_selected_ordinary_free_count]

theorem layer_plain_depth_one_older_population_zero (state : LayerPlainCountState C)
    (firstLayer : state.depth = 1) (marked positive : Bool) :
    state.populations ((.older, marked), positive) = 0 := by
  by_cases zero : state.populations ((.older, marked), positive) = 0
  · exact zero
  · have nonzero : 0 < state.populations ((.older, marked), positive) := by omega
    have support := state.cohortSupport ((.older, marked), positive) nonzero
    change 1 < state.depth at support
    omega

end ReducibleFlow.Formal

