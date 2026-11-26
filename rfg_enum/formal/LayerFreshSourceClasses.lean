module
public import LayerPrefixClassUpdate
public import LayerCohortState

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem layer_prefix_newest_free_no_edge (plan : LayerPrefixPlan C F)
    (config : LayerGoodPrefixConfiguration plan) (f : F)
    (newest : plan.position (.inr f) = plan.depth) (target : LayerPlacedNode plan) :
    ¬ (config.val target).val.freeSources f := by
  intro edge
  have eligible := (config.val target).property f edge
  have bound := plan.bounded target.val
  change 0 < plan.position (.inr f) ∧ plan.position (.inr f) < plan.position target.val ∧
    plan.ret ≠ some f at eligible
  omega

theorem layer_prefix_unplaced_free_no_edge (plan : LayerPrefixPlan C F)
    (config : LayerGoodPrefixConfiguration plan) (f : F)
    (unplaced : plan.position (.inr f) = 0) (target : LayerPlacedNode plan) :
    ¬ (config.val target).val.freeSources f := by
  intro edge
  have eligible := (config.val target).property f edge
  change 0 < plan.position (.inr f) ∧ plan.position (.inr f) < plan.position target.val ∧
    plan.ret ≠ some f at eligible
  omega

theorem layer_prefix_return_free_no_edge (plan : LayerPrefixPlan C F)
    (config : LayerGoodPrefixConfiguration plan) (f : F)
    (returnNode : plan.ret = some f) (target : LayerPlacedNode plan) :
    ¬ (config.val target).val.freeSources f := by
  intro edge
  have eligible := (config.val target).property f edge
  exact eligible.2.2 returnNode

theorem layer_prefix_newest_free_degree_zero (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (config : LayerGoodPrefixConfiguration plan) (f : F)
    (newest : plan.position (.inr f) = plan.depth) :
    layerPrefixFreeDegree cones frees plan config f = 0 := by
  apply (selection_size_zero_iff_absent _ _).mpr
  intro target hit
  exact layer_prefix_newest_free_no_edge plan config f newest target hit.2

theorem layer_prefix_newest_return_shot_zero (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (config : LayerGoodPrefixConfiguration plan) (f r : F)
    (newest : plan.position (.inr f) = plan.depth) :
    layerPrefixReturnShotCount cones frees plan config f r = 0 := by
  apply (selection_size_zero_iff_absent _ _).mpr
  intro target hit
  exact layer_prefix_newest_free_no_edge plan config f newest target hit.2

/-- The concrete new previous cohort starts with zero physical degree
and no return shot. This is derived from strict edge ranks. -/
theorem layer_selected_fresh_refined_class_zero (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (config : LayerGoodPrefixConfiguration (layerPrefixNextPlan plan selected unplaced ready))
    (f r : F) (chosen : selected (.inr f)) :
    (layerPlacementCohort (layerPrefixNextPlan plan selected unplaced ready) (.inr f),
      layerPrefixFreeDegree cones frees (layerPrefixNextPlan plan selected unplaced ready) config f,
      layerDegreePositiveBit (layerPrefixReturnShotCount cones frees
        (layerPrefixNextPlan plan selected unplaced ready) config f r)) =
      (.previous, 0, false) := by
  have newest : (layerPrefixNextPlan plan selected unplaced ready).position (.inr f) =
      (layerPrefixNextPlan plan selected unplaced ready).depth :=
    layer_prefix_next_selected_position plan selected unplaced ready (.inr f) chosen
  rw [layer_prefix_newest_free_degree_zero cones frees _ config f newest,
    layer_prefix_newest_return_shot_zero cones frees _ config f r newest]
  rw [layer_placement_cohort_next, if_pos chosen]
  simp [layerDegreePositiveBit]

theorem layer_selected_fresh_plain_class_zero (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (config : LayerGoodPrefixConfiguration (layerPrefixNextPlan plan selected unplaced ready))
    (f : F) (chosen : selected (.inr f)) :
    layerDegreePositiveBit
      (layerPrefixFreeDegree cones frees (layerPrefixNextPlan plan selected unplaced ready) config f) = false := by
  have newest : (layerPrefixNextPlan plan selected unplaced ready).position (.inr f) =
      (layerPrefixNextPlan plan selected unplaced ready).depth :=
    layer_prefix_next_selected_position plan selected unplaced ready (.inr f) chosen
  rw [layer_prefix_newest_free_degree_zero cones frees _ config f newest]
  simp [layerDegreePositiveBit]

end ReducibleFlow.Formal


