module
public import LayerPlainProductionInitialPopulations

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

theorem layer_plain_zero_degree_unplaced_tag (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (zero : ∀ f, value.degree f = 0) (f : F) :
    layerFreeCohortValueTag plan (fun g => layerDegreePositiveBit (value.degree g)) f =
      ((.unplaced, false), false) ↔ plan.position (.inr f) = 0 ∧ plan.ret ≠ some f := by
  constructor
  · intro same
    have cohort := congrArg (fun tag : LayerPlainMergedSourceTag => tag.fst.fst) same
    have marked := congrArg (fun tag : LayerPlainMergedSourceTag => tag.fst.snd) same
    change layerPlacementCohort plan (.inr f) = .unplaced at cohort
    change decide (plan.ret = some f) = false at marked
    exact ⟨(layer_placement_cohort_unplaced plan (.inr f)).mp cohort, of_decide_eq_false marked⟩
  · intro idle
    have cohort := (layer_placement_cohort_unplaced plan (.inr f)).mpr idle.1
    simp [layerFreeCohortValueTag, layerFreeCohortTag, cohort, idle.2, zero f, layerDegreePositiveBit]

theorem layer_plain_zero_degree_unplaced_population (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (zero : ∀ f, value.degree f = 0) :
    (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan value)).unplacedPhysical =
      selectionSize frees.elements (fun f => plan.position (.inr f) = 0 ∧ plan.ret ≠ some f) := by
  change (subtypeListing frees (fun f => layerFreeCohortValueTag plan
    (fun g => layerDegreePositiveBit (value.degree g)) f = ((.unplaced, false), false))).elements.length = _
  rw [selection_size_listing]
  have predicates : (fun f => layerFreeCohortValueTag plan
      (fun g => layerDegreePositiveBit (value.degree g)) f = ((.unplaced, false), false)) =
        (fun f => plan.position (.inr f) = 0 ∧ plan.ret ≠ some f) :=
    funext (fun f => propext (layer_plain_zero_degree_unplaced_tag plan value zero f))
  rw [predicates]

/-- The first layer's remaining physical budget is literal subtraction
of the ordinary fresh count; its return does not consume that budget. -/
theorem layer_plain_initial_unplaced_subtraction (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (first : plan.depth = 0) (selected : LayerNextSelection plan)
    (before after : LayerTrackedValues F) (beforeZero : ∀ f, before.degree f = 0)
    (afterZero : ∀ f, after.degree f = 0) :
    (layerPlainProductionCacheData
      (layerPlainCountStateOfPlan frees (layerSelectionSuccessor plan selected) after)).unplacedPhysical =
      (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan before)).unplacedPhysical -
        layerFreshSelectedCount frees plan selected.val := by
  have allZero : ∀ f, plan.position (.inr f) = 0 := by
    intro f
    have bounded := plan.bounded (.inr f)
    omega
  have beforeMask : (fun f => plan.position (.inr f) = 0 ∧ plan.ret ≠ some f) =
      (fun f => plan.ret ≠ some f) := by
    funext f
    apply propext
    simp [allZero f]
  have afterMask :
      (fun f => (layerSelectionSuccessor plan selected).position (.inr f) = 0 ∧
        (layerSelectionSuccessor plan selected).ret ≠ some f) =
      (fun f => ¬ selected.val (.inr f) ∧ plan.ret ≠ some f) := by
    funext f
    apply propext
    change (layerPlacementNextPosition plan.position plan.depth selected.val (.inr f) = 0 ∧
      plan.ret ≠ some f) ↔ _
    rw [layer_placement_next_unplaced]
    simp [allZero f]
  have partition := selection_size_test_partition frees.elements
    (fun f => plan.ret ≠ some f) (fun f => selected.val (.inr f))
  have fresh := layer_plain_selected_ordinary_free_count frees plan selected
  change selectionSize frees.elements (fun f => selected.val (.inr f) ∧ plan.ret ≠ some f) =
    layerFreshSelectedCount frees plan selected.val at fresh
  rw [fresh] at partition
  rw [layer_plain_zero_degree_unplaced_population frees _ after afterZero, afterMask,
    layer_plain_zero_degree_unplaced_population frees _ before beforeZero, beforeMask]
  omega

end ReducibleFlow.Formal


