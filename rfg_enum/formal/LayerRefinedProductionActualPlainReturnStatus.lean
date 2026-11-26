module
public import LayerRefinedProductionActualPlainPopulations
public import LayerPlainProductionZeroDegreeReturn

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

/-- Only the virtual-return degree needs to vanish. Older physical
degrees are unrestricted, unlike the initial zero-degree helper. -/
theorem layer_refined_production_plain_pending_tag (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value) (source : F) :
    layerFreeCohortValueTag plan (fun item => layerDegreePositiveBit (value.degree item)) source =
      ((.unplaced, true), false) ↔ plan.ret = some source ∧ plan.position (.inr source) = 0 := by
  constructor
  · intro same
    have cohort := congrArg (fun tag : LayerPlainMergedSourceTag => tag.fst.fst) same
    have marked := congrArg (fun tag : LayerPlainMergedSourceTag => tag.fst.snd) same
    exact ⟨of_decide_eq_true marked, (layer_placement_cohort_unplaced plan (.inr source)).mp cohort⟩
  · intro pending
    have zero := (idle source (Or.inr pending.1)).1
    have cohort := (layer_placement_cohort_unplaced plan (.inr source)).mpr pending.2
    simp [layerFreeCohortValueTag, layerFreeCohortTag, cohort, pending.1, zero, layerDegreePositiveBit]

theorem layer_refined_production_plain_pending_population (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) :
    layerPlainVirtualCohortCount (layerPlainCountStateOfPlan frees plan value) .unplaced =
      selectionSize frees.elements (fun source => plan.ret = some source ∧ plan.position (.inr source) = 0) := by
  change (subtypeListing frees (fun source => layerFreeCohortValueTag plan
    (fun item => layerDegreePositiveBit (value.degree item)) source = ((.unplaced, true), false))).elements.length = _
  rw [selection_size_listing]
  apply congrArg (selectionSize frees.elements)
  funext source
  exact propext (layer_refined_production_plain_pending_tag plan value idle source)

theorem layer_refined_production_plain_literal_return_status (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) :
    layerPlainReturnStatus (layerPlainCountStateOfPlan frees plan value) =
      layerRefinedProductionLiteralReturnStatus plan := by
  unfold layerPlainReturnStatus
  rw [layer_plain_actual_virtual_marker_count,
    layer_refined_production_plain_pending_population frees plan value idle]
  cases named : plan.ret with
  | none => simp [selectionSize, layerRefinedProductionLiteralReturnStatus, named]
  | some ret =>
    have total := selection_size_unique_bit_indicator frees (fun source => plan.ret = some source)
      (fun first second a b => Option.some.inj (a.symm.trans b))
    have pending := selection_size_unique_bit_indicator frees
      (fun source => plan.ret = some source ∧ plan.position (.inr source) = 0)
      (fun first second a b => Option.some.inj (a.1.symm.trans b.1))
    rw [named] at total pending
    rw [total, pending]
    by_cases unplaced : plan.position (.inr ret) = 0 <;>
      simp [unplaced, bitValue, layerRefinedProductionLiteralReturnStatus, named]

end ReducibleFlow.Formal


