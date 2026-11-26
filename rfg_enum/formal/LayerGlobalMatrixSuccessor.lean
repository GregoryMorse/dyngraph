module
public import LayerPopulationMatrixBranches

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

noncomputable def layerPlainRegimeHistogramMatrixStep (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) : Int :=
  if plan.depth ≠ 0 then
    ((layerNonFreshEnabledAssignmentListing cones frees plan selected).elements.map (fun fixed =>
      ((colorPopulationVectorListing (layerRegimeFreshListing frees plan selected)
        (productListing boolListing boolListing)).elements.map (fun counts =>
          (colorPopulationVectorCoefficient (layerRegimeFreshListing frees plan selected)
            (productListing boolListing boolListing) counts : Int) *
          layerFreshPlainPopulationMatrixBranch cones frees layers plan selected
            (layerNonFreshBase plan selected fixed) old key counts)).sum)).sum
  else
    ((layerEnabledRegimeAssignmentListing (layerNextTargetListing cones frees selected.val)
      (LayerNextProfiles plan selected.val)).elements.map (fun regimes =>
        layerPlainRegimeMatrixBranch cones frees layers plan selected regimes.val old key)).sum

noncomputable def layerRefinedRegimeHistogramMatrixStep (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : Int :=
  if plan.depth ≠ 0 then
    ((layerNonFreshEnabledAssignmentListing cones frees plan selected).elements.map (fun fixed =>
      ((colorPopulationVectorListing (layerRegimeFreshListing frees plan selected)
        (productListing boolListing boolListing)).elements.map (fun counts =>
          (colorPopulationVectorCoefficient (layerRegimeFreshListing frees plan selected)
            (productListing boolListing boolListing) counts : Int) *
          layerFreshRefinedPopulationMatrixBranch cones frees layers plan selected
            (layerNonFreshBase plan selected fixed) old key histogram counts)).sum)).sum
  else
    ((layerEnabledRegimeAssignmentListing (layerNextTargetListing cones frees selected.val)
      (LayerNextProfiles plan selected.val)).elements.map (fun regimes =>
        layerRefinedRegimeMatrixBranch cones frees layers plan selected regimes.val old key histogram)).sum

theorem layer_plain_regime_histogram_matrix_exact (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerPlainRegimeHistogramMatrixStep cones frees layers plan selected old key =
      layerPlainRegimeHistogramStep cones frees layers plan selected old key := by
  unfold layerPlainRegimeHistogramMatrixStep layerPlainRegimeHistogramStep
  by_cases later : plan.depth ≠ 0
  · rw [if_pos later, if_pos later]
    apply congrArg List.sum
    apply List.map_congr_left
    intro fixed _
    apply congrArg List.sum
    apply List.map_congr_left
    intro counts _
    rw [← layer_fresh_plain_population_matrix_exact cones frees layers plan selected
      (layerNonFreshBase plan selected fixed) (layer_non_fresh_base_enabled plan selected fixed later)
      later old key counts]
  · rw [if_neg later, if_neg later]
    apply congrArg List.sum
    apply List.map_congr_left
    intro regimes _
    exact (layer_plain_regime_branch_matrix cones frees layers plan selected regimes.val regimes.property old key).symm

theorem layer_future_plain_global_parameter_matrix_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees (layers + 1) plan old key =
      ((layerSelectionParameterListing cones frees plan).elements.map (fun parameter =>
        (Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) parameter.val.snd : Int) *
          layerPlainRegimeHistogramMatrixStep cones frees layers plan
            (layerSelectionParameterSample frees plan parameter) old key)).sum := by
  rw [layer_future_plain_parameter_histogram_successor cones frees layers plan old idle key]
  apply congrArg List.sum
  apply List.map_congr_left
  intro parameter _
  rw [layer_plain_regime_histogram_matrix_exact]

theorem layer_refined_regime_histogram_matrix_exact (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerRefinedRegimeHistogramMatrixStep cones frees layers plan selected old key histogram =
      layerRefinedRegimeHistogramStep cones frees layers plan selected old key histogram := by
  unfold layerRefinedRegimeHistogramMatrixStep layerRefinedRegimeHistogramStep
  by_cases later : plan.depth ≠ 0
  · rw [if_pos later, if_pos later]
    apply congrArg List.sum
    apply List.map_congr_left
    intro fixed _
    apply congrArg List.sum
    apply List.map_congr_left
    intro counts _
    rw [← layer_fresh_refined_population_matrix_exact cones frees layers plan selected
      (layerNonFreshBase plan selected fixed) (layer_non_fresh_base_enabled plan selected fixed later)
      later old key histogram counts]
  · rw [if_neg later, if_neg later]
    apply congrArg List.sum
    apply List.map_congr_left
    intro regimes _
    exact (layer_refined_regime_branch_matrix cones frees layers plan selected regimes.val regimes.property old key histogram).symm

theorem layer_future_refined_global_parameter_matrix_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedTable cones frees (layers + 1) plan old key histogram =
      ((layerSelectionParameterListing cones frees plan).elements.map (fun parameter =>
        (Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) parameter.val.snd : Int) *
          layerRefinedRegimeHistogramMatrixStep cones frees layers plan
            (layerSelectionParameterSample frees plan parameter) old key histogram)).sum := by
  rw [layer_future_refined_parameter_histogram_successor cones frees layers plan old idle key histogram]
  apply congrArg List.sum
  apply List.map_congr_left
  intro parameter _
  rw [layer_refined_regime_histogram_matrix_exact]

theorem layer_future_plain_explicit_global_matrix_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (later : plan.depth ≠ 0) (old : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees (layers + 1) plan old key =
      ((layerSelectionParameterListing cones frees plan).elements.map (fun parameter =>
        (Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) parameter.val.snd : Int) *
        ((layerNonFreshEnabledAssignmentListing cones frees plan
          (layerSelectionParameterSample frees plan parameter)).elements.map (fun fixed =>
            ((colorPopulationVectorListing
              (layerRegimeFreshListing frees plan (layerSelectionParameterSample frees plan parameter))
              (productListing boolListing boolListing)).elements.map (fun counts =>
                (colorPopulationVectorCoefficient
                  (layerRegimeFreshListing frees plan (layerSelectionParameterSample frees plan parameter))
                  (productListing boolListing boolListing) counts : Int) *
                layerFreshPlainPopulationMatrixBranch cones frees layers plan
                  (layerSelectionParameterSample frees plan parameter)
                  (layerNonFreshBase plan (layerSelectionParameterSample frees plan parameter) fixed)
                  old key counts)).sum)).sum)).sum := by
  simpa only [layerPlainRegimeHistogramMatrixStep, if_pos later] using
    layer_future_plain_global_parameter_matrix_successor cones frees layers plan old idle key

theorem layer_future_refined_explicit_global_matrix_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (later : plan.depth ≠ 0) (old : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedTable cones frees (layers + 1) plan old key histogram =
      ((layerSelectionParameterListing cones frees plan).elements.map (fun parameter =>
        (Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) parameter.val.snd : Int) *
        ((layerNonFreshEnabledAssignmentListing cones frees plan
          (layerSelectionParameterSample frees plan parameter)).elements.map (fun fixed =>
            ((colorPopulationVectorListing
              (layerRegimeFreshListing frees plan (layerSelectionParameterSample frees plan parameter))
              (productListing boolListing boolListing)).elements.map (fun counts =>
                (colorPopulationVectorCoefficient
                  (layerRegimeFreshListing frees plan (layerSelectionParameterSample frees plan parameter))
                  (productListing boolListing boolListing) counts : Int) *
                layerFreshRefinedPopulationMatrixBranch cones frees layers plan
                  (layerSelectionParameterSample frees plan parameter)
                  (layerNonFreshBase plan (layerSelectionParameterSample frees plan parameter) fixed)
                  old key histogram counts)).sum)).sum)).sum := by
  simpa only [layerRefinedRegimeHistogramMatrixStep, if_pos later] using
    layer_future_refined_global_parameter_matrix_successor cones frees layers plan old idle key histogram


end ReducibleFlow.Formal

