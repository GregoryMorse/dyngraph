module
public import LayerSelectionParameterListing

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem layer_plain_parameter_class_histogram_value (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool)
    (parameter : LayerSelectionParameter frees plan) :
    layerFreshSelectionPlainFuture cones frees layers plan old key
      ((layerSelectionParameterClassLabels frees plan).forward parameter) =
      layerPlainRegimeHistogramStep cones frees layers plan (layerSelectionParameterSample frees plan parameter) old key := by
  have realized := layer_fresh_selection_plain_realization cones frees layers plan old idle key
    (layerSelectionParameterSample frees plan parameter)
  rw [layer_selection_parameter_sample_tag] at realized
  exact realized.trans (layer_plain_regime_histogram_step_exact cones frees layers plan
    (layerSelectionParameterSample frees plan parameter) old idle key).symm

theorem layer_refined_parameter_class_histogram_value (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat)
    (parameter : LayerSelectionParameter frees plan) :
    layerFreshSelectionRefinedFuture cones frees layers plan old key histogram
      ((layerSelectionParameterClassLabels frees plan).forward parameter) =
      layerRefinedRegimeHistogramStep cones frees layers plan (layerSelectionParameterSample frees plan parameter) old key histogram := by
  have realized := layer_fresh_selection_refined_realization cones frees layers plan old idle key histogram
    (layerSelectionParameterSample frees plan parameter)
  rw [layer_selection_parameter_sample_tag] at realized
  exact realized.trans (layer_refined_regime_histogram_step_exact cones frees layers plan
    (layerSelectionParameterSample frees plan parameter) old idle key histogram).symm

/-- The full successor is now over the independently enumerated feasible
cone/return/k_f parameters, with both proved population factors. -/
theorem layer_future_plain_parameter_histogram_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees (layers + 1) plan old key =
      ((layerSelectionParameterListing cones frees plan).elements.map (fun parameter =>
        (Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) parameter.val.snd : Int) *
          layerPlainRegimeHistogramStep cones frees layers plan
            (layerSelectionParameterSample frees plan parameter) old key)).sum := by
  rw [layer_future_plain_fresh_selection_successor cones frees layers plan old idle key]
  have relabeled := weighted_sum_relabel_integer
    (layerSelectionParameterListing cones frees plan) (layerFreshSelectionClassListing cones frees plan)
    (layerSelectionParameterClassLabels frees plan)
    (fun parameter => (Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) parameter.val.snd : Int) *
      layerPlainRegimeHistogramStep cones frees layers plan (layerSelectionParameterSample frees plan parameter) old key)
    (fun classIndex => (Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) classIndex.val.snd : Int) *
      layerFreshSelectionPlainFuture cones frees layers plan old key classIndex) (fun parameter => by
        change (Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) parameter.val.snd : Int) * _ =
          (Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) parameter.val.snd : Int) * _
        rw [layer_plain_parameter_class_histogram_value cones frees layers plan old idle key parameter])
  exact relabeled.symm

theorem layer_future_refined_parameter_histogram_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedTable cones frees (layers + 1) plan old key histogram =
      ((layerSelectionParameterListing cones frees plan).elements.map (fun parameter =>
        (Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) parameter.val.snd : Int) *
          layerRefinedRegimeHistogramStep cones frees layers plan
            (layerSelectionParameterSample frees plan parameter) old key histogram)).sum := by
  rw [layer_future_refined_fresh_selection_successor cones frees layers plan old idle key histogram]
  have relabeled := weighted_sum_relabel_integer
    (layerSelectionParameterListing cones frees plan) (layerFreshSelectionClassListing cones frees plan)
    (layerSelectionParameterClassLabels frees plan)
    (fun parameter => (Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) parameter.val.snd : Int) *
      layerRefinedRegimeHistogramStep cones frees layers plan (layerSelectionParameterSample frees plan parameter) old key histogram)
    (fun classIndex => (Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) classIndex.val.snd : Int) *
      layerFreshSelectionRefinedFuture cones frees layers plan old key histogram classIndex) (fun parameter => by
        change (Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) parameter.val.snd : Int) * _ =
          (Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) parameter.val.snd : Int) * _
        rw [layer_refined_parameter_class_histogram_value cones frees layers plan old idle key histogram parameter])
  exact relabeled.symm

theorem layer_future_plain_explicit_global_population_successor (cones : FiniteListing C) (frees : FiniteListing F)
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
                layerFreshPlainPopulationBranch cones frees layers plan
                  (layerSelectionParameterSample frees plan parameter)
                  (layerNonFreshBase plan (layerSelectionParameterSample frees plan parameter) fixed)
                  old key counts)).sum)).sum)).sum := by
  simpa only [layerPlainRegimeHistogramStep, if_pos later] using
    layer_future_plain_parameter_histogram_successor cones frees layers plan old idle key

theorem layer_future_refined_explicit_global_population_successor (cones : FiniteListing C) (frees : FiniteListing F)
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
                layerFreshRefinedPopulationBranch cones frees layers plan
                  (layerSelectionParameterSample frees plan parameter)
                  (layerNonFreshBase plan (layerSelectionParameterSample frees plan parameter) fixed)
                  old key histogram counts)).sum)).sum)).sum := by
  simpa only [layerRefinedRegimeHistogramStep, if_pos later] using
    layer_future_refined_parameter_histogram_successor cones frees layers plan old idle key histogram

end ReducibleFlow.Formal


