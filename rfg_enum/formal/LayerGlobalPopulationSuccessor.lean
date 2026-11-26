module
public import LayerGlobalRegimeHistogram
public import LayerFreshSelectionRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem layer_fresh_selection_sample_tag (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (classIndex : LayerFreshSelectionClass frees plan) :
    layerFreshSelectionClassTag frees plan (layerFreshSelectionClassSample frees plan classIndex) = classIndex :=
  Subtype.ext (layer_fresh_selection_class_sample frees plan classIndex)

theorem layer_plain_selection_class_histogram_value (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool)
    (classIndex : LayerFreshSelectionClass frees plan) :
    layerFreshSelectionPlainFuture cones frees layers plan old key classIndex =
      layerPlainRegimeHistogramStep cones frees layers plan
        (layerFreshSelectionClassSample frees plan classIndex) old key := by
  have realized := layer_fresh_selection_plain_realization cones frees layers plan old idle key
    (layerFreshSelectionClassSample frees plan classIndex)
  rw [layer_fresh_selection_sample_tag] at realized
  exact realized.trans (layer_plain_regime_histogram_step_exact cones frees layers plan
    (layerFreshSelectionClassSample frees plan classIndex) old idle key).symm

theorem layer_refined_selection_class_histogram_value (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat)
    (classIndex : LayerFreshSelectionClass frees plan) :
    layerFreshSelectionRefinedFuture cones frees layers plan old key histogram classIndex =
      layerRefinedRegimeHistogramStep cones frees layers plan
        (layerFreshSelectionClassSample frees plan classIndex) old key histogram := by
  have realized := layer_fresh_selection_refined_realization cones frees layers plan old idle key histogram
    (layerFreshSelectionClassSample frees plan classIndex)
  rw [layer_fresh_selection_sample_tag] at realized
  exact realized.trans (layer_refined_regime_histogram_step_exact cones frees layers plan
    (layerFreshSelectionClassSample frees plan classIndex) old idle key histogram).symm

/-- The complete successor combines exact fresh-label binomial factors
with the complete enabled-regime histogram formula. The legal selection
image excludes empty layers, including the k_f=0 boundary. -/
theorem layer_future_plain_selection_histogram_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees (layers + 1) plan old key =
      ((layerFreshSelectionClassListing cones frees plan).elements.map (fun classIndex =>
        (Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) classIndex.val.snd : Int) *
        layerPlainRegimeHistogramStep cones frees layers plan
          (layerFreshSelectionClassSample frees plan classIndex) old key)).sum := by
  rw [layer_future_plain_fresh_selection_successor cones frees layers plan old idle key]
  apply congrArg List.sum
  apply List.map_congr_left
  intro classIndex _
  rw [layer_plain_selection_class_histogram_value cones frees layers plan old idle key classIndex]

theorem layer_future_refined_selection_histogram_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedTable cones frees (layers + 1) plan old key histogram =
      ((layerFreshSelectionClassListing cones frees plan).elements.map (fun classIndex =>
        (Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) classIndex.val.snd : Int) *
        layerRefinedRegimeHistogramStep cones frees layers plan
          (layerFreshSelectionClassSample frees plan classIndex) old key histogram)).sum := by
  rw [layer_future_refined_fresh_selection_successor cones frees layers plan old idle key histogram]
  apply congrArg List.sum
  apply List.map_congr_left
  intro classIndex _
  rw [layer_refined_selection_class_histogram_value cones frees layers plan old idle key histogram classIndex]

/-- Expanded noninitial formula with both global population factors.
Every remaining boundary cell is individually enabled, and each inner
population branch carries the complete actual continuation. -/
theorem layer_future_plain_global_population_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (later : plan.depth ≠ 0) (old : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees (layers + 1) plan old key =
      ((layerFreshSelectionClassListing cones frees plan).elements.map (fun classIndex =>
        (Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) classIndex.val.snd : Int) *
        ((layerNonFreshEnabledAssignmentListing cones frees plan
          (layerFreshSelectionClassSample frees plan classIndex)).elements.map (fun fixed =>
            ((colorPopulationVectorListing
              (layerRegimeFreshListing frees plan (layerFreshSelectionClassSample frees plan classIndex))
              (productListing boolListing boolListing)).elements.map (fun counts =>
                (colorPopulationVectorCoefficient
                  (layerRegimeFreshListing frees plan (layerFreshSelectionClassSample frees plan classIndex))
                  (productListing boolListing boolListing) counts : Int) *
                layerFreshPlainPopulationBranch cones frees layers plan
                  (layerFreshSelectionClassSample frees plan classIndex)
                  (layerNonFreshBase plan (layerFreshSelectionClassSample frees plan classIndex) fixed)
                  old key counts)).sum)).sum)).sum := by
  simpa only [layerPlainRegimeHistogramStep, if_pos later] using
    layer_future_plain_selection_histogram_successor cones frees layers plan old idle key

theorem layer_future_refined_global_population_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (later : plan.depth ≠ 0) (old : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedTable cones frees (layers + 1) plan old key histogram =
      ((layerFreshSelectionClassListing cones frees plan).elements.map (fun classIndex =>
        (Binomial (selectionSize frees.elements (LayerFreshAllowed plan)) classIndex.val.snd : Int) *
        ((layerNonFreshEnabledAssignmentListing cones frees plan
          (layerFreshSelectionClassSample frees plan classIndex)).elements.map (fun fixed =>
            ((colorPopulationVectorListing
              (layerRegimeFreshListing frees plan (layerFreshSelectionClassSample frees plan classIndex))
              (productListing boolListing boolListing)).elements.map (fun counts =>
                (colorPopulationVectorCoefficient
                  (layerRegimeFreshListing frees plan (layerFreshSelectionClassSample frees plan classIndex))
                  (productListing boolListing boolListing) counts : Int) *
                layerFreshRefinedPopulationBranch cones frees layers plan
                  (layerFreshSelectionClassSample frees plan classIndex)
                  (layerNonFreshBase plan (layerFreshSelectionClassSample frees plan classIndex) fixed)
                  old key histogram counts)).sum)).sum)).sum := by
  simpa only [layerRefinedRegimeHistogramStep, if_pos later] using
    layer_future_refined_selection_histogram_successor cones frees layers plan old idle key histogram

end ReducibleFlow.Formal


