module
public import LayerRefinedProductionPrefixRepresentation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- The previous-zero condition is established on every nonzero
signed branch, before any cancellation or accepted-history premise. -/
theorem layer_refined_production_supported_previous_zero (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old)
    (cells : ∀ source, LayerCurrentDegreeCell cones frees plan selected.val regimes source)
    (supported : (frees.elements.map (fun source =>
      layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes source (cells source))).prod ≠ 0) :
    LayerRefinedProductionPreviousZero (layerSelectionSuccessor plan selected)
      (layerCurrentDegreeValues cones frees plan selected regimes old cells) :=
  layer_supported_previous_cohort_zero cones frees plan selected regimes old idle cells supported

theorem layer_refined_production_supported_prefix_rep (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old)
    (cells : ∀ source, LayerCurrentDegreeCell cones frees plan selected.val regimes source)
    (supported : (frees.elements.map (fun source =>
      layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes source (cells source))).prod ≠ 0) :
    LayerRefinedProductionPrefixRep frees (layerSelectionSuccessor plan selected)
      (layerCurrentDegreeValues cones frees plan selected regimes old cells)
      (layerRefinedProductionCacheOfPrefix frees (layerSelectionSuccessor plan selected)
        (layerCurrentDegreeValues cones frees plan selected regimes old cells)
        (layerTrackedDegreeCap frees (layerCurrentDegreeValues cones frees plan selected regimes old cells))) :=
  layer_refined_production_prefix_rep_construct frees _ _ _
    (layer_refined_production_supported_previous_zero cones frees plan selected regimes old idle cells supported)
    (fun source _ => layer_tracked_degree_cap_bound frees _ source)

theorem layer_refined_production_supported_prefix_idle (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old)
    (cells : ∀ source, LayerCurrentDegreeCell cones frees plan selected.val regimes source)
    (supported : (frees.elements.map (fun source =>
      layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes source (cells source))).prod ≠ 0) :
    LayerIdleSourceCounterInvariant (layerSelectionSuccessor plan selected)
      (layerCurrentDegreeValues cones frees plan selected regimes old cells) :=
  layer_supported_degree_values_idle_invariant cones frees plan selected regimes old idle cells supported

theorem layer_refined_production_supported_previous_count (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old)
    (cells : ∀ source, LayerCurrentDegreeCell cones frees plan selected.val regimes source)
    (supported : (frees.elements.map (fun source =>
      layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes source (cells source))).prod ≠ 0) :
    LayerRefinedProductionSourceCounts
      (layerRefinedProductionCohortSourceListing frees (layerSelectionSuccessor plan selected) .previous)
      (fun source => layerRefinedProductionTrackedSourceTag
        (layerCurrentDegreeValues cones frees plan selected regimes old cells) source.val)
      (layerRefinedProductionPreviousClasses
        (layerRefinedProductionCohortSourceListing frees (layerSelectionSuccessor plan selected) .previous).elements.length) :=
  layer_refined_production_constant_source_counts _ _
    (fun source => layer_refined_production_previous_tag_zero _ _
      (layer_refined_production_supported_previous_zero cones frees plan selected regimes old idle cells supported)
      source.val source.property.2)

end ReducibleFlow.Formal


