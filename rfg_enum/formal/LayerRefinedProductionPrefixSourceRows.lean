module
public import LayerRefinedProductionActualBothSourceRows

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z q
variable {C : Type u} {F : Type w} {V : Type z} {W : Type q}

open Classical

theorem layer_refined_production_prefix_source_rows_table (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (previousTargets : FiniteListing V) (olderTargets : FiniteListing W)
    (previousReturn olderReturn : Bool) (observe : LayerRefinedPopulationObservation → Int) :
    ((productListing
      (layerRefinedProductionSourceRowsListing (layerRefinedProductionCohortSourceListing frees plan .previous)
        previousTargets (fun source => layerRefinedProductionTrackedSourceTag value source.val) previousReturn)
      (layerRefinedProductionSourceRowsListing (layerRefinedProductionCohortSourceListing frees plan .older)
        olderTargets (fun source => layerRefinedProductionTrackedSourceTag value source.val) olderReturn)).elements.map
      (fun rows => observe (layerRefinedPopulationObservationAdd
        (layerRefinedProductionSourceRowsObservation (layerRefinedProductionCohortSourceListing frees plan .previous)
          previousTargets (fun source => layerRefinedProductionTrackedSourceTag value source.val) previousReturn rows.fst)
        (layerRefinedProductionSourceRowsObservation (layerRefinedProductionCohortSourceListing frees plan .older)
          olderTargets (fun source => layerRefinedProductionTrackedSourceTag value source.val) olderReturn rows.snd)))).sum =
    weightedTableObservation
      (layerRefinedProductionBothClassesTable (layerRefinedProductionPreviousClasses cache.previousPhysical)
        cache.olderPhysical previousTargets.elements.length olderTargets.elements.length previousReturn olderReturn)
      (fun key => observe (layerRefinedProductionInterpretClassKey key)) :=
  layer_refined_production_actual_both_source_rows_table _ _ previousTargets olderTargets _ _ _ _
    (layer_refined_production_prefix_previous_counts frees plan value cache rep)
    rep.olderPhysical previousReturn olderReturn observe

/-- The actual cohort row sum reaches the exact numerical production
cache table, not merely its literal class-word intermediate. -/
theorem layer_refined_production_prefix_source_rows_cache_table (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (previousTargets : FiniteListing V) (olderTargets : FiniteListing W)
    (previousReturn olderReturn : Bool) (observe : LayerRefinedPopulationObservation → Int) :
    ((productListing
      (layerRefinedProductionSourceRowsListing (layerRefinedProductionCohortSourceListing frees plan .previous)
        previousTargets (fun source => layerRefinedProductionTrackedSourceTag value source.val) previousReturn)
      (layerRefinedProductionSourceRowsListing (layerRefinedProductionCohortSourceListing frees plan .older)
        olderTargets (fun source => layerRefinedProductionTrackedSourceTag value source.val) olderReturn)).elements.map
      (fun rows => observe (layerRefinedPopulationObservationAdd
        (layerRefinedProductionSourceRowsObservation (layerRefinedProductionCohortSourceListing frees plan .previous)
          previousTargets (fun source => layerRefinedProductionTrackedSourceTag value source.val) previousReturn rows.fst)
        (layerRefinedProductionSourceRowsObservation (layerRefinedProductionCohortSourceListing frees plan .older)
          olderTargets (fun source => layerRefinedProductionTrackedSourceTag value source.val) olderReturn rows.snd)))).sum =
    weightedTableObservation
      (layerRefinedProductionCacheClassTable cones ownerWidth cache
        previousTargets.elements.length olderTargets.elements.length previousReturn olderReturn)
      (fun key => observe (layerRefinedProductionInterpretClassKey key)) := by
  have actual := layer_refined_production_prefix_source_rows_table frees plan value cache rep
    previousTargets olderTargets previousReturn olderReturn observe
  have previousBound := layer_refined_production_classes_bound_mono _ 0
    (ownerWidth - layerRefinedProductionCacheRemaining cones cache)
    (layer_refined_production_previous_bound cache.previousPhysical) (Nat.zero_le _)
  have canonical := layer_refined_production_canonical_both_classes_observation _
    (layerRefinedProductionPreviousClasses cache.previousPhysical) cache.olderPhysical
    previousBound valid.degreeBound previousTargets.elements.length olderTargets.elements.length
    previousReturn olderReturn observe
  exact actual.trans canonical.symm

end ReducibleFlow.Formal


