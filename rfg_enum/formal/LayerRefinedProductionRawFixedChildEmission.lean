module
public import LayerRefinedProductionCohortSelectionGuards

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

/-- The complete raw source-emission bridge now uses the uniform child
owner domain. Selection, target and return guards are derived from the
literal prefix and checked selection key, not assumed independently. -/
theorem layer_refined_production_raw_fixed_child_emission (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn)
    (observe : LayerRefinedPopulationObservation → Int) :
    ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
      (LayerNextProfiles plan selected.val) regimes).elements.map
      (fun rows => observe
        (layerRefinedProductionRawSourceEmissionObservation cones frees plan selected regimes enabled value rows))).sum =
    weightedTableObservation
      (layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .previous).elements.length
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .older).elements.length
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes .previous)
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes .older))
      (fun key => observe (layerRefinedProductionInterpretClassKey key)) := by
  have actual := layer_refined_production_raw_source_cache_emission cones frees plan selected regimes enabled
    value returns ownerWidth cache valid rep observe
  have legal := layer_refined_production_prefix_actual_selection_legal frees plan value idle cache rep
    selected chosen fresh pickedReturn keyMatch
  have previousBound := layer_refined_production_cohort_previous_numeric_bound cones frees plan selected regimes
    chosen fresh pickedReturn keyMatch
  have olderBound := layer_refined_production_cohort_older_numeric_bound cones frees plan selected regimes
    chosen fresh pickedReturn keyMatch
  have previousEligible := layer_refined_production_cohort_numeric_return_guard frees plan selected regimes .previous
    chosen fresh pickedReturn keyMatch
  have olderEligible := layer_refined_production_cohort_numeric_return_guard frees plan selected regimes .older
    chosen fresh pickedReturn keyMatch
  have normalized := layer_refined_production_fixed_child_class_observation cones plan.focus ownerWidth
    cache valid chosen fresh pickedReturn legal _ _ _ _ previousBound olderBound
    previousEligible olderEligible observe
  exact actual.trans normalized.symm

end ReducibleFlow.Formal


