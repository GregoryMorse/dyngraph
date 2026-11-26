module
public import LayerRefinedProductionRawSourceEmission
public import LayerPlainRegimeSummary

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem layer_refined_production_cohort_summary_targets (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime) :
    (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .previous).elements.length =
        (layerPlainRegimeSummary cones frees plan selected regimes).previousTargets ∧
      (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .older).elements.length =
        (layerPlainRegimeSummary cones frees plan selected regimes).olderTargets := by
  constructor
  · exact (selection_size_listing (layerNextTargetListing cones frees selected.val)
      (fun target => LevelPhysicalNode plan.ret target.val ∧ layerRegimePreviousOpen (regimes target)))
  · exact (selection_size_listing (layerNextTargetListing cones frees selected.val)
      (fun target => LevelPhysicalNode plan.ret target.val ∧ layerRegimeOlderOpen (regimes target)))

theorem layer_refined_production_cohort_summary_return (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime) :
    layerRefinedProductionCohortReturnEligible plan selected.val regimes .previous =
        (layerPlainRegimeSummary cones frees plan selected regimes).previousReturn ∧
      layerRefinedProductionCohortReturnEligible plan selected.val regimes .older =
        (layerPlainRegimeSummary cones frees plan selected regimes).olderReturn := ⟨rfl, rfl⟩

/-- Both root counters in every literal raw signed branch increment by
the same production summary. Acceptance and sieve cancellation are not
premises of this local counter identity. -/
theorem layer_refined_production_raw_summary_counters (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    (layerRawTrackedNext cones frees plan selected
      (layerCurrentRowsConfiguration plan selected regimes enabled rows) value).direct =
        value.direct + (layerPlainRegimeSummary cones frees plan selected regimes).direct ∧
      (layerRawTrackedNext cones frees plan selected
        (layerCurrentRowsConfiguration plan selected regimes enabled rows) value).returnDirect =
        value.returnDirect + (layerPlainRegimeSummary cones frees plan selected regimes).returnDirect := by
  rw [layer_current_degree_values_raw]
  exact ⟨rfl, rfl⟩

/-- The complete literal child histogram/indegree emission uses exactly
the incoming summary consumed by the production packets. -/
theorem layer_refined_production_raw_source_summary_emission (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (observe : LayerRefinedPopulationObservation → Int) :
    ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
      (LayerNextProfiles plan selected.val) regimes).elements.map (fun rows => observe
        (layerRefinedProductionRawSourceEmissionObservation cones frees plan selected regimes enabled value rows))).sum =
      weightedTableObservation
        (layerRefinedProductionCacheClassTable cones ownerWidth cache
          (layerPlainRegimeSummary cones frees plan selected regimes).previousTargets
          (layerPlainRegimeSummary cones frees plan selected regimes).olderTargets
          (layerPlainRegimeSummary cones frees plan selected regimes).previousReturn
          (layerPlainRegimeSummary cones frees plan selected regimes).olderReturn)
        (fun key => observe (layerRefinedProductionInterpretClassKey key)) := by
  have targets := layer_refined_production_cohort_summary_targets cones frees plan selected regimes
  have returnsMatch := layer_refined_production_cohort_summary_return cones frees plan selected regimes
  have emission := layer_refined_production_raw_source_cache_emission cones frees plan selected regimes enabled value returns
    ownerWidth cache valid rep observe
  rw [targets.1, targets.2, returnsMatch.1, returnsMatch.2] at emission
  exact emission

end ReducibleFlow.Formal

