module
public import LayerRefinedProductionRawChildHistogram

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- Independent literal observation of the raw next configuration:
its actual child older histogram and exact added return indegree. -/
noncomputable def layerRefinedProductionRawSourceEmissionObservation (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    LayerRefinedPopulationObservation :=
  let next := layerRawTrackedNext cones frees plan selected
    (layerCurrentRowsConfiguration plan selected regimes enabled rows) value
  ((fun output => selectionSize
    (layerRefinedProductionCohortSourceListing frees (layerSelectionSuccessor plan selected) .older).elements
    (fun source => layerRefinedProductionTrackedSourceTag next source.val = output)),
    layerTrackedReturnIndegree frees next - layerTrackedReturnIndegree frees value)

theorem layer_refined_production_raw_source_emission_observation (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    layerRefinedProductionRawSourceEmissionObservation cones frees plan selected regimes enabled value rows =
      layerRefinedPopulationObservationAdd
        (layerRefinedProductionActualCohortRowsObservation cones frees plan selected.val regimes .previous value
          (layerRefinedProductionFullRowsToCohorts plan selected.val regimes rows).fst)
        (layerRefinedProductionActualCohortRowsObservation cones frees plan selected.val regimes .older value
          (layerRefinedProductionFullRowsToCohorts plan selected.val regimes rows).snd) := by
  apply Prod.ext
  · exact (layer_refined_production_raw_next_older_histogram cones frees plan selected regimes enabled value rows).trans
      (layer_refined_production_source_rows_next_older_histogram cones frees plan selected regimes value rows)
  · change layerTrackedReturnIndegree frees
      (layerRawTrackedNext cones frees plan selected
        (layerCurrentRowsConfiguration plan selected regimes enabled rows) value) -
        layerTrackedReturnIndegree frees value = _
    rw [layer_current_degree_values_raw]
    change layerTrackedReturnIndegree frees
      (layerRefinedProductionSourceRowsValues cones frees plan selected regimes value rows) -
        layerTrackedReturnIndegree frees value = _
    rw [layer_refined_production_source_rows_return_indegree]
    omega

/-- Exact source-emission bridge from the independent raw transition
to the numerical production cache table. It covers the entire joint
child histogram/indegree observation, not just totals or trace cases. -/
theorem layer_refined_production_raw_source_cache_emission (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (observe : LayerRefinedPopulationObservation → Int) :
    ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
      (LayerNextProfiles plan selected.val) regimes).elements.map
      (fun rows => observe
        (layerRefinedProductionRawSourceEmissionObservation cones frees plan selected regimes enabled value rows))).sum =
    weightedTableObservation
      (layerRefinedProductionCacheClassTable cones ownerWidth cache
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .previous).elements.length
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .older).elements.length
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes .previous)
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes .older))
      (fun key => observe (layerRefinedProductionInterpretClassKey key)) := by
  have observed := congrArg List.sum (List.map_congr_left
    (l := (layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
      (LayerNextProfiles plan selected.val) regimes).elements) (fun rows _ => congrArg observe
        (layer_refined_production_raw_source_emission_observation cones frees plan selected regimes enabled value rows)))
  exact observed.trans (layer_refined_production_full_source_cache_emission cones frees plan selected regimes
    value returns ownerWidth cache valid rep observe)

end ReducibleFlow.Formal


