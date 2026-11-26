module
public import LayerRefinedProductionRawChildKeys

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

/-- Every literal eligible row produces a valid numerical child.
This conclusion uses its exact positive lookup, not an assumed
numerical-table membership or accepted-history premise. -/
theorem layer_refined_production_raw_child_cache_valid (cones : FiniteListing C)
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
    (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    LayerRefinedProductionCacheValid cones plan.focus ownerWidth
      (layerRefinedProductionCacheNext cache chosen fresh (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled value ownerWidth cache
        chosen fresh pickedReturn rows).fst pickedReturn) := by
  have legal := layer_refined_production_prefix_actual_selection_legal frees plan value idle cache rep selected
    chosen fresh pickedReturn keyMatch
  have previousBound := layer_refined_production_cohort_previous_numeric_bound cones frees plan selected regimes
    chosen fresh pickedReturn keyMatch
  have olderBound := layer_refined_production_cohort_older_numeric_bound cones frees plan selected regimes
    chosen fresh pickedReturn keyMatch
  have previousEligible := layer_refined_production_cohort_numeric_return_guard frees plan selected regimes .previous
    chosen fresh pickedReturn keyMatch
  have olderEligible := layer_refined_production_cohort_numeric_return_guard frees plan selected regimes .older
    chosen fresh pickedReturn keyMatch
  have property := layer_refined_production_fixed_child_table_valid cones plan.focus ownerWidth cache valid
    chosen fresh pickedReturn legal _ _ _ _ previousBound olderBound previousEligible olderEligible
  have positive := layer_refined_production_raw_child_key_lookup_positive cones frees plan selected regimes enabled value idle returns ownerWidth cache valid rep
    chosen fresh pickedReturn keyMatch rows
  exact weighted_table_nonzero_lookup_key_property _ _ property _ (by omega)

/-- Complete recursive successor data for every literal signed branch:
cache representation, idle/one-shot safety, owner domain, occupancy and
strict depletion. No child invariant is supplied as an assumption. -/
theorem layer_refined_production_raw_child_complete_state (cones : FiniteListing C)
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
    (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    LayerRefinedProductionPrefixRep frees (layerSelectionSuccessor plan selected)
      (layerRawTrackedNext cones frees plan selected
      (layerCurrentRowsConfiguration plan selected regimes enabled rows) value) (layerRefinedProductionCacheNext cache chosen fresh (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled value ownerWidth cache
        chosen fresh pickedReturn rows).fst pickedReturn) ∧
    LayerIdleSourceCounterInvariant (layerSelectionSuccessor plan selected) (layerRawTrackedNext cones frees plan selected
      (layerCurrentRowsConfiguration plan selected regimes enabled rows) value) ∧
    LayerReturnCounterInvariant (layerSelectionSuccessor plan selected) (layerRawTrackedNext cones frees plan selected
      (layerCurrentRowsConfiguration plan selected regimes enabled rows) value) ∧
    LayerRefinedProductionCacheValid cones plan.focus ownerWidth (layerRefinedProductionCacheNext cache chosen fresh (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled value ownerWidth cache
        chosen fresh pickedReturn rows).fst pickedReturn) ∧
    LayerPlainCountOccupied (layerPlainCountStateOfPlan frees (layerSelectionSuccessor plan selected) (layerRawTrackedNext cones frees plan selected
      (layerCurrentRowsConfiguration plan selected regimes enabled rows) value)) ∧
    layerRefinedProductionCacheRemaining cones (layerRefinedProductionCacheNext cache chosen fresh (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled value ownerWidth cache
        chosen fresh pickedReturn rows).fst pickedReturn) <
      layerRefinedProductionCacheRemaining cones cache := by
  have interpretation := layer_refined_production_raw_child_key_interpretation cones frees plan selected regimes enabled
    value idle ownerWidth cache valid rep chosen fresh pickedReturn keyMatch rows
  have histogramMatch := congrArg (fun output : LayerRefinedPopulationObservation => output.fst) interpretation
  have childRep := layer_refined_production_raw_child_prefix_rep cones frees plan selected regimes enabled value idle cache rep
    chosen fresh pickedReturn keyMatch rows _ histogramMatch
  have legal := layer_refined_production_prefix_actual_selection_legal frees plan value idle cache rep selected
    chosen fresh pickedReturn keyMatch
  refine ⟨childRep, ?_, ?_, ?_, ?_, ?_⟩
  · rw [layer_current_degree_values_raw]
    exact layer_refined_production_raw_child_idle cones frees plan selected regimes value idle rows
  · rw [layer_current_degree_values_raw]
    exact layer_refined_production_raw_child_returns cones frees plan selected regimes enabled value returns rows
  · exact layer_refined_production_raw_child_cache_valid cones frees plan selected regimes enabled value idle returns ownerWidth cache valid rep
      chosen fresh pickedReturn keyMatch rows
  · exact layer_refined_production_prefix_successor_occupied frees plan selected _
  · exact layer_refined_production_cache_next_decreases cones plan.focus cache chosen fresh _ pickedReturn legal

end ReducibleFlow.Formal

