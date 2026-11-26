module
public import LayerRefinedProductionCacheFutures

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

theorem layer_refined_production_raw_child_equal_classes (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn)
    (firstRows secondRows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes)
    (sameHistogram : (layerRefinedProductionRawSourceEmissionObservation cones frees plan selected regimes enabled value firstRows).fst = (layerRefinedProductionRawSourceEmissionObservation cones frees plan selected regimes enabled value secondRows).fst) :
    (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled value ownerWidth cache
      chosen fresh pickedReturn firstRows).fst = (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled value ownerWidth cache
      chosen fresh pickedReturn secondRows).fst := by
  have firstFixed := layer_refined_production_raw_child_key_canonical cones frees plan selected regimes enabled
    value idle ownerWidth cache valid rep chosen fresh pickedReturn keyMatch firstRows
  have secondFixed := layer_refined_production_raw_child_key_canonical cones frees plan selected regimes enabled
    value idle ownerWidth cache valid rep chosen fresh pickedReturn keyMatch secondRows
  have firstInterpretation := layer_refined_production_raw_child_key_interpretation cones frees plan selected regimes enabled
    value idle ownerWidth cache valid rep chosen fresh pickedReturn keyMatch firstRows
  have secondInterpretation := layer_refined_production_raw_child_key_interpretation cones frees plan selected regimes enabled
    value idle ownerWidth cache valid rep chosen fresh pickedReturn keyMatch secondRows
  have firstHistogram := congrArg (fun output : LayerRefinedPopulationObservation => output.fst) firstInterpretation
  have secondHistogram := congrArg (fun output : LayerRefinedPopulationObservation => output.fst) secondInterpretation
  exact layer_refined_production_canonical_fixed_histogram_injective _ _ _ firstFixed secondFixed
    (firstHistogram.symm.trans (sameHistogram.trans secondHistogram))

/-- Literal source rows with the same emitted child histogram have
identical full keyed refined continuations. This is proved by the actual
child representation and constructed cache labels, not postulated. -/
theorem layer_refined_production_raw_child_refined_future (cones : FiniteListing C)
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
    (firstRows secondRows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes)
    (sameHistogram : (layerRefinedProductionRawSourceEmissionObservation cones frees plan selected regimes enabled value firstRows).fst = (layerRefinedProductionRawSourceEmissionObservation cones frees plan selected regimes enabled value secondRows).fst) (layers : Nat) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected)
      (layerRawTrackedNext cones frees plan selected
      (layerCurrentRowsConfiguration plan selected regimes enabled firstRows) value) key histogram =
    layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected)
      (layerRawTrackedNext cones frees plan selected
      (layerCurrentRowsConfiguration plan selected regimes enabled secondRows) value) key histogram := by
  have firstState := layer_refined_production_raw_child_complete_state cones frees plan selected regimes enabled value idle returns ownerWidth cache valid rep
    chosen fresh pickedReturn keyMatch firstRows
  have secondState := layer_refined_production_raw_child_complete_state cones frees plan selected regimes enabled value idle returns ownerWidth cache valid rep
    chosen fresh pickedReturn keyMatch secondRows
  have sameClasses := layer_refined_production_raw_child_equal_classes cones frees plan selected regimes enabled value idle ownerWidth cache valid rep
    chosen fresh pickedReturn keyMatch
    firstRows secondRows sameHistogram
  rw [← sameClasses] at secondState
  have direct : (layerRawTrackedNext cones frees plan selected
      (layerCurrentRowsConfiguration plan selected regimes enabled secondRows) value).direct = (layerRawTrackedNext cones frees plan selected
      (layerCurrentRowsConfiguration plan selected regimes enabled firstRows) value).direct := by
    rw [layer_current_degree_values_raw, layer_current_degree_values_raw]
    rfl
  have returnDirect : (layerRawTrackedNext cones frees plan selected
      (layerCurrentRowsConfiguration plan selected regimes enabled secondRows) value).returnDirect = (layerRawTrackedNext cones frees plan selected
      (layerCurrentRowsConfiguration plan selected regimes enabled firstRows) value).returnDirect := by
    rw [layer_current_degree_values_raw, layer_current_degree_values_raw]
    rfl
  exact layer_refined_production_cache_raw_refined_future cones frees frees (layerSelectionSuccessor plan selected) (layerSelectionSuccessor plan selected)
    (layerRawTrackedNext cones frees plan selected
      (layerCurrentRowsConfiguration plan selected regimes enabled firstRows) value) (layerRawTrackedNext cones frees plan selected
      (layerCurrentRowsConfiguration plan selected regimes enabled secondRows) value) firstState.2.1 secondState.2.1
    (layerRefinedProductionCacheNext cache chosen fresh (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled value ownerWidth cache
      chosen fresh pickedReturn firstRows).fst pickedReturn) firstState.1 secondState.1 firstState.2.2.2.2.1 secondState.2.2.2.2.1
    firstState.2.2.1 secondState.2.2.1 (fun _ => rfl) direct returnDirect layers key histogram

theorem layer_refined_production_raw_child_refined_complete_evaluation (cones : FiniteListing C)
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
    (firstRows secondRows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes)
    (sameHistogram : (layerRefinedProductionRawSourceEmissionObservation cones frees plan selected regimes enabled value firstRows).fst = (layerRefinedProductionRawSourceEmissionObservation cones frees plan selected regimes enabled value secondRows).fst) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedEvaluation cones frees (layerSelectionSuccessor plan selected)
      (layerRawTrackedNext cones frees plan selected
      (layerCurrentRowsConfiguration plan selected regimes enabled firstRows) value) key histogram =
    layerFutureRefinedEvaluation cones frees (layerSelectionSuccessor plan selected)
      (layerRawTrackedNext cones frees plan selected
      (layerCurrentRowsConfiguration plan selected regimes enabled secondRows) value) key histogram := by
  have firstState := layer_refined_production_raw_child_complete_state cones frees plan selected regimes enabled value idle returns ownerWidth cache valid rep
    chosen fresh pickedReturn keyMatch firstRows
  have secondState := layer_refined_production_raw_child_complete_state cones frees plan selected regimes enabled value idle returns ownerWidth cache valid rep
    chosen fresh pickedReturn keyMatch secondRows
  have sameClasses := layer_refined_production_raw_child_equal_classes cones frees plan selected regimes enabled value idle ownerWidth cache valid rep
    chosen fresh pickedReturn keyMatch
    firstRows secondRows sameHistogram
  rw [← sameClasses] at secondState
  have direct : (layerRawTrackedNext cones frees plan selected
      (layerCurrentRowsConfiguration plan selected regimes enabled secondRows) value).direct = (layerRawTrackedNext cones frees plan selected
      (layerCurrentRowsConfiguration plan selected regimes enabled firstRows) value).direct := by
    rw [layer_current_degree_values_raw, layer_current_degree_values_raw]
    rfl
  have returnDirect : (layerRawTrackedNext cones frees plan selected
      (layerCurrentRowsConfiguration plan selected regimes enabled secondRows) value).returnDirect = (layerRawTrackedNext cones frees plan selected
      (layerCurrentRowsConfiguration plan selected regimes enabled firstRows) value).returnDirect := by
    rw [layer_current_degree_values_raw, layer_current_degree_values_raw]
    rfl
  exact layer_refined_production_cache_raw_complete_evaluation cones frees frees (layerSelectionSuccessor plan selected) (layerSelectionSuccessor plan selected)
    (layerRawTrackedNext cones frees plan selected
      (layerCurrentRowsConfiguration plan selected regimes enabled firstRows) value) (layerRawTrackedNext cones frees plan selected
      (layerCurrentRowsConfiguration plan selected regimes enabled secondRows) value) firstState.2.1 secondState.2.1
    (layerRefinedProductionCacheNext cache chosen fresh (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled value ownerWidth cache
      chosen fresh pickedReturn firstRows).fst pickedReturn) firstState.1 secondState.1 firstState.2.2.2.2.1 secondState.2.2.2.2.1
    firstState.2.2.1 secondState.2.2.1 (fun _ => rfl) direct returnDirect key histogram

end ReducibleFlow.Formal

