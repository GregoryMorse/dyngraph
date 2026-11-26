module
public import LayerRefinedProductionCacheFutureLabels

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F G : Type}

theorem layer_refined_production_cache_refined_future (cones : FiniteListing C) (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (firstIdle : LayerIdleSourceCounterInvariant first firstValue)
    (secondIdle : LayerIdleSourceCounterInvariant second secondValue)
    (cache : LayerRefinedProductionCacheData C)
    (firstRep : LayerRefinedProductionPrefixRep firstFrees first firstValue cache)
    (secondRep : LayerRefinedProductionPrefixRep secondFrees second secondValue cache)
    (firstOccupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan firstFrees first firstValue))
    (secondOccupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan secondFrees second secondValue))
    (firstReturns : LayerReturnCounterInvariant first firstValue)
    (secondReturns : LayerReturnCounterInvariant second secondValue)
    (focus : ∀ cone, second.focus cone = first.focus cone)
    (layers : Nat) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedTable cones firstFrees layers first (layerRelativeRefinedValue firstValue) key histogram =
      layerFutureRefinedTable cones secondFrees layers second (layerRelativeRefinedValue secondValue) key histogram := by
  let labels := layerRefinedProductionPrefixLabels firstFrees secondFrees first second firstValue secondValue firstIdle secondIdle cache
    firstRep secondRep firstOccupied secondOccupied firstReturns secondReturns focus
  exact layer_relevant_refined_future_table cones firstFrees secondFrees labels.val layers first second
    labels.property.1 _ _ labels.property.2 key histogram

/-- The entire keyed refined future, not merely its total or terminal
marginal, depends only on the numerical cache after direct normalization. -/
theorem layer_refined_production_cache_refined_complete_evaluation (cones : FiniteListing C) (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (firstIdle : LayerIdleSourceCounterInvariant first firstValue)
    (secondIdle : LayerIdleSourceCounterInvariant second secondValue)
    (cache : LayerRefinedProductionCacheData C)
    (firstRep : LayerRefinedProductionPrefixRep firstFrees first firstValue cache)
    (secondRep : LayerRefinedProductionPrefixRep secondFrees second secondValue cache)
    (firstOccupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan firstFrees first firstValue))
    (secondOccupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan secondFrees second secondValue))
    (firstReturns : LayerReturnCounterInvariant first firstValue)
    (secondReturns : LayerReturnCounterInvariant second secondValue)
    (focus : ∀ cone, second.focus cone = first.focus cone)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedEvaluation cones firstFrees first (layerRelativeRefinedValue firstValue) key histogram =
      layerFutureRefinedEvaluation cones secondFrees second (layerRelativeRefinedValue secondValue) key histogram := by
  let labels := layerRefinedProductionPrefixLabels firstFrees secondFrees first second firstValue secondValue firstIdle secondIdle cache
    firstRep secondRep firstOccupied secondOccupied firstReturns secondReturns focus
  exact layer_relevant_refined_complete_evaluation cones firstFrees secondFrees labels.val first second
    labels.property.1 _ _ labels.property.2 key histogram

theorem layer_refined_production_cache_population_complete_evaluation (cones : FiniteListing C) (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (firstIdle : LayerIdleSourceCounterInvariant first firstValue)
    (secondIdle : LayerIdleSourceCounterInvariant second secondValue)
    (cache : LayerRefinedProductionCacheData C)
    (firstRep : LayerRefinedProductionPrefixRep firstFrees first firstValue cache)
    (secondRep : LayerRefinedProductionPrefixRep secondFrees second secondValue cache)
    (firstOccupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan firstFrees first firstValue))
    (secondOccupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan secondFrees second secondValue))
    (firstReturns : LayerReturnCounterInvariant first firstValue)
    (secondReturns : LayerReturnCounterInvariant second secondValue)
    (focus : ∀ cone, second.focus cone = first.focus cone)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedPopulationEvaluation cones firstFrees first (layerRelativeRefinedValue firstValue) key histogram =
      layerFutureRefinedPopulationEvaluation cones secondFrees second (layerRelativeRefinedValue secondValue) key histogram := by
  rw [layer_future_refined_population_evaluation, layer_future_refined_population_evaluation]
  exact layer_refined_production_cache_refined_complete_evaluation cones firstFrees secondFrees first second firstValue secondValue firstIdle secondIdle cache
    firstRep secondRep firstOccupied secondOccupied firstReturns secondReturns focus key histogram

/-- Restoring equal direct counters gives exact unnormalized futures.
The equalities are necessary: these counters are not cache fields. -/
theorem layer_refined_production_cache_raw_refined_future (cones : FiniteListing C) (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (firstIdle : LayerIdleSourceCounterInvariant first firstValue)
    (secondIdle : LayerIdleSourceCounterInvariant second secondValue)
    (cache : LayerRefinedProductionCacheData C)
    (firstRep : LayerRefinedProductionPrefixRep firstFrees first firstValue cache)
    (secondRep : LayerRefinedProductionPrefixRep secondFrees second secondValue cache)
    (firstOccupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan firstFrees first firstValue))
    (secondOccupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan secondFrees second secondValue))
    (firstReturns : LayerReturnCounterInvariant first firstValue)
    (secondReturns : LayerReturnCounterInvariant second secondValue)
    (focus : ∀ cone, second.focus cone = first.focus cone)
    (direct : secondValue.direct = firstValue.direct)
    (returnDirect : secondValue.returnDirect = firstValue.returnDirect)
    (layers : Nat) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedTable cones firstFrees layers first firstValue key histogram =
      layerFutureRefinedTable cones secondFrees layers second secondValue key histogram := by
  let labels := layerRefinedProductionPrefixLabels firstFrees secondFrees first second firstValue secondValue firstIdle secondIdle cache
    firstRep secondRep firstOccupied secondOccupied firstReturns secondReturns focus
  have values : LayerTrackedValuesMatch labels.val firstValue secondValue :=
    ⟨direct, returnDirect, labels.property.2.degree, labels.property.2.returnShots⟩
  exact layer_relevant_refined_future_table cones firstFrees secondFrees labels.val layers first second
    labels.property.1 _ _ values key histogram

theorem layer_refined_production_cache_raw_complete_evaluation (cones : FiniteListing C) (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (firstIdle : LayerIdleSourceCounterInvariant first firstValue)
    (secondIdle : LayerIdleSourceCounterInvariant second secondValue)
    (cache : LayerRefinedProductionCacheData C)
    (firstRep : LayerRefinedProductionPrefixRep firstFrees first firstValue cache)
    (secondRep : LayerRefinedProductionPrefixRep secondFrees second secondValue cache)
    (firstOccupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan firstFrees first firstValue))
    (secondOccupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan secondFrees second secondValue))
    (firstReturns : LayerReturnCounterInvariant first firstValue)
    (secondReturns : LayerReturnCounterInvariant second secondValue)
    (focus : ∀ cone, second.focus cone = first.focus cone)
    (direct : secondValue.direct = firstValue.direct)
    (returnDirect : secondValue.returnDirect = firstValue.returnDirect)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedEvaluation cones firstFrees first firstValue key histogram =
      layerFutureRefinedEvaluation cones secondFrees second secondValue key histogram := by
  let labels := layerRefinedProductionPrefixLabels firstFrees secondFrees first second firstValue secondValue firstIdle secondIdle cache
    firstRep secondRep firstOccupied secondOccupied firstReturns secondReturns focus
  have values : LayerTrackedValuesMatch labels.val firstValue secondValue :=
    ⟨direct, returnDirect, labels.property.2.degree, labels.property.2.returnShots⟩
  exact layer_relevant_refined_complete_evaluation cones firstFrees secondFrees labels.val first second
    labels.property.1 _ _ values key histogram

end ReducibleFlow.Formal


