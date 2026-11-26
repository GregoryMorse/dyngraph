module
public import LayerRefinedProductionChildShotShift

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F G : Type}

open Classical

/-- Convert a stored-shot-inclusive output key to the newly emitted
indegree coordinate. Histogram flags are carried by the table weight. -/
def layerRefinedRelativeOutputKey (oldShots : Nat) (key : Nat × Nat × Bool) :
    Nat × Nat × Bool := (key.fst, key.snd.fst - oldShots, key.snd.snd)

theorem layer_refined_relative_output_query (oldShots : Nat) (key : Nat × Nat × Bool) :
    layerRefinedRelativeOutputKey oldShots (layerRefinedRelativeQuery oldShots key) = key := by
  simp [layerRefinedRelativeOutputKey, layerRefinedRelativeQuery]

theorem layer_refined_relative_query_output (oldShots : Nat) (key : Nat × Nat × Bool)
    (bounded : oldShots ≤ key.snd.fst) :
    layerRefinedRelativeQuery oldShots (layerRefinedRelativeOutputKey oldShots key) = key := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change oldShots + (key.snd.fst - oldShots) = key.snd.fst
      omega
    · rfl

theorem layer_refined_relative_output_key_test (oldShots : Nat)
    (absolute relative : Nat × Nat × Bool) (bounded : oldShots ≤ absolute.snd.fst) :
    layerRefinedRelativeOutputKey oldShots absolute = relative ↔
      absolute = layerRefinedRelativeQuery oldShots relative := by
  constructor
  · intro same
    exact (layer_refined_relative_query_output oldShots absolute bounded).symm.trans
      (congrArg (layerRefinedRelativeQuery oldShots) same)
  · intro same
    rw [same, layer_refined_relative_output_query]

/-- A finite relative output table preserves complete histogram weights
while normalizing only keys of actual accepted semantic future paths. -/
noncomputable def layerRefinedRelativeOutputTable (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (histogram : (Nat × Bool) → Nat) :
    FiniteWeightedTable (Nat × Nat × Bool) :=
  weightedTablePushforward (layerRefinedRelativeOutputKey (layerTrackedReturnIndegree frees value))
    (layerFutureRefinedOutputTable cones frees layers plan (layerRelativeRefinedValue value) histogram)

/-- Every actual inclusive output lies above the old-shot total, so
natural-number subtraction loses no output key or multiplicity. -/
theorem layer_refined_relative_output_support (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (histogram : (Nat × Bool) → Nat) :
    WeightedTableKeyProperty (fun key => layerTrackedReturnIndegree frees value ≤ key.snd.fst)
      (layerFutureRefinedOutputTable cones frees layers plan (layerRelativeRefinedValue value) histogram) := by
  intro entry member
  obtain ⟨path, _, same⟩ := List.mem_map.mp member
  subst entry
  exact layer_future_refined_shot_total_lower_bound cones frees layers plan value path

theorem layer_refined_relative_output_table_lookup (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (key : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat) :
    weightedTableLookup (layerRefinedRelativeOutputTable cones frees layers plan value histogram) key =
      layerRefinedRelativeTable cones frees layers plan value key histogram := by
  rw [layer_refined_relative_output_lookup]
  unfold layerRefinedRelativeOutputTable weightedTableLookup
  rw [weighted_table_pushforward_observation]
  unfold weightedTableObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry member
  have bounded := layer_refined_relative_output_support cones frees layers plan value histogram entry member
  have test := layer_refined_relative_output_key_test (layerTrackedReturnIndegree frees value)
    entry.fst key bounded
  dsimp only
  simp only [test]

/-- Restoring the old-shot query on the entire finite relative table
recovers the exact inclusive table, before any coalescing. -/
theorem layer_refined_relative_output_table_restore (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (histogram : (Nat × Bool) → Nat) :
    weightedTablePushforward (layerRefinedRelativeQuery (layerTrackedReturnIndegree frees value))
      (layerRefinedRelativeOutputTable cones frees layers plan value histogram) =
    layerFutureRefinedOutputTable cones frees layers plan (layerRelativeRefinedValue value) histogram := by
  unfold layerRefinedRelativeOutputTable weightedTablePushforward
  rw [List.map_map]
  calc
    _ = (layerFutureRefinedOutputTable cones frees layers plan
        (layerRelativeRefinedValue value) histogram).map id := by
      apply List.map_congr_left
      intro entry member
      apply Prod.ext
      · exact layer_refined_relative_query_output _ entry.fst
          (layer_refined_relative_output_support cones frees layers plan value histogram entry member)
      · rfl
    _ = _ := List.map_id _

/-- The prefix cache stores the exact old-shot total also before terminal
depletion: idle unplaced and virtual sources contribute zero. -/
theorem layer_refined_production_prefix_stored_shots (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache) :
    layerTrackedReturnIndegree frees value = layerRefinedProductionClassShots cache.olderPhysical := by
  let placed := layerRefinedProductionPlacedSourceListing frees plan
  have flags := layer_refined_production_actual_source_shot_flags placed
    (fun source => layerRefinedProductionTrackedSourceTag value source.val)
    (layerRefinedProductionCacheClasses cache)
    (layer_refined_production_prefix_placed_counts frees plan value cache rep)
  have exactFlags := congrArg List.sum (List.map_congr_left (l := placed.elements)
    (fun source _ => (layer_refined_production_tracked_shot_flag_exact value source.val
      (returns.shots source.val).1).symm))
  have placedShots := exactFlags.trans flags
  have restricted := weighted_subtype_sum frees (LayerRefinedProductionPlacedSource plan)
    value.returnShots
  have same : (frees.elements.map (fun source =>
      if LayerRefinedProductionPlacedSource plan source then value.returnShots source else 0)).sum =
      layerTrackedReturnIndegree frees value := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro source _
    by_cases active : LayerRefinedProductionPlacedSource plan source
    · rw [ite_eq_left active]
    · rw [ite_eq_right active]
      have idleSource : plan.position (.inr source) = 0 ∨ plan.ret = some source := by
        by_cases physical : plan.ret ≠ some source
        · have unplaced : layerPlacementCohort plan (.inr source) = .unplaced :=
            Classical.byContradiction (fun placed => active ⟨physical, placed⟩)
          exact Or.inl ((layer_placement_cohort_unplaced plan (.inr source)).mp unplaced)
        · exact Or.inr (Classical.byContradiction physical)
      exact (idle source idleSource).2.symm
  exact same.symm.trans (restricted.symm.trans
    (placedShots.trans (layer_refined_production_cache_classes_shots cache)))

/-- Relative child outputs transport as complete finite key observations
between represented prefixes with the same exact cache. -/
theorem layer_refined_production_cache_relative_output_observation (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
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
    (layers : Nat) (histogram : (Nat × Bool) → Nat) (observe : (Nat × Nat × Bool) → Int) :
    weightedTableObservation
      (layerRefinedRelativeOutputTable cones firstFrees layers first firstValue histogram) observe =
    weightedTableObservation
      (layerRefinedRelativeOutputTable cones secondFrees layers second secondValue histogram) observe := by
  unfold layerRefinedRelativeOutputTable
  rw [weighted_table_pushforward_observation, weighted_table_pushforward_observation]
  rw [layer_refined_production_prefix_stored_shots firstFrees first firstValue firstIdle
      firstReturns cache firstRep,
    layer_refined_production_prefix_stored_shots secondFrees second secondValue secondIdle
      secondReturns cache secondRep]
  exact layer_refined_production_cache_output_observation cones firstFrees secondFrees first second
    firstValue secondValue firstIdle secondIdle cache firstRep secondRep firstOccupied secondOccupied
    firstReturns secondReturns focus layers histogram
    (fun key => observe (layerRefinedRelativeOutputKey
      (layerRefinedProductionClassShots cache.olderPhysical) key))

end ReducibleFlow.Formal

