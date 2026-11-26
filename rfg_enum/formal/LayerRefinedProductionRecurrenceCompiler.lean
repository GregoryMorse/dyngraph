module
public import LayerRefinedProductionTransitionTable

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

/-- Every literal selection with this checked record has exactly the
initial or noninitial compiled descending-child continuation. -/
theorem layer_refined_production_selected_record_child_lookup [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (occupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan value))
    (record : LayerPlainProductionRecord cones plan.focus (layerRefinedProductionCachePlain cache))
    (selected : LayerNextSelection plan)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey record.val.fst.fst record.val.snd.val record.val.fst.snd)
    (layers : Nat) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedSignedStep cones frees layers plan selected (layerRelativeRefinedValue value)
      (layerRefinedRelativeQuery (layerTrackedReturnIndegree frees value) key) histogram =
    weightedTableObservation
      (layerRefinedProductionRecordChildTable cones plan.focus ownerWidth cache valid record)
      (fun child => layerRefinedProductionRelativeChildDataLookup cones plan.focus plan.acyclic
        ownerWidth layers key histogram child.val) := by
  dsimp only [layerRefinedProductionRecordChildTable]
  have phase := layer_refined_production_prefix_first_projection frees plan value idle cache rep occupied
  by_cases first : layerPlainProductionCacheFirstCheck cones (layerRefinedProductionCachePlain cache) = true
  · rw [ite_eq_left first]
    simp only [weightedTableObservation, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.one_mul, Int.add_zero]
    exact layer_refined_production_initial_relative_child_lookup cones frees plan
      (phase.mp ((layer_plain_cache_first_check_iff cones _).mp first)) selected value idle returns
      ownerWidth cache valid rep record.val.fst.fst record.val.snd.val record.val.fst.snd keyMatch
      layers key histogram
  · rw [ite_eq_right first]
    have later : plan.depth ≠ 0 :=
      fun zeroDepth => first ((layer_plain_cache_first_check_iff cones _).mpr (phase.mpr zeroDepth))
    exact layer_refined_production_noninitial_relative_child_dictionary cones frees plan selected later
      value idle returns ownerWidth cache valid rep record.val.fst.fst record.val.snd.val record.val.fst.snd
      keyMatch layers key histogram

/-- The full literal relative refined successor equals the executable
coalesced cache transition loop, including all fresh-label binomials. -/
theorem layer_refined_production_actual_relative_successor [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (occupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan value))
    (layers : Nat) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerRefinedRelativeTable cones frees (layers + 1) plan value key histogram =
    weightedTableObservation (layerRefinedProductionCompactChildTable cones plan.focus ownerWidth cache valid)
      (fun child => layerRefinedProductionRelativeChildDataLookup cones plan.focus plan.acyclic
        ownerWidth layers key histogram child.val) := by
  rw [layer_refined_production_record_signed_successor cones frees plan value idle cache rep,
    layer_refined_production_compact_child_table_observation]
  apply congrArg List.sum
  apply List.map_congr_left
  intro record _
  apply congrArg (fun total => (Binomial cache.unplacedPhysical record.val.snd.val : Int) * total)
  exact layer_refined_production_selected_record_child_lookup cones frees plan value idle returns
    ownerWidth cache valid rep occupied record
    (layerRefinedProductionRecordSample cones frees plan value idle cache rep record)
    (layer_refined_production_record_sample_key cones frees plan value idle cache rep record)
    layers key histogram

/-- Every valid numerical cache satisfies the exact refined successor
recurrence. The callback still uses the semantic child specification;
the transition loop itself is fully executable and strictly decreases. -/
theorem layer_refined_production_cache_relative_successor [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (layers : Nat) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableLookup
      (layerRefinedProductionCacheRelativeSpec cones focus acyclic ownerWidth cache (layers + 1) histogram) key =
    weightedTableObservation (layerRefinedProductionCompactChildTable cones focus ownerWidth cache valid)
      (fun child => layerRefinedProductionRelativeChildDataLookup cones focus acyclic
        ownerWidth layers key histogram child.val) := by
  let plan := layerRefinedCanonicalPlan cones focus acyclic cache valid.plain
  let value := layerRefinedCanonicalValues cache
  let frees := layerRefinedCanonicalSourceListing cache
  have idle := layer_refined_canonical_idle cones focus acyclic cache valid.plain
  have returns := layer_refined_canonical_return_invariant cones focus acyclic ownerWidth cache valid
  have rep := layer_refined_canonical_prefix_rep cones focus acyclic ownerWidth cache valid
  have occupied := layer_refined_canonical_occupied cones focus acyclic ownerWidth cache valid
  have lookup := layer_refined_actual_cache_relative_lookup cones frees plan value idle returns ownerWidth cache
    valid rep occupied (layers + 1) key histogram
  dsimp only [plan] at lookup
  simp only [layer_refined_canonical_plan_focus] at lookup
  rw [lookup]
  have compiled := layer_refined_production_actual_relative_successor cones frees plan value idle returns
    ownerWidth cache valid rep occupied layers key histogram
  dsimp only [plan] at compiled
  simpa only [layer_refined_canonical_plan_focus] using compiled

end ReducibleFlow.Formal

