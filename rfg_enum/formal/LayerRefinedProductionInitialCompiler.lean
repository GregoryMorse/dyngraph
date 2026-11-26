module
public import LayerRefinedProductionInitialTransition

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

theorem layer_refined_production_initial_stored_shots (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (first : plan.depth = 0) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) :
    layerTrackedReturnIndegree frees value = 0 := by
  have zero := layer_refined_production_initial_source_counters plan first value idle
  unfold layerTrackedReturnIndegree
  rw [show value.returnShots = fun _ => 0 from funext (fun source => (zero source).2)]
  exact sum_map_zero_weights _

theorem layer_refined_production_initial_offset (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (value : LayerTrackedValues F) (cache : LayerRefinedProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn) :
    let after := layerRawTrackedNext cones frees plan selected
      (layerRootOnlyConfiguration (LayerNextProfiles plan selected.val)) (layerRelativeRefinedValue value)
    (after.direct, 0, layerDegreePositiveBit after.returnDirect) =
      (layerRefinedProductionInitialTransition cones cache chosen fresh pickedReturn).snd := by
  dsimp only
  rw [layer_plain_root_only_direct, layer_plain_root_only_return_direct,
    layer_plain_selected_target_size_key cones frees plan selected chosen fresh pickedReturn keyMatch]
  have components := layer_refined_production_selection_key_components frees plan selected
    chosen fresh pickedReturn keyMatch
  rw [components.2.2]
  change (0 + layerPlainProductionSelectedSize cones chosen fresh pickedReturn, 0,
    layerDegreePositiveBit (0 + bitValue pickedReturn)) = _
  cases pickedReturn <;>
    simp [layerRefinedProductionInitialTransition, layerDegreePositiveBit, bitValue]

/-- Exact first-layer signed refined count at every relative key and
complete histogram, using the executable initial cache and key offset. -/
theorem layer_refined_production_initial_relative_child_lookup [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (first : plan.depth = 0) (selected : LayerNextSelection plan)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn)
    (layers : Nat) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedSignedStep cones frees layers plan selected (layerRelativeRefinedValue value)
      (layerRefinedRelativeQuery (layerTrackedReturnIndegree frees value) key) histogram =
    layerRefinedProductionRelativeChildDataLookup cones plan.focus plan.acyclic ownerWidth layers
      key histogram (layerRefinedProductionInitialTransition cones cache chosen fresh pickedReturn) := by
  have normalizedIdle : LayerIdleSourceCounterInvariant plan (layerRelativeRefinedValue value) := idle
  have normalizedRep : LayerRefinedProductionPrefixRep frees plan (layerRelativeRefinedValue value) cache :=
    ⟨rep.previousCones, rep.olderCones, rep.previousPhysical, rep.previousZero,
      rep.olderPhysical, rep.unplacedPhysical, rep.returnStatus⟩
  have normalizedReturns := layer_relative_refined_return_invariant plan value returns
  let after := layerRawTrackedNext cones frees plan selected
    (layerRootOnlyConfiguration (LayerNextProfiles plan selected.val)) (layerRelativeRefinedValue value)
  let child := (layerRefinedProductionInitialTransition cones cache chosen fresh pickedReturn).fst
  have state := layer_refined_production_initial_child_state cones frees plan first selected
    (layerRelativeRefinedValue value) normalizedIdle normalizedReturns cache normalizedRep chosen fresh
    pickedReturn keyMatch
  have legal := layer_refined_production_prefix_actual_selection_legal frees plan value idle cache rep
    selected chosen fresh pickedReturn keyMatch
  have childValid := layer_refined_production_initial_child_valid cones plan.focus ownerWidth cache
    valid chosen fresh pickedReturn legal
  have oldShots := layer_refined_production_initial_stored_shots frees plan first value idle
  have afterShots : layerTrackedReturnIndegree frees after = 0 := by
    unfold layerTrackedReturnIndegree
    have shots : after.returnShots = (layerRelativeRefinedValue value).returnShots :=
      funext (layer_plain_root_only_return_shots cones frees plan selected (layerRelativeRefinedValue value))
    rw [shots]
    exact oldShots
  have relativeTable := layer_refined_relative_output_table_restore cones frees layers
    (layerSelectionSuccessor plan selected) after histogram
  have queryZero : layerRefinedRelativeQuery 0 = id := by
    funext candidate
    simp [layerRefinedRelativeQuery]
  rw [afterShots, queryZero] at relativeTable
  have pushIdentity : ∀ table : FiniteWeightedTable (Nat × Nat × Bool),
      weightedTablePushforward id table = table := by
    intro table
    change List.map id table = table
    exact List.map_id table
  rw [pushIdentity] at relativeTable
  rw [layer_refined_production_initial_signed_root_step cones frees layers plan selected first,
    oldShots, queryZero]
  change layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected) after key histogram = _
  rw [layer_future_refined_relative_compact_shift, ← relativeTable,
    layer_refined_production_initial_offset cones frees plan selected value cache chosen fresh pickedReturn keyMatch]
  unfold layerRefinedProductionRelativeChildDataLookup
  rw [weighted_table_compact_pushforward_compact_lookup,
    weighted_table_compact_pushforward_compact_lookup,
    weighted_table_compact_pushforward_lookup, weighted_table_compact_pushforward_lookup]
  exact layer_refined_actual_cache_relative_observation cones frees (layerSelectionSuccessor plan selected)
    after state.2.1 state.2.2 ownerWidth child childValid state.1
    (layer_refined_production_prefix_successor_occupied frees plan selected after) layers histogram
    (fun candidate => if layerPlainKeyShift
      (layerRefinedProductionInitialTransition cones cache chosen fresh pickedReturn).snd candidate = key
      then 1 else 0)

end ReducibleFlow.Formal

