module
public import LayerPlainProductionCacheTerminalOutput
public import LayerRelevantPlainFutures

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F G : Type w}

open Classical

theorem layer_relevant_plain_future_output (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (layers : Nat) (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerPlainValuesMatch firstFrees secondFrees labels firstValue secondValue)
    (path : LayerFuturePath first layers) :
    layerFuturePlainOutput cones firstFrees layers first firstValue path =
      layerFuturePlainOutput cones secondFrees layers second secondValue
        ((layerRelevantFuturePathLabels labels layers first second same).forward path) := by
  have finalSame := layer_relevant_plain_future_accumulation cones firstFrees secondFrees labels layers
    first second same firstValue secondValue values path
  apply Prod.ext
  · exact layer_plain_terminal_key_transport firstFrees secondFrees labels _ _ finalSame
  · exact congrArg Int.ofNat (layer_plain_terminal_weight_transport firstFrees secondFrees labels _ _ finalSame)

/-- The weaker pending/placed return quotient preserves arbitrary output
observations, not just independent singleton-key queries. -/
theorem layer_relevant_plain_output_observation (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (layers : Nat) (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerRelevantStateMatch labels first second)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerPlainValuesMatch firstFrees secondFrees labels firstValue secondValue)
    (observe : (Nat × Nat × Bool) → Int) :
    weightedTableObservation (layerFuturePlainOutputTable cones firstFrees layers first firstValue) observe =
      weightedTableObservation (layerFuturePlainOutputTable cones secondFrees layers second secondValue) observe := by
  unfold weightedTableObservation layerFuturePlainOutputTable
  rw [List.map_map, List.map_map]
  apply weighted_sum_relabel_integer _ _ (layerRelevantFuturePathLabels labels layers first second same)
  intro path
  exact congrArg (fun entry : (Nat × Nat × Bool) × Int => entry.snd * observe entry.fst)
    (layer_relevant_plain_future_output cones firstFrees secondFrees labels layers
      first second same firstValue secondValue values path)

/-- Semantic cache output specification. Its cache-state data are uniform,
but it still enumerates futures and is not the fast production recursion. -/
noncomputable def layerPlainProductionCacheOutputSpec [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (layers : Nat) : FiniteWeightedTable (Nat × Nat × Bool) :=
  layerPlainCountOutputTable cones layers (layerPlainProductionCanonicalState cones focus acyclic cache valid)

theorem layer_plain_actual_cache_output_observation [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (occupied : LayerPlainCountOccupied state) (layers : Nat) (observe : (Nat × Nat × Bool) → Int) :
    weightedTableObservation (layerPlainCountOutputTable cones layers state) observe =
      weightedTableObservation (layerPlainProductionCacheOutputSpec cones state.focus state.acyclic
        (layerPlainProductionCacheData state) (layer_plain_actual_cache_valid state guard occupied) layers) observe := by
  let cache := layerPlainProductionCacheData state
  let valid := layer_plain_actual_cache_valid state guard occupied
  let canonical := layerPlainProductionCanonicalState cones state.focus state.acyclic cache valid
  let labels := layerPlainProductionCacheLabels state canonical guard
    (layer_plain_canonical_state_population_guard cones state.focus state.acyclic cache valid) occupied
    (layer_plain_canonical_state_occupied cones state.focus state.acyclic cache valid) (fun _ => rfl)
    (layer_plain_canonical_state_cache_exact cones state.focus state.acyclic cache valid).symm
  exact layer_relevant_plain_output_observation cones _ _ labels.val layers _ _ labels.property.1
    _ _ labels.property.2 observe

noncomputable def layerPlainProductionCacheShiftedSpec [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (layers : Nat) (offset : Nat × Nat × Bool) : FiniteWeightedTable (Nat × Nat × Bool) :=
  weightedTableCompact (weightedTablePushforward (layerPlainKeyShift offset)
    (weightedTableCompact (layerPlainProductionCacheOutputSpec cones focus acyclic cache valid layers)))

/-- Coalescing preserves all preimages of an absolute Boolean-OR shift;
the cache specification remains exact even when that shift is not injective. -/
theorem layer_plain_actual_cache_shifted_lookup [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (occupied : LayerPlainCountOccupied state) (layers : Nat) (offset key : Nat × Nat × Bool) :
    weightedTableLookup (layerPlainCountShiftedTable cones layers state offset) key =
      weightedTableLookup (layerPlainProductionCacheShiftedSpec cones state.focus state.acyclic
        (layerPlainProductionCacheData state) (layer_plain_actual_cache_valid state guard occupied) layers offset) key := by
  unfold layerPlainCountShiftedTable layerPlainProductionCacheShiftedSpec
  rw [weighted_table_compact_pushforward_lookup, weighted_table_compact_pushforward_lookup,
    weighted_table_compact_observation, weighted_table_compact_observation]
  exact layer_plain_actual_cache_output_observation cones state guard occupied layers _

end ReducibleFlow.Formal


