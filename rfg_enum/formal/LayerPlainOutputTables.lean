module
public import LayerPlainKeyOffsets
public import FiniteWeightedTables

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- A semantic output table of actual accepted future paths. It is a
specification for the compressed evaluator, not an efficient enumerator. -/
noncomputable def layerFuturePlainOutput (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (path : LayerFuturePath plan layers) : (Nat × Nat × Bool) × Int :=
  let finalValue := layerFutureAccumulate cones frees layers plan value path
  (layerTrackedPlainKey frees finalValue, (layerTrackedPlainTerminalWeight frees finalValue : Int))

noncomputable def layerFuturePlainOutputTable (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) :
    FiniteWeightedTable (Nat × Nat × Bool) :=
  (layerFuturePathListing cones frees plan layers).elements.map
    (layerFuturePlainOutput cones frees layers plan value)

theorem layer_future_plain_output_lookup (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    weightedTableLookup (layerFuturePlainOutputTable cones frees layers plan value) key =
      layerFuturePlainTable cones frees layers plan value key := by
  unfold weightedTableLookup weightedTableObservation layerFuturePlainOutputTable layerFuturePlainTable
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro path _
  change (layerTrackedPlainTerminalWeight frees (layerFutureAccumulate cones frees layers plan value path) : Int) *
      (if layerTrackedPlainKey frees (layerFutureAccumulate cones frees layers plan value path) = key then 1 else 0) =
    if layerTrackedPlainKey frees (layerFutureAccumulate cones frees layers plan value path) = key
      then (layerTrackedPlainTerminalWeight frees (layerFutureAccumulate cones frees layers plan value path) : Int) else 0
  by_cases same : layerTrackedPlainKey frees (layerFutureAccumulate cones frees layers plan value path) = key <;>
    simp [same]

theorem layer_future_plain_output_relative (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (path : LayerFuturePath plan layers) :
    layerFuturePlainOutput cones frees layers plan value path =
      (layerPlainKeyShift (layerTrackedPlainKey frees value)
        (layerFuturePlainOutput cones frees layers plan (layerRelativePlainValue value) path).fst,
       (layerFuturePlainOutput cones frees layers plan (layerRelativePlainValue value) path).snd) := by
  apply Prod.ext
  · exact layer_future_relative_plain_key cones frees layers plan value path
  · exact congrArg Int.ofNat (layer_future_relative_plain_terminal_weight cones frees layers plan value path)

theorem layer_future_plain_output_table_relative (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) :
    layerFuturePlainOutputTable cones frees layers plan value =
      weightedTablePushforward (layerPlainKeyShift (layerTrackedPlainKey frees value))
        (layerFuturePlainOutputTable cones frees layers plan (layerRelativePlainValue value)) := by
  unfold layerFuturePlainOutputTable weightedTablePushforward
  rw [List.map_map]
  apply List.map_congr_left
  intro path _
  exact layer_future_plain_output_relative cones frees layers plan value path

/-- The implementation may compact a child before shifting it, even
when a shift merges two output keys. No injectivity premise is needed. -/
theorem weighted_table_compact_pushforward_compact_lookup {K : Type u} {J : Type w} [DecidableEq K] [DecidableEq J]
    (mapping : K → J) (table : FiniteWeightedTable K) (key : J) :
    weightedTableLookup (weightedTableCompact (weightedTablePushforward mapping (weightedTableCompact table))) key =
      weightedTableLookup (weightedTableCompact (weightedTablePushforward mapping table)) key := by
  rw [weighted_table_compact_pushforward_lookup, weighted_table_compact_observation,
    weighted_table_compact_pushforward_lookup]

/-- Exact restoration of the absolute keyed continuation from its
relative child output table, with duplicate keys and zero terms handled. -/
theorem layer_future_plain_relative_compact_shift (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees layers plan value key =
      weightedTableLookup
        (weightedTableCompact (weightedTablePushforward (layerPlainKeyShift (layerTrackedPlainKey frees value))
          (weightedTableCompact (layerFuturePlainOutputTable cones frees layers plan (layerRelativePlainValue value))))) key := by
  rw [weighted_table_compact_pushforward_compact_lookup, weighted_table_compact_lookup,
    ← layer_future_plain_output_table_relative]
  exact (layer_future_plain_output_lookup cones frees layers plan value key).symm

theorem layer_future_plain_output_compact_exact (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    weightedTableLookup (weightedTableCompact (layerFuturePlainOutputTable cones frees layers plan value)) key =
      layerFuturePlainTable cones frees layers plan value key := by
  rw [weighted_table_compact_lookup]
  exact layer_future_plain_output_lookup cones frees layers plan value key

end ReducibleFlow.Formal

