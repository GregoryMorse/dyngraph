module
public import LayerRefinedProductionCompleteRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- The terminal output records the full manuscript histogram. The one
virtual return is added once, after physical escape choices are counted. -/
def layerRefinedProductionFullTerminalClasses (cache : LayerRefinedProductionCacheData C)
    (physical : LayerRefinedProductionClasses) : LayerRefinedProductionClasses :=
  layerRefinedProductionCanonicalizeClasses
    (physical ++ if cache.returnStatus = 1 ∨ cache.returnStatus = 2 then [((1, false), 1)] else [])

def layerRefinedProductionFullTerminalTable (cache : LayerRefinedProductionCacheData C) :
    FiniteWeightedTable LayerRefinedProductionOutputKey :=
  weightedTableCompact (weightedTablePushforward
    (fun output => (output.fst, layerRefinedProductionFullTerminalClasses cache output.snd))
    (layerRefinedProductionCacheTerminalTable cache))

def layerRefinedProductionZeroTable (cones : FiniteListing C)
    (cache : LayerRefinedProductionCacheData C) : FiniteWeightedTable LayerRefinedProductionOutputKey :=
  if layerPlainProductionCacheTerminalCheck cones (layerRefinedProductionCachePlain cache) = true then
    layerRefinedProductionFullTerminalTable cache
  else []

def layerRefinedProductionOutputShift (offset : Nat × Nat × Bool)
    (output : LayerRefinedProductionOutputKey) : LayerRefinedProductionOutputKey :=
  (layerPlainKeyShift offset output.fst, output.snd)

open Classical

/-- Mathematical observation of an executable full output dictionary.
Function equality occurs only in this specification, not in the evaluator. -/
noncomputable def layerRefinedProductionOutputTest (key : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat) (output : LayerRefinedProductionOutputKey) : Int :=
  if output.fst = key then
    if layerRefinedProductionClassHistogram output.snd = histogram then 1 else 0
  else 0

noncomputable def layerRefinedProductionOutputSlice
    (table : FiniteWeightedTable LayerRefinedProductionOutputKey) (histogram : (Nat × Bool) → Nat) :
    FiniteWeightedTable (Nat × Nat × Bool) :=
  table.map (fun entry => (entry.fst.fst, entry.snd *
    (if layerRefinedProductionClassHistogram entry.fst.snd = histogram then 1 else 0)))

theorem layer_refined_production_full_terminal_histogram (cache : LayerRefinedProductionCacheData C)
    (physical : LayerRefinedProductionClasses) :
    layerRefinedProductionClassHistogram (layerRefinedProductionFullTerminalClasses cache physical) =
      (fun tag => layerRefinedProductionClassHistogram physical tag +
        levelReturnHistogram (layerRefinedCanonicalReturn cache) tag) := by
  unfold layerRefinedProductionFullTerminalClasses
  rw [layer_refined_production_canonicalize_histogram, layer_refined_production_histogram_append]
  funext tag
  by_cases present : cache.returnStatus = 1 ∨ cache.returnStatus = 2 <;>
    simp [layerRefinedCanonicalReturn, levelReturnHistogram, present,
      layerRefinedProductionClassHistogram, eq_comm]

theorem layer_refined_production_output_slice_lookup
    (table : FiniteWeightedTable LayerRefinedProductionOutputKey)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableLookup (layerRefinedProductionOutputSlice table histogram) key =
      weightedTableObservation table (layerRefinedProductionOutputTest key histogram) := by
  unfold layerRefinedProductionOutputSlice weightedTableLookup weightedTableObservation
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  by_cases sameKey : entry.fst.fst = key <;>
    by_cases sameHistogram : layerRefinedProductionClassHistogram entry.fst.snd = histogram <;>
      simp [layerRefinedProductionOutputTest, sameKey, sameHistogram]

theorem layer_refined_production_output_slice_shift
    (table : FiniteWeightedTable LayerRefinedProductionOutputKey)
    (offset : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerRefinedProductionOutputSlice
      (weightedTablePushforward (layerRefinedProductionOutputShift offset) table) histogram =
      weightedTablePushforward (layerPlainKeyShift offset)
        (layerRefinedProductionOutputSlice table histogram) := by
  simp only [layerRefinedProductionOutputSlice, weightedTablePushforward, List.map_map]
  rfl

/-- Full histogram lookup through a noninjective key shift has exactly
the same one or two inverse Boolean keys as the numerical child step. -/
theorem layer_refined_production_full_output_shift_lookup
    (table : FiniteWeightedTable LayerRefinedProductionOutputKey)
    (offset key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableObservation (weightedTablePushforward (layerRefinedProductionOutputShift offset) table)
      (layerRefinedProductionOutputTest key histogram) =
    layerPlainProductionShiftLookup offset key
      (fun leaf => weightedTableObservation table (layerRefinedProductionOutputTest leaf histogram)) := by
  rw [← layer_refined_production_output_slice_lookup, layer_refined_production_output_slice_shift,
    layer_plain_table_shift_lookup]
  apply layer_plain_shift_lookup_congr
  intro leaf
  exact layer_refined_production_output_slice_lookup table leaf histogram

/-- The executable full terminal dictionary is the exact zero-layer
cache specification, with the virtual return restored only once. -/
theorem layer_refined_production_zero_table_spec [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableObservation (layerRefinedProductionZeroTable cones cache)
      (layerRefinedProductionOutputTest key histogram) =
    weightedTableLookup
      (layerRefinedProductionCacheRelativeSpec cones focus acyclic ownerWidth cache 0 histogram) key := by
  rw [layer_refined_production_cache_zero_lookup cones focus acyclic ownerWidth cache valid key histogram]
  unfold layerRefinedProductionZeroTable
  split
  · unfold layerRefinedProductionFullTerminalTable
    rw [weighted_table_compact_observation, weighted_table_pushforward_observation]
    apply weighted_table_observation_congr
    intro output
    simp only [layerRefinedProductionOutputTest, layer_refined_production_full_terminal_histogram]
  · rfl

end ReducibleFlow.Formal

