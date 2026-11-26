module
public import LayerPlainProductionSmallerLookup

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

open Classical

/-- The complete count satisfies the actual production equation:
terminal contribution plus one checked numeric layer whose children
are complete counts. The child's placement bound need not equal the
parent's; sufficient-fuel invariance proves that mismatch harmless. -/
theorem layer_plain_complete_numeric_recurrence [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (key : Nat × Nat × Bool) :
    layerPlainProductionPrunedCompleteLookup cones focus cache valid key =
      layerPlainProductionZeroLookup cones cache key +
        layerPlainProductionPrunedLookupStep cones focus cache valid
          (layerPlainProductionPrunedCompleteLookup cones focus) key := by
  have full := layer_plain_fuel_remaining_complete cones focus cache valid key
  cases remaining : layerPlainProductionCacheRemaining cones cache with
  | zero =>
    rw [remaining] at full
    rw [layer_plain_zero_remaining_pruned_step cones focus cache valid remaining]
    exact full.symm.trans (Int.add_zero _).symm
  | succ fuel =>
    rw [remaining] at full
    change layerPlainProductionZeroLookup cones cache key +
      layerPlainProductionPrunedLookupStep cones focus cache valid
        (layerPlainProductionFuelLookup cones focus fuel) key =
          layerPlainProductionPrunedCompleteLookup cones focus cache valid key at full
    refine full.symm.trans (congrArg (fun value => layerPlainProductionZeroLookup cones cache key + value) ?_)
    apply layer_plain_pruned_lookup_smaller_congr
    intro child childValid leaf smaller
    apply layer_plain_fuel_sufficient_complete cones focus acyclic fuel child childValid leaf
    rw [remaining] at smaller
    omega

theorem layer_plain_complete_empty_numeric_lookup [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (empty : layerPlainProductionCacheRemaining cones cache = 0) (key : Nat × Nat × Bool) :
    layerPlainProductionPrunedCompleteLookup cones focus cache valid key =
      layerPlainProductionZeroLookup cones cache key := by
  rw [layer_plain_complete_numeric_recurrence cones focus acyclic cache valid key,
    layer_plain_zero_remaining_pruned_step cones focus cache valid empty, Int.add_zero]

end ReducibleFlow.Formal


