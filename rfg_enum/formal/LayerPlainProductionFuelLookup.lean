module
public import LayerPlainProductionStepLinearity

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- Cumulative plain evaluation with fuel. Every recursive child query
has one less fuel; length summation is absorbed into the numeric step. -/
def layerPlainProductionFuelLookup [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) : Nat → LayerPlainProductionLookup focus
  | 0 => fun cache _ key => layerPlainProductionZeroLookup cones cache key
  | fuel + 1 => fun cache valid key =>
      layerPlainProductionZeroLookup cones cache key +
        layerPlainProductionPrunedLookupStep cones focus cache valid
          (layerPlainProductionFuelLookup cones focus fuel) key

theorem layer_plain_fuel_lookup_prefix [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (fuel : Nat)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (key : Nat × Nat × Bool) :
    layerPlainProductionFuelLookup cones focus fuel cache valid key =
      IntPrefixSum (fuel + 1) (fun layers => layerPlainProductionPrunedExactLookup cones focus layers cache valid key) := by
  induction fuel generalizing cache key with
  | zero =>
    rw [int_prefix_sum_head, int_prefix_sum_zero, Int.add_zero]
    rfl
  | succ fuel ih =>
    have callbacks : layerPlainProductionFuelLookup cones focus fuel =
        (fun child childValid leaf => IntPrefixSum (fuel + 1)
          (fun layers => layerPlainProductionPrunedExactLookup cones focus layers child childValid leaf)) := by
      funext child childValid leaf
      exact ih child childValid leaf
    change layerPlainProductionZeroLookup cones cache key +
      layerPlainProductionPrunedLookupStep cones focus cache valid
        (layerPlainProductionFuelLookup cones focus fuel) key = _
    rw [callbacks, layer_plain_pruned_lookup_step_prefix]
    conv => rhs; rw [int_prefix_sum_head]
    rfl

theorem layer_plain_fuel_remaining_complete [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (key : Nat × Nat × Bool) :
    layerPlainProductionFuelLookup cones focus (layerPlainProductionCacheRemaining cones cache) cache valid key =
      layerPlainProductionPrunedCompleteLookup cones focus cache valid key := by
  exact layer_plain_fuel_lookup_prefix cones focus (layerPlainProductionCacheRemaining cones cache) cache valid key

open Classical

/-- More fuel cannot change the result once all placements fit. This
is a theorem for every valid cache and key, not a sample termination test. -/
theorem layer_plain_fuel_sufficient_complete [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (fuel : Nat) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (key : Nat × Nat × Bool)
    (enough : layerPlainProductionCacheRemaining cones cache ≤ fuel) :
    layerPlainProductionFuelLookup cones focus fuel cache valid key =
      layerPlainProductionPrunedCompleteLookup cones focus cache valid key := by
  rw [layer_plain_fuel_lookup_prefix]
  unfold layerPlainProductionPrunedCompleteLookup
  change IntPrefixSum (fuel + 1)
    (fun layers => layerPlainProductionPrunedExactLookup cones focus layers cache valid key) =
      IntPrefixSum (layerPlainProductionCacheRemaining cones cache + 1)
        (fun layers => layerPlainProductionPrunedExactLookup cones focus layers cache valid key)
  apply int_prefix_sum_truncate
  · omega
  · intro layers lower _
    exact (layer_plain_pruned_exact_lookup_spec cones focus acyclic layers cache valid key).trans
      (layer_plain_cache_future_above_remaining cones focus acyclic cache valid layers key (by omega))

theorem layer_plain_actual_fuel_lookup [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (occupied : LayerPlainCountOccupied state) (key : Nat × Nat × Bool) (fuel : Nat)
    (enough : layerPlainProductionCacheRemaining cones (layerPlainProductionCacheData state) ≤ fuel) :
    layerPlainProductionFuelLookup cones state.focus fuel (layerPlainProductionCacheData state)
      (layer_plain_actual_cache_valid state guard occupied) key =
      layerFuturePlainEvaluation cones (layerPlainCountFreeListing state) (layerPlainCountPlan state)
        (layerPlainCountValues state) key :=
  (layer_plain_fuel_sufficient_complete cones state.focus state.acyclic fuel
    (layerPlainProductionCacheData state) (layer_plain_actual_cache_valid state guard occupied) key enough).trans
    (layer_plain_pruned_actual_complete_lookup cones state guard occupied key).symm

end ReducibleFlow.Formal

