module
public import LayerPlainProductionZeroLookup

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- Executable exact-layer lookup. Recursion is structural on the
requested continuation length and calls only the numeric compiler.
No graphs, labeled edge assignments or semantic futures are evaluated. -/
def layerPlainProductionExactLookup [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) : Nat → LayerPlainProductionLookup focus
  | 0 => fun cache _ key => layerPlainProductionZeroLookup cones cache key
  | layers + 1 => fun cache valid key =>
      layerPlainProductionLookupStep cones focus cache valid
        (layerPlainProductionExactLookup cones focus layers) key

theorem layer_plain_exact_lookup_zero [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (key : Nat × Nat × Bool) :
    layerPlainProductionExactLookup cones focus 0 cache valid key =
      layerPlainProductionZeroLookup cones cache key := rfl

theorem layer_plain_exact_lookup_successor [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (layers : Nat) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (key : Nat × Nat × Bool) :
    layerPlainProductionExactLookup cones focus (layers + 1) cache valid key =
      layerPlainProductionLookupStep cones focus cache valid
        (layerPlainProductionExactLookup cones focus layers) key := rfl

open Classical

/-- Every length and every key agree with the literal accepted future
family, not merely a finite validation sample. -/
theorem layer_plain_exact_lookup_spec [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b)) (layers : Nat)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (key : Nat × Nat × Bool) :
    layerPlainProductionExactLookup cones focus layers cache valid key =
      layerPlainProductionCacheFutureSpec cones focus acyclic cache valid layers key := by
  induction layers generalizing cache key with
  | zero => exact (layer_plain_cache_zero_lookup cones focus acyclic cache valid key).symm
  | succ layers ih =>
    refine (layer_plain_lookup_step_congr cones focus cache valid
      (layerPlainProductionExactLookup cones focus layers)
      (fun child childValid leaf => layerPlainProductionCacheFutureSpec cones focus acyclic child childValid layers leaf)
      (fun child childValid leaf => ih child childValid leaf) key).trans ?_
    exact layer_plain_lookup_step_spec cones focus acyclic cache valid layers key

theorem layer_plain_exact_lookup_above_remaining [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (layers : Nat) (key : Nat × Nat × Bool) (tooMany : layerPlainProductionCacheRemaining cones cache < layers) :
    layerPlainProductionExactLookup cones focus layers cache valid key = 0 :=
  (layer_plain_exact_lookup_spec cones focus acyclic layers cache valid key).trans
    (layer_plain_cache_future_above_remaining cones focus acyclic cache valid layers key tooMany)

/-- A concrete complete plain count: sum the exact numeric layer
lookups only through the proved maximum continuation length.
This is terminating numeric code, not a semantic future enumerator.
Further memoization/decreasing-cache compression remains a separate
production implementation bridge. -/
def layerPlainProductionCompleteLookup [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (key : Nat × Nat × Bool) : Int :=
  ((finListing (layerPlainProductionCacheRemaining cones cache + 1)).elements.map
    (fun layers => layerPlainProductionExactLookup cones focus layers.val cache valid key)).sum

theorem layer_plain_complete_lookup_spec [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (key : Nat × Nat × Bool) :
    layerPlainProductionCompleteLookup cones focus cache valid key =
      layerPlainProductionCacheCompleteSpec cones focus acyclic cache valid key := by
  unfold layerPlainProductionCompleteLookup layerPlainProductionCacheCompleteSpec
    layerFuturePlainEvaluation
  dsimp only
  rw [layer_plain_cache_canonical_remaining cones focus acyclic cache valid]
  unfold layerFuturePlainBoundedTable
  apply congrArg List.sum
  apply List.map_congr_left
  intro layers _
  exact layer_plain_exact_lookup_spec cones focus acyclic layers.val cache valid key

theorem layer_plain_actual_complete_numeric_lookup [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (occupied : LayerPlainCountOccupied state) (key : Nat × Nat × Bool) :
    layerFuturePlainEvaluation cones (layerPlainCountFreeListing state) (layerPlainCountPlan state)
      (layerPlainCountValues state) key =
      layerPlainProductionCompleteLookup cones state.focus (layerPlainProductionCacheData state)
        (layer_plain_actual_cache_valid state guard occupied) key :=
  (layer_plain_actual_cache_complete_spec cones state guard occupied key).trans
    (layer_plain_complete_lookup_spec cones state.focus state.acyclic (layerPlainProductionCacheData state)
      (layer_plain_actual_cache_valid state guard occupied) key).symm

end ReducibleFlow.Formal

