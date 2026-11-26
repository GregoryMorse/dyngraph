module
public import LayerPlainProductionUnfedRecord

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- The checked record loop with the literal no-previous-source
shortcut. Invalid branches are dropped before constructing source rows. -/
def layerPlainProductionPrunedLookupStep [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (lookup : LayerPlainProductionLookup focus) (key : Nat × Nat × Bool) : Int :=
  ((layerPlainProductionRecordListing cones focus cache).elements.map (fun record =>
    if layerPlainProductionFedRecordCheck cones focus cache record.val = true then
      (Binomial cache.unplacedPhysical record.val.snd.val : Int) *
        layerPlainProductionRecordLookupStep cones focus cache valid record lookup key
    else 0)).sum

theorem layer_plain_pruned_lookup_step_congr [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (first second : LayerPlainProductionLookup focus)
    (same : ∀ child childValid leaf, first child childValid leaf = second child childValid leaf)
    (key : Nat × Nat × Bool) :
    layerPlainProductionPrunedLookupStep cones focus cache valid first key =
      layerPlainProductionPrunedLookupStep cones focus cache valid second key := by
  have callbacks : first = second := funext (fun child => funext (fun childValid => funext (same child childValid)))
  rw [callbacks]

open Classical

theorem layer_plain_pruned_lookup_step_spec [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (layers : Nat) (key : Nat × Nat × Bool) :
    layerPlainProductionPrunedLookupStep cones focus cache valid
      (fun child childValid leaf => layerPlainProductionCacheFutureSpec cones focus acyclic child childValid layers leaf) key =
      layerPlainProductionCacheFutureSpec cones focus acyclic cache valid (layers + 1) key := by
  refine Eq.trans ?_ (layer_plain_lookup_step_spec cones focus acyclic cache valid layers key)
  unfold layerPlainProductionPrunedLookupStep layerPlainProductionLookupStep
  apply congrArg List.sum
  apply List.map_congr_left
  intro record _
  split
  · rfl
  next rejected =>
    rw [layer_plain_record_lookup_step_spec cones focus acyclic cache valid record layers key,
      layer_plain_unfed_cache_record_spec_zero cones focus acyclic cache valid record rejected layers key,
      Int.mul_zero]

/-- Structurally terminating numerical code with unfed pruning at every
layer. The class compiler and terminal lookup remain unchanged. -/
def layerPlainProductionPrunedExactLookup [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) : Nat → LayerPlainProductionLookup focus
  | 0 => fun cache _ key => layerPlainProductionZeroLookup cones cache key
  | layers + 1 => fun cache valid key =>
      layerPlainProductionPrunedLookupStep cones focus cache valid
        (layerPlainProductionPrunedExactLookup cones focus layers) key

theorem layer_plain_pruned_exact_lookup_spec [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b)) (layers : Nat)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (key : Nat × Nat × Bool) :
    layerPlainProductionPrunedExactLookup cones focus layers cache valid key =
      layerPlainProductionCacheFutureSpec cones focus acyclic cache valid layers key := by
  induction layers generalizing cache key with
  | zero => exact (layer_plain_cache_zero_lookup cones focus acyclic cache valid key).symm
  | succ layers ih =>
    refine (layer_plain_pruned_lookup_step_congr cones focus cache valid
      (layerPlainProductionPrunedExactLookup cones focus layers)
      (fun child childValid leaf => layerPlainProductionCacheFutureSpec cones focus acyclic child childValid layers leaf)
      (fun child childValid leaf => ih child childValid leaf) key).trans ?_
    exact layer_plain_pruned_lookup_step_spec cones focus acyclic cache valid layers key

theorem layer_plain_pruned_exact_lookup_equals_unpruned [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b)) (layers : Nat)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (key : Nat × Nat × Bool) :
    layerPlainProductionPrunedExactLookup cones focus layers cache valid key =
      layerPlainProductionExactLookup cones focus layers cache valid key :=
  (layer_plain_pruned_exact_lookup_spec cones focus acyclic layers cache valid key).trans
    (layer_plain_exact_lookup_spec cones focus acyclic layers cache valid key).symm

def layerPlainProductionPrunedCompleteLookup [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (key : Nat × Nat × Bool) : Int :=
  ((finListing (layerPlainProductionCacheRemaining cones cache + 1)).elements.map
    (fun layers => layerPlainProductionPrunedExactLookup cones focus layers.val cache valid key)).sum

theorem layer_plain_pruned_complete_lookup_equals_unpruned [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (key : Nat × Nat × Bool) :
    layerPlainProductionPrunedCompleteLookup cones focus cache valid key =
      layerPlainProductionCompleteLookup cones focus cache valid key := by
  unfold layerPlainProductionPrunedCompleteLookup layerPlainProductionCompleteLookup
  apply congrArg List.sum
  apply List.map_congr_left
  intro layers _
  exact layer_plain_pruned_exact_lookup_equals_unpruned cones focus acyclic layers.val cache valid key

theorem layer_plain_pruned_actual_complete_lookup [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (occupied : LayerPlainCountOccupied state) (key : Nat × Nat × Bool) :
    layerFuturePlainEvaluation cones (layerPlainCountFreeListing state) (layerPlainCountPlan state)
      (layerPlainCountValues state) key =
      layerPlainProductionPrunedCompleteLookup cones state.focus (layerPlainProductionCacheData state)
        (layer_plain_actual_cache_valid state guard occupied) key :=
  (layer_plain_actual_complete_numeric_lookup cones state guard occupied key).trans
    (layer_plain_pruned_complete_lookup_equals_unpruned cones state.focus state.acyclic
      (layerPlainProductionCacheData state) (layer_plain_actual_cache_valid state guard occupied) key).symm

end ReducibleFlow.Formal


