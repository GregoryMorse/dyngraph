module
public import LayerPlainProductionCompleteRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- A genuinely decreasing-cache evaluator. The executable fallback
on a nondecreasing query is unreachable inside a legal record, as
proved by the smaller-cache congruence lemmas. It is not an external
fuel parameter or a semantic future enumerator. -/
def layerPlainProductionRecursiveLookup [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (key : Nat × Nat × Bool) : Int :=
  layerPlainProductionZeroLookup cones cache key +
    layerPlainProductionPrunedLookupStep cones focus cache valid
      (fun child childValid leaf =>
        if smaller : layerPlainProductionCacheRemaining cones child <
            layerPlainProductionCacheRemaining cones cache then
          layerPlainProductionRecursiveLookup cones focus child childValid leaf
        else 0) key
termination_by layerPlainProductionCacheRemaining cones cache
decreasing_by exact smaller

open Classical

theorem layer_plain_recursive_lookup_complete [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (key : Nat × Nat × Bool) :
    layerPlainProductionRecursiveLookup cones focus cache valid key =
      layerPlainProductionPrunedCompleteLookup cones focus cache valid key := by
  have all : ∀ n current (currentValid : LayerPlainProductionCacheValid focus current),
      layerPlainProductionCacheRemaining cones current = n → ∀ leaf,
        layerPlainProductionRecursiveLookup cones focus current currentValid leaf =
          layerPlainProductionPrunedCompleteLookup cones focus current currentValid leaf := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro current currentValid size leaf
      refine Eq.trans ?_ (layer_plain_complete_numeric_recurrence cones focus acyclic current currentValid leaf).symm
      rw [layerPlainProductionRecursiveLookup]
      apply congrArg (fun value => layerPlainProductionZeroLookup cones current leaf + value)
      apply layer_plain_pruned_lookup_smaller_congr
      intro child childValid childKey smaller
      rw [dif_pos smaller]
      exact ih (layerPlainProductionCacheRemaining cones child) (by omega) child childValid rfl childKey
  exact all (layerPlainProductionCacheRemaining cones cache) cache valid rfl key

/-- The complete recurrence has no runtime fallback in its mathematical
equation: all queries made by the compiled step are strictly smaller. -/
theorem layer_plain_recursive_lookup_recurrence [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (key : Nat × Nat × Bool) :
    layerPlainProductionRecursiveLookup cones focus cache valid key =
      layerPlainProductionZeroLookup cones cache key +
        layerPlainProductionPrunedLookupStep cones focus cache valid
          (layerPlainProductionRecursiveLookup cones focus) key := by
  rw [layer_plain_recursive_lookup_complete cones focus acyclic cache valid key,
    layer_plain_complete_numeric_recurrence cones focus acyclic cache valid key]
  apply congrArg (fun value => layerPlainProductionZeroLookup cones cache key + value)
  apply layer_plain_pruned_lookup_step_congr
  intro child childValid leaf
  exact (layer_plain_recursive_lookup_complete cones focus acyclic child childValid leaf).symm

theorem layer_plain_recursive_lookup_spec [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a = some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (key : Nat × Nat × Bool) :
    layerPlainProductionRecursiveLookup cones focus cache valid key =
      layerPlainProductionCacheCompleteSpec cones focus acyclic cache valid key :=
  (layer_plain_recursive_lookup_complete cones focus acyclic cache valid key).trans
    ((layer_plain_pruned_complete_lookup_equals_unpruned cones focus acyclic cache valid key).trans
      (layer_plain_complete_lookup_spec cones focus acyclic cache valid key))

theorem layer_plain_actual_recursive_lookup [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (guard : LayerNumericPlainPopulationGuard state.populations)
    (occupied : LayerPlainCountOccupied state) (key : Nat × Nat × Bool) :
    layerPlainProductionRecursiveLookup cones state.focus (layerPlainProductionCacheData state)
      (layer_plain_actual_cache_valid state guard occupied) key =
      layerFuturePlainEvaluation cones (layerPlainCountFreeListing state) (layerPlainCountPlan state)
        (layerPlainCountValues state) key :=
  (layer_plain_recursive_lookup_complete cones state.focus state.acyclic (layerPlainProductionCacheData state)
    (layer_plain_actual_cache_valid state guard occupied) key).trans
      (layer_plain_pruned_actual_complete_lookup cones state guard occupied key).symm

end ReducibleFlow.Formal


