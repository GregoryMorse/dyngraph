module
public import LayerPlainProductionMemoEvaluate

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- This is the native recurrence itself, for any focus map. Every
compiled child is strictly smaller, so its runtime fallback is unreachable. -/
theorem layer_plain_recursive_transition_any_focus [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (key : Nat × Nat × Bool) :
    layerPlainProductionRecursiveLookup cones focus cache valid key =
      layerPlainProductionZeroLookup cones cache key +
        weightedTableObservation (layerPlainProductionCompactChildTable cones focus cache valid)
          (layerPlainProductionChildObservation cones focus cache (layerPlainProductionRecursiveLookup cones focus) key) := by
  rw [layerPlainProductionRecursiveLookup, layer_plain_compact_child_table_observation]
  apply congrArg (fun value => layerPlainProductionZeroLookup cones cache key + value)
  apply layer_plain_pruned_lookup_smaller_congr
  intro child childValid leaf smaller
  rw [dite_eq_left smaller]

theorem layer_plain_recursive_table_lookup_any_focus [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (key : Nat × Nat × Bool) :
    weightedTableLookup (layerPlainProductionRecursiveTable cones focus cache valid) key =
      layerPlainProductionRecursiveLookup cones focus cache valid key := by
  have all : ∀ n current (currentValid : LayerPlainProductionCacheValid focus current),
      layerPlainProductionCacheRemaining cones current = n → ∀ leaf,
        weightedTableLookup (layerPlainProductionRecursiveTable cones focus current currentValid) leaf =
          layerPlainProductionRecursiveLookup cones focus current currentValid leaf := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro current currentValid size leaf
      refine Eq.trans ?_ (layer_plain_recursive_transition_any_focus cones focus current currentValid leaf).symm
      rw [layerPlainProductionRecursiveTable, weighted_table_compact_lookup, weighted_table_lookup_append,
        layer_plain_zero_table_lookup, weighted_table_bind_lookup]
      apply congrArg (fun value => layerPlainProductionZeroLookup cones current leaf + value)
      apply weighted_table_observation_congr
      intro child
      refine (layer_plain_table_shift_lookup _ _ leaf).trans ?_
      apply layer_plain_shift_lookup_congr
      intro childKey
      exact ih (layerPlainProductionCacheRemaining cones child.val.fst) (by
        have smaller := child.property.2
        omega) child.val.fst child.property.1 rfl childKey
  exact all (layerPlainProductionCacheRemaining cones cache) cache valid rfl key

/-- Actual complete memo hits, misses and updated-memo threading are exact
for arbitrary focus maps, including cyclic inputs. -/
theorem layer_plain_memo_evaluate_exact_any_focus [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (memo : LayerPlainProductionMemo focus) (memoValid : LayerPlainProductionMemoValid cones focus memo) :
    LayerPlainProductionTableExact cones focus cache valid (layerPlainProductionMemoEvaluate cones focus cache valid memo).fst ∧
      LayerPlainProductionMemoValid cones focus (layerPlainProductionMemoEvaluate cones focus cache valid memo).snd := by
  have all : ∀ n current (currentValid : LayerPlainProductionCacheValid focus current)
      currentMemo, LayerPlainProductionMemoValid cones focus currentMemo →
      layerPlainProductionCacheRemaining cones current = n →
        LayerPlainProductionTableExact cones focus current currentValid
          (layerPlainProductionMemoEvaluate cones focus current currentValid currentMemo).fst ∧
        LayerPlainProductionMemoValid cones focus
          (layerPlainProductionMemoEvaluate cones focus current currentValid currentMemo).snd := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro current currentValid currentMemo validMemo size
      rw [layerPlainProductionMemoEvaluate]
      cases found : layerPlainProductionMemoFind cones focus current currentMemo with
      | some table =>
        exact ⟨layer_plain_memo_find_exact cones focus current currentValid currentMemo validMemo table found, validMemo⟩
      | none =>
        dsimp only
        let query := fun (child : LayerPlainProductionDescendingChild cones focus current) nextMemo =>
          layerPlainProductionMemoEvaluate cones focus child.val.fst child.property.1 nextMemo
        have queryExact : ∀ child nextMemo, LayerPlainProductionMemoValid cones focus nextMemo →
            LayerPlainProductionTableExact cones focus child.val.fst child.property.1 (query child nextMemo).fst ∧
              LayerPlainProductionMemoValid cones focus (query child nextMemo).snd := by
          intro child nextMemo nextValid
          exact ih (layerPlainProductionCacheRemaining cones child.val.fst) (by
            have smaller := child.property.2
            omega) child.val.fst child.property.1 nextMemo nextValid rfl
        have processed := layer_plain_child_requests_exact cones focus current query queryExact
          (layerPlainProductionCompactChildTable cones focus current currentValid) currentMemo validMemo
        let queried := layerPlainProductionChildRequests cones focus current query
          (layerPlainProductionCompactChildTable cones focus current currentValid) currentMemo
        let output := weightedTableCompact (layerPlainProductionZeroTable cones current ++ queried.fst)
        have outputExact : LayerPlainProductionTableExact cones focus current currentValid output := by
          intro key
          rw [weighted_table_compact_lookup, weighted_table_lookup_append, layer_plain_zero_table_lookup,
            processed.1 key]
          exact (layer_plain_recursive_transition_any_focus cones focus current currentValid key).symm
        exact ⟨outputExact, layer_plain_memo_insert_valid cones focus queried.snd processed.2 current currentValid output outputExact⟩
  exact all (layerPlainProductionCacheRemaining cones cache) cache valid memo memoValid rfl

end ReducibleFlow.Formal

