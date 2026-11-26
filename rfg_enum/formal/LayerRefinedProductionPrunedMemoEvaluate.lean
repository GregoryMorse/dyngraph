module
public import LayerRefinedProductionPrunedTransition

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- The displayed pruned memo loop. Rejected records are discarded
before source rows are formed, while hits and updated-memo reuse retain
the same exact complete-cache encoding and full output dictionaries. -/
def layerRefinedProductionPrunedMemoEvaluate [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (memo : LayerRefinedProductionMemo cones focus ownerWidth) :
    FiniteWeightedTable LayerRefinedProductionOutputKey × LayerRefinedProductionMemo cones focus ownerWidth :=
  match layerRefinedProductionMemoFind cones focus ownerWidth cache memo with
  | some table => (table, memo)
  | none =>
      let queried := layerRefinedProductionChildRequests cones focus ownerWidth cache
        (fun child nextMemo => layerRefinedProductionPrunedMemoEvaluate cones focus ownerWidth
          child.val.fst child.property.1 nextMemo)
        (layerRefinedProductionPrunedChildTable cones focus ownerWidth cache valid) memo
      let table := weightedTableCompact (layerRefinedProductionZeroTable cones cache ++ queried.fst)
      (table, ⟨cache, valid, table⟩ :: queried.snd)
termination_by layerRefinedProductionCacheRemaining cones cache
decreasing_by exact child.property.2

/-- Every valid incoming memo is preserved by the optimized boundary
loop; every returned full histogram/key count equals the complete table. -/
theorem layer_refined_production_pruned_memo_evaluate_exact [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (memo : LayerRefinedProductionMemo cones focus ownerWidth)
    (memoValid : LayerRefinedProductionMemoValid cones focus ownerWidth memo) :
    LayerRefinedProductionTableExact cones focus ownerWidth cache valid
      (layerRefinedProductionPrunedMemoEvaluate cones focus ownerWidth cache valid memo).fst ∧
    LayerRefinedProductionMemoValid cones focus ownerWidth
      (layerRefinedProductionPrunedMemoEvaluate cones focus ownerWidth cache valid memo).snd := by
  have all : ∀ n current (currentValid : LayerRefinedProductionCacheValid cones focus ownerWidth current)
      currentMemo, LayerRefinedProductionMemoValid cones focus ownerWidth currentMemo →
      layerRefinedProductionCacheRemaining cones current = n →
    LayerRefinedProductionTableExact cones focus ownerWidth current currentValid
      (layerRefinedProductionPrunedMemoEvaluate cones focus ownerWidth current currentValid currentMemo).fst ∧
    LayerRefinedProductionMemoValid cones focus ownerWidth
      (layerRefinedProductionPrunedMemoEvaluate cones focus ownerWidth current currentValid currentMemo).snd := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro current currentValid currentMemo validMemo size
      rw [layerRefinedProductionPrunedMemoEvaluate]
      cases found : layerRefinedProductionMemoFind cones focus ownerWidth current currentMemo with
      | some table =>
        exact ⟨layer_refined_production_memo_find_exact cones focus ownerWidth current currentValid
          currentMemo validMemo table found, validMemo⟩
      | none =>
        dsimp only
        let query := fun (child : LayerRefinedProductionDescendingChild cones focus ownerWidth current) nextMemo =>
          layerRefinedProductionPrunedMemoEvaluate cones focus ownerWidth child.val.fst child.property.1 nextMemo
        have queryExact : ∀ child nextMemo, LayerRefinedProductionMemoValid cones focus ownerWidth nextMemo →
            LayerRefinedProductionTableExact cones focus ownerWidth child.val.fst child.property.1
              (query child nextMemo).fst ∧
            LayerRefinedProductionMemoValid cones focus ownerWidth (query child nextMemo).snd := by
          intro child nextMemo nextValid
          exact ih (layerRefinedProductionCacheRemaining cones child.val.fst) (by
            have smaller := child.property.2
            omega) child.val.fst child.property.1 nextMemo nextValid rfl
        have processed := layer_refined_production_child_requests_exact cones focus ownerWidth current query queryExact
          (layerRefinedProductionPrunedChildTable cones focus ownerWidth current currentValid) currentMemo validMemo
        let queried := layerRefinedProductionChildRequests cones focus ownerWidth current query
          (layerRefinedProductionPrunedChildTable cones focus ownerWidth current currentValid) currentMemo
        let output := weightedTableCompact (layerRefinedProductionZeroTable cones current ++ queried.fst)
        have outputExact : LayerRefinedProductionTableExact cones focus ownerWidth current currentValid output := by
          intro key histogram
          rw [weighted_table_compact_observation, weighted_table_observation_append,
            processed.1 key histogram]
          exact (layer_refined_production_pruned_recursive_equation cones focus acyclic ownerWidth current currentValid
            key histogram).symm
        exact ⟨outputExact, layer_refined_production_memo_insert_valid cones focus ownerWidth queried.snd
          processed.2 current currentValid output outputExact⟩
  exact all (layerRefinedProductionCacheRemaining cones cache) cache valid memo memoValid rfl

theorem layer_refined_production_pruned_memo_evaluate_spec [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (memo : LayerRefinedProductionMemo cones focus ownerWidth)
    (memoValid : LayerRefinedProductionMemoValid cones focus ownerWidth memo)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableObservation (layerRefinedProductionPrunedMemoEvaluate cones focus ownerWidth cache valid memo).fst
      (layerRefinedProductionOutputTest key histogram) =
      layerRefinedProductionCacheCompleteSpec cones focus acyclic ownerWidth cache key histogram :=
  layer_refined_production_exact_table_complete_spec cones focus acyclic ownerWidth cache valid _
    (layer_refined_production_pruned_memo_evaluate_exact cones focus acyclic ownerWidth cache valid memo memoValid).1
    key histogram

def layerRefinedProductionPrunedMemoRootTable [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (physical : Nat) (returnPresent : Bool) :
    FiniteWeightedTable LayerRefinedProductionOutputKey :=
  (layerRefinedProductionPrunedMemoEvaluate cones focus
    (layerRefinedProductionCacheRemaining cones (layerRefinedProductionRootCache C physical returnPresent))
    (layerRefinedProductionRootCache C physical returnPresent)
    (layer_refined_production_raw_root_valid cones focus physical returnPresent) []).fst

theorem layer_refined_production_pruned_memo_root_equals_unpruned [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableObservation (layerRefinedProductionPrunedMemoRootTable cones focus physical returnPresent)
      (layerRefinedProductionOutputTest key histogram) =
    weightedTableObservation (layerRefinedProductionMemoRootTable cones focus physical returnPresent)
      (layerRefinedProductionOutputTest key histogram) :=
  ((layer_refined_production_pruned_memo_evaluate_exact cones focus acyclic _ _ _ []
    (layer_refined_production_empty_memo_valid cones focus _)).1 key histogram).trans
    (layer_refined_production_memo_root_equals_unmemoized cones focus physical returnPresent key histogram).symm

end ReducibleFlow.Formal

