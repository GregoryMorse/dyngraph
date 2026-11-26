module
public import LayerRefinedProductionCycleSupport
public import LayerRefinedProductionSupportedRequests
public import LayerRefinedProductionPrunedMemoEvaluate

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

theorem layer_refined_cycle_recursive_child_observation_zero [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (parent : LayerRefinedProductionCacheData C) (first next : C) (edge : focus first = some next)
    (back : Reach (fun a b => focus a = some b) next first)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat)
    (child : LayerRefinedProductionDescendingChild cones focus ownerWidth parent)
    (older : child.val.fst.olderCones first = false) :
    layerRefinedProductionRecursiveChildObservation cones focus ownerWidth parent key histogram child = 0 := by
  unfold layerRefinedProductionRecursiveChildObservation
  have every : ∀ leaf, weightedTableObservation
      (layerRefinedProductionRecursiveTable cones focus ownerWidth child.val.fst child.property.1)
      (layerRefinedProductionOutputTest leaf histogram) = 0 := fun leaf =>
    layer_refined_cycle_recursive_table_zero cones focus ownerWidth first next edge back
      child.val.fst child.property.1 older _
  rw [funext every]
  exact layer_plain_shift_lookup_zero _ _

/-- Genuine pruned memo hits, misses and updated histories are exact on
cyclic inputs. The support proof restricts induction to actual requests;
complete histogram functions, signed scales and both OR preimages remain. -/
theorem layer_refined_cycle_pruned_memo_exact [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (first next : C) (edge : focus first = some next)
    (back : Reach (fun a b => focus a = some b) next first)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (older : cache.olderCones first = false)
    (memo : LayerRefinedProductionMemo cones focus ownerWidth)
    (memoValid : LayerRefinedProductionMemoValid cones focus ownerWidth memo) :
    LayerRefinedProductionTableExact cones focus ownerWidth cache valid
      (layerRefinedProductionPrunedMemoEvaluate cones focus ownerWidth cache valid memo).fst ∧
    LayerRefinedProductionMemoValid cones focus ownerWidth
      (layerRefinedProductionPrunedMemoEvaluate cones focus ownerWidth cache valid memo).snd := by
  have all : ∀ n current (currentValid : LayerRefinedProductionCacheValid cones focus ownerWidth current)
      currentMemo, LayerRefinedProductionMemoValid cones focus ownerWidth currentMemo →
      layerRefinedProductionCacheRemaining cones current = n → current.olderCones first = false →
    LayerRefinedProductionTableExact cones focus ownerWidth current currentValid
      (layerRefinedProductionPrunedMemoEvaluate cones focus ownerWidth current currentValid currentMemo).fst ∧
    LayerRefinedProductionMemoValid cones focus ownerWidth
      (layerRefinedProductionPrunedMemoEvaluate cones focus ownerWidth current currentValid currentMemo).snd := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro current currentValid currentMemo validMemo size absent
      rw [layerRefinedProductionPrunedMemoEvaluate]
      cases found : layerRefinedProductionMemoFind cones focus ownerWidth current currentMemo with
      | some table =>
        exact ⟨layer_refined_production_memo_find_exact cones focus ownerWidth current currentValid
          currentMemo validMemo table found, validMemo⟩
      | none =>
        dsimp only
        let query := fun (child : LayerRefinedProductionDescendingChild cones focus ownerWidth current) nextMemo =>
          layerRefinedProductionPrunedMemoEvaluate cones focus ownerWidth child.val.fst child.property.1 nextMemo
        let requests := layerRefinedProductionPrunedChildTable cones focus ownerWidth current currentValid
        have support := layer_refined_cycle_pruned_child_support cones focus ownerWidth current currentValid
          first next edge back absent
        have queryExact : ∀ entry, entry ∈ requests → ∀ nextMemo,
            LayerRefinedProductionMemoValid cones focus ownerWidth nextMemo →
            LayerRefinedProductionTableExact cones focus ownerWidth entry.fst.val.fst entry.fst.property.1
              (query entry.fst nextMemo).fst ∧
            LayerRefinedProductionMemoValid cones focus ownerWidth (query entry.fst nextMemo).snd := by
          intro entry member nextMemo nextValid
          exact ih (layerRefinedProductionCacheRemaining cones entry.fst.val.fst) (by
            have smaller := entry.fst.property.2
            omega) entry.fst.val.fst entry.fst.property.1 nextMemo nextValid rfl (support entry member)
        have processed := layer_refined_production_child_requests_exact_on_support cones focus ownerWidth current
          query requests queryExact currentMemo validMemo
        let queried := layerRefinedProductionChildRequests cones focus ownerWidth current query
          (layerRefinedProductionPrunedChildTable cones focus ownerWidth current currentValid) currentMemo
        let output := weightedTableCompact (layerRefinedProductionZeroTable cones current ++ queried.fst)
        have outputExact : LayerRefinedProductionTableExact cones focus ownerWidth current currentValid output := by
          intro key histogram
          rw [weighted_table_compact_observation, weighted_table_observation_append,
            processed.1 key histogram]
          rw [layer_refined_cycle_zero_table cones focus ownerWidth current currentValid first next edge back absent]
          change 0 + weightedTableObservation _ _ = _
          rw [Int.zero_add, layer_refined_cycle_recursive_table_zero cones focus ownerWidth first next edge back
            current currentValid absent]
          apply layer_refined_cycle_pruned_child_zero cones focus ownerWidth current currentValid first next edge back absent
          intro child childAbsent
          exact layer_refined_cycle_recursive_child_observation_zero cones focus ownerWidth current
            first next edge back key histogram child childAbsent
        exact ⟨outputExact, layer_refined_production_memo_insert_valid cones focus ownerWidth queried.snd
          processed.2 current currentValid output outputExact⟩
  exact all (layerRefinedProductionCacheRemaining cones cache) cache valid memo memoValid rfl older

theorem layer_refined_cycle_pruned_memo_zero [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (ownerWidth : Nat)
    (first next : C) (edge : focus first = some next)
    (back : Reach (fun a b => focus a = some b) next first)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache) (older : cache.olderCones first = false)
    (memo : LayerRefinedProductionMemo cones focus ownerWidth)
    (memoValid : LayerRefinedProductionMemoValid cones focus ownerWidth memo)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableObservation (layerRefinedProductionPrunedMemoEvaluate cones focus ownerWidth cache valid memo).fst
      (layerRefinedProductionOutputTest key histogram) = 0 :=
  ((layer_refined_cycle_pruned_memo_exact cones focus ownerWidth first next edge back cache valid older memo memoValid).1
    key histogram).trans
    (layer_refined_cycle_recursive_table_zero cones focus ownerWidth first next edge back cache valid older _)

theorem layer_refined_nonacyclic_pruned_memo_root_zero [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (cyclic : ¬ Acyclic (fun a b => focus a = some b))
    (physical : Nat) (returnPresent : Bool) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableObservation (layerRefinedProductionPrunedMemoRootTable cones focus physical returnPresent)
      (layerRefinedProductionOutputTest key histogram) = 0 := by
  classical
  have witness : ∃ first next, focus first = some next ∧ Reach (fun a b => focus a = some b) next first := by
    apply Classical.byContradiction
    intro absent
    exact cyclic (fun first next edge back => absent ⟨first, next, edge, back⟩)
  obtain ⟨first, next, edge, back⟩ := witness
  exact layer_refined_cycle_pruned_memo_zero cones focus _ first next edge back _
    (layer_refined_production_raw_root_valid cones focus physical returnPresent) rfl []
    (layer_refined_production_empty_memo_valid cones focus _) key histogram

end ReducibleFlow.Formal

