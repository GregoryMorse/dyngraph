module
public import LayerRefinedProductionPrunedMemoEvaluate

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

theorem layer_refined_production_actual_pruned_memo_table [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (occupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan value))
    (memo : LayerRefinedProductionMemo cones plan.focus ownerWidth)
    (memoValid : LayerRefinedProductionMemoValid cones plan.focus ownerWidth memo)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableObservation (layerRefinedProductionPrunedMemoEvaluate cones plan.focus ownerWidth cache valid memo).fst
      (layerRefinedProductionOutputTest key histogram) =
      layerRefinedRelativeEvaluation cones frees plan value key histogram :=
  ((layer_refined_production_pruned_memo_evaluate_exact cones plan.focus plan.acyclic ownerWidth cache valid
    memo memoValid).1 key histogram).trans
    (layer_refined_production_actual_recursive_table cones frees plan value idle returns ownerWidth cache valid
      rep occupied key histogram)

theorem layer_refined_production_pruned_memo_root_literal_evaluation [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableObservation
      (layerRefinedProductionPrunedMemoRootTable cones forest.val
        (frees.elements.length - bitValue ret.isSome) ret.isSome)
      (layerRefinedProductionOutputTest key histogram) =
    layerFutureRefinedEvaluation cones frees (layerEmptyPrefixPlan forest ret) (layerZeroTrackedValues F)
      key histogram :=
  (layer_refined_production_pruned_memo_root_equals_unpruned cones forest.val forest.property _ _ key histogram).trans
    (layer_refined_production_memo_root_literal_evaluation cones frees forest ret key histogram)

theorem layer_refined_production_pruned_memo_root_fixed_focus_full_table [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableObservation
      (layerRefinedProductionPrunedMemoRootTable cones forest.val
        (frees.elements.length - bitValue ret.isSome) ret.isSome)
      (layerRefinedProductionOutputTest key histogram) =
      fixedFocusAssemblyFullRefinedTable cones frees forest allowed ret key histogram :=
  (layer_refined_production_pruned_memo_root_equals_unpruned cones forest.val forest.property _ _ key histogram).trans
    (layer_refined_production_memo_root_fixed_focus_full_table cones frees forest allowed ret portals key histogram)

theorem layer_refined_production_pruned_memo_root_fixed_focus_physical_table [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableObservation
      (layerRefinedProductionPrunedMemoRootTable cones forest.val
        (frees.elements.length - bitValue ret.isSome) ret.isSome)
      (layerRefinedProductionOutputTest key (fun tag => histogram tag + levelReturnHistogram ret tag)) =
      fixedFocusAssemblyPhysicalRefinedTable cones frees forest allowed ret key histogram :=
  (layer_refined_production_pruned_memo_root_equals_unpruned cones forest.val forest.property _ _ key _).trans
    (layer_refined_production_memo_root_fixed_focus_physical_table cones frees forest allowed ret portals key histogram)

open Classical

theorem layer_refined_production_pruned_memo_root_all_focus_physical_table [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (up : C → Prop)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    ((forestListing cones).elements.map (fun forest =>
      if (∀ c, ¬ allowed c → ∃ a, forest.val a = some c) then
        if (fun c => forest.val c = none) = up then
          weightedTableObservation
            (layerRefinedProductionPrunedMemoRootTable cones forest.val
              (frees.elements.length - bitValue ret.isSome) ret.isSome)
            (layerRefinedProductionOutputTest key (fun tag => histogram tag + levelReturnHistogram ret tag))
        else 0
      else 0)).sum =
    levelAssemblyExitMaskedTable cones frees allowed ret up
      (levelPhysicalRefinedDataWeight cones frees ret key histogram) := by
  refine Eq.trans ?_ (layer_refined_production_memo_root_all_focus_physical_table cones frees allowed ret up key histogram)
  apply congrArg List.sum
  apply List.map_congr_left
  intro forest _
  by_cases portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c
  · rw [ite_eq_left portals, ite_eq_left portals]
    by_cases exits : (fun c => forest.val c = none) = up
    · rw [ite_eq_left exits, ite_eq_left exits]
      exact layer_refined_production_pruned_memo_root_equals_unpruned cones forest.val forest.property _ _ key _
    · rw [ite_eq_right exits, ite_eq_right exits]
  · rw [ite_eq_right portals, ite_eq_right portals]

end ReducibleFlow.Formal

