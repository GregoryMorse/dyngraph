module
public import LayerRefinedProductionRecursiveTable
public import CompleteFocusAssemblyTables

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

theorem layer_refined_production_physical_source_count (frees : FiniteListing F) (ret : Option F) :
    (layerRefinedProductionPhysicalSourceListing frees ret).elements.length =
      frees.elements.length - bitValue ret.isSome := by
  rw [layerRefinedProductionPhysicalSourceListing, selection_size_listing]
  exact layer_plain_physical_free_count frees ret

/-- The raw count-only root entry point evaluates every literal future
from the actual zero prefix, with the exact optional-return population. -/
theorem layer_refined_production_root_literal_evaluation [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableObservation
      (layerRefinedProductionRootTable cones forest.val
        (frees.elements.length - bitValue ret.isSome) ret.isSome)
      (layerRefinedProductionOutputTest key histogram) =
    layerFutureRefinedEvaluation cones frees (layerEmptyPrefixPlan forest ret) (layerZeroTrackedValues F)
      key histogram := by
  have actual := layer_refined_production_actual_root_table cones frees
    (layerEmptyPrefixPlan forest ret) rfl key histogram
  change weightedTableObservation
    (layerRefinedProductionRootTable cones forest.val
      (layerRefinedProductionPhysicalSourceListing frees ret).elements.length ret.isSome)
    (layerRefinedProductionOutputTest key histogram) = _ at actual
  rw [layer_refined_production_physical_source_count, layer_refined_relative_evaluation_spec] at actual
  have zeroShots : layerTrackedReturnIndegree frees (layerZeroTrackedValues F) = 0 :=
    sum_map_zero_weights frees.elements
  rw [zeroShots] at actual
  have normalized : layerRelativeRefinedValue (layerZeroTrackedValues F) = layerZeroTrackedValues F := rfl
  simpa only [layerRefinedRelativeQuery, Nat.zero_add, Prod.eta, normalized] using actual

theorem layer_refined_production_root_fixed_focus_full_table [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableObservation
      (layerRefinedProductionRootTable cones forest.val
        (frees.elements.length - bitValue ret.isSome) ret.isSome)
      (layerRefinedProductionOutputTest key histogram) =
      fixedFocusAssemblyFullRefinedTable cones frees forest allowed ret key histogram :=
  (layer_refined_production_root_literal_evaluation cones frees forest ret key histogram).trans
    (layer_empty_future_full_refined_evaluation_assembly_table cones frees forest allowed ret portals key histogram)

theorem layer_refined_production_root_fixed_focus_physical_table [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableObservation
      (layerRefinedProductionRootTable cones forest.val
        (frees.elements.length - bitValue ret.isSome) ret.isSome)
      (layerRefinedProductionOutputTest key (fun tag => histogram tag + levelReturnHistogram ret tag)) =
      fixedFocusAssemblyPhysicalRefinedTable cones frees forest allowed ret key histogram :=
  (layer_refined_production_root_literal_evaluation cones frees forest ret key _).trans
    (layer_empty_future_physical_refined_evaluation_assembly_table cones frees forest allowed ret portals key histogram)

/-- The executable recursive root table replaces every focus fiber in
the actual assembly sum, preserving portal and full labeled exit masks. -/
theorem layer_refined_production_root_all_focus_physical_table [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (up : C → Prop)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    ((forestListing cones).elements.map (fun forest =>
      if (∀ c, ¬ allowed c → ∃ a, forest.val a = some c) then
        if (fun c => forest.val c = none) = up then
          weightedTableObservation
            (layerRefinedProductionRootTable cones forest.val
              (frees.elements.length - bitValue ret.isSome) ret.isSome)
            (layerRefinedProductionOutputTest key (fun tag => histogram tag + levelReturnHistogram ret tag))
        else 0
      else 0)).sum =
    levelAssemblyExitMaskedTable cones frees allowed ret up
      (levelPhysicalRefinedDataWeight cones frees ret key histogram) := by
  refine Eq.trans ?_ (level_future_physical_refined_root_table_exact cones frees allowed ret up key histogram)
  unfold levelFuturePhysicalRefinedRootTable
  apply congrArg List.sum
  apply List.map_congr_left
  intro forest _
  by_cases portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c
  · rw [ite_eq_left portals, ite_eq_left portals]
    by_cases exits : (fun c => forest.val c = none) = up
    · rw [ite_eq_left exits, ite_eq_left exits]
      exact layer_refined_production_root_literal_evaluation cones frees forest ret key _
    · rw [ite_eq_right exits, ite_eq_right exits]
  · rw [ite_eq_right portals, ite_eq_right portals]

end ReducibleFlow.Formal

