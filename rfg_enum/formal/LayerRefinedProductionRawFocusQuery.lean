module
public import LayerRefinedProductionCycleMemo
public import RawFocusAssemblyPhysicalTable
public import LayerProductionFixedFocusQuery

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

theorem layer_refined_production_nonacyclic_full_query_zero [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (cyclic : ¬ Acyclic (fun a b => focus a = some b))
    (physical : Nat) (returnPresent : Bool) (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    layerRefinedProductionPrunedMemoRootQuery cones focus physical returnPresent key histogram = 0 :=
  (layer_refined_production_encoded_root_query cones focus physical returnPresent key histogram).trans
    (layer_refined_nonacyclic_pruned_memo_root_zero cones focus cyclic physical returnPresent key _)

theorem layer_refined_production_nonacyclic_physical_query_zero [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (cyclic : ¬ Acyclic (fun a b => focus a = some b))
    (physical : Nat) (returnPresent : Bool) (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    layerRefinedProductionPrunedMemoRootPhysicalQuery cones focus physical returnPresent key histogram = 0 :=
  layer_refined_production_nonacyclic_full_query_zero cones focus cyclic physical returnPresent key _

/-- Complete original full-refined table correctness for EVERY input
map. Cyclic input is zero in the genuine pruned memo engine itself. -/
theorem layer_refined_production_raw_fixed_focus_full_query [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (focus : C → Option C)
    (allowed : C → Bool) (ret : Option F) (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    layerRefinedProductionFixedFocusFullQuery cones focus allowed
      (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram =
      rawFocusAssemblyFullRefinedTable cones frees focus (fun vertex => allowed vertex = true) ret key
        (layerRefinedProductionClassHistogram histogram) := by
  classical
  by_cases acyclic : Acyclic (fun a b => focus a = some b)
  · let forest : RootedFocusForest C := ⟨focus, acyclic⟩
    exact (layer_refined_production_fixed_focus_full_query cones frees forest allowed ret key histogram).trans
      (raw_focus_assembly_full_refined_acyclic cones frees forest (fun vertex => allowed vertex = true) ret key _).symm
  · rw [raw_focus_assembly_full_refined_nonacyclic_zero cones frees focus (fun vertex => allowed vertex = true)
      ret acyclic key _]
    unfold layerRefinedProductionFixedFocusFullQuery
    simp only [layer_refined_production_nonacyclic_full_query_zero cones focus acyclic, ite_self]

theorem layer_refined_production_raw_fixed_focus_physical_query [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (focus : C → Option C)
    (allowed : C → Bool) (ret : Option F) (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    layerRefinedProductionFixedFocusPhysicalQuery cones focus allowed
      (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram =
      rawFocusAssemblyPhysicalRefinedTable cones frees focus (fun vertex => allowed vertex = true) ret key
        (layerRefinedProductionClassHistogram histogram) := by
  classical
  by_cases acyclic : Acyclic (fun a b => focus a = some b)
  · let forest : RootedFocusForest C := ⟨focus, acyclic⟩
    exact (layer_refined_production_fixed_focus_physical_query cones frees forest allowed ret key histogram).trans
      (raw_focus_assembly_physical_refined_acyclic cones frees forest (fun vertex => allowed vertex = true) ret key _).symm
  · rw [raw_focus_assembly_physical_refined_nonacyclic_zero cones frees focus (fun vertex => allowed vertex = true)
      ret acyclic key _]
    unfold layerRefinedProductionFixedFocusPhysicalQuery layerRefinedProductionMaskedRootQuery
    simp only [layer_refined_production_nonacyclic_physical_query_zero cones focus acyclic, ite_self]

end ReducibleFlow.Formal

