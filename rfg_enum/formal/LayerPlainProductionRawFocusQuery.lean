module
public import LayerPlainProductionCycleMemo
public import RawFocusAssemblyTables
public import LayerProductionFixedFocusQuery

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

/-- The genuine existing plain memo query equals the original restricted
assembly table for EVERY focus map, including cyclic and self-loop inputs.
There is no added acyclicity test or assumed evaluator-correctness branch. -/
theorem layer_plain_production_raw_fixed_focus_query [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (focus : C → Option C)
    (allowed : C → Bool) (ret : Option F) (key : Nat × Nat × Bool) :
    layerPlainProductionFixedFocusQuery cones focus allowed
      (frees.elements.length - bitValue ret.isSome) ret.isSome key =
      rawFocusAssemblyPlainTable cones frees focus (fun vertex => allowed vertex = true) ret key := by
  classical
  by_cases acyclic : Acyclic (fun a b => focus a = some b)
  · let forest : RootedFocusForest C := ⟨focus, acyclic⟩
    exact (layer_plain_production_fixed_focus_query cones frees forest allowed ret key).trans
      (raw_focus_assembly_plain_acyclic cones frees forest (fun vertex => allowed vertex = true) ret key).symm
  · rw [raw_focus_assembly_plain_nonacyclic_zero cones frees focus (fun vertex => allowed vertex = true) ret acyclic key]
    have zero : weightedTableLookup
        (layerPlainProductionMemoRootTable cones focus (frees.elements.length - bitValue ret.isSome) ret.isSome) key = 0 :=
      layer_plain_nonacyclic_memo_root_zero cones focus acyclic _ _ _
    unfold layerPlainProductionFixedFocusQuery layerPlainProductionMaskedRootQuery
    simp only [zero, ite_self]

end ReducibleFlow.Formal

