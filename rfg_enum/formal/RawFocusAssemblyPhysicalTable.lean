module
public import RawFocusAssemblyTables

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v
variable {C : Type u} {F : Type v}

noncomputable def rawFocusAssemblyPhysicalRefinedTable (cones : FiniteListing C) (frees : FiniteListing F)
    (focus : C → Option C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : Int := by
  classical
  exact ((rawFocusLevelAssemblyListing cones frees focus allowed ret).elements.map (fun assembly =>
    if levelAssemblyPlainKey cones frees assembly.val.val ret = key then
      levelAssemblyPhysicalRefinedWeight cones frees assembly.val.val ret histogram else 0)).sum

theorem raw_focus_assembly_physical_refined_acyclic (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    rawFocusAssemblyPhysicalRefinedTable cones frees forest.val allowed ret key histogram =
      fixedFocusAssemblyPhysicalRefinedTable cones frees forest allowed ret key histogram := rfl

theorem raw_focus_assembly_physical_refined_nonacyclic_zero (cones : FiniteListing C) (frees : FiniteListing F)
    (focus : C → Option C) (allowed : C → Prop) (ret : Option F)
    (cyclic : ¬ Acyclic (fun a b => focus a = some b))
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    rawFocusAssemblyPhysicalRefinedTable cones frees focus allowed ret key histogram = 0 := by
  unfold rawFocusAssemblyPhysicalRefinedTable
  rw [raw_focus_assembly_nonacyclic_empty cones frees focus allowed ret cyclic]
  rfl

end ReducibleFlow.Formal

