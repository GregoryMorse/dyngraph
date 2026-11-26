module
public import CompleteFutureAssemblyTables

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v
variable {C : Type u} {F : Type v}

/-- The original assembly family restricted to an arbitrary input map.
Unlike RootedFocusForest, its input type does not assume acyclicity. -/
abbrev RawFocusLevelAssembly (focus : C → Option C) (allowed : C → Prop) (ret : Option F) :=
  {assembly : LevelAssembly C F allowed ret // assembly.val.focus = focus}

noncomputable def rawFocusLevelAssemblyListing (cones : FiniteListing C) (frees : FiniteListing F)
    (focus : C → Option C) (allowed : C → Prop) (ret : Option F) :
    FiniteListing (RawFocusLevelAssembly focus allowed ret) :=
  subtypeListing (levelAssemblyListing cones frees allowed ret) (fun assembly => assembly.val.focus = focus)

noncomputable def rawFocusAssemblyPlainTable (cones : FiniteListing C) (frees : FiniteListing F)
    (focus : C → Option C) (allowed : C → Prop) (ret : Option F) (key : Nat × Nat × Bool) : Int := by
  classical
  exact ((rawFocusLevelAssemblyListing cones frees focus allowed ret).elements.map (fun assembly =>
    if levelAssemblyPlainKey cones frees assembly.val.val ret = key then
      (levelPlainTerminalWeight frees assembly.val.val ret : Int) else 0)).sum

noncomputable def rawFocusAssemblyFullRefinedTable (cones : FiniteListing C) (frees : FiniteListing F)
    (focus : C → Option C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : Int := by
  classical
  exact ((rawFocusLevelAssemblyListing cones frees focus allowed ret).elements.map (fun assembly =>
    if levelAssemblyPlainKey cones frees assembly.val.val ret = key then
      levelAssemblyFullRefinedWeight cones frees assembly.val.val ret histogram else 0)).sum

theorem raw_focus_assembly_plain_acyclic (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (key : Nat × Nat × Bool) :
    rawFocusAssemblyPlainTable cones frees forest.val allowed ret key =
      fixedFocusAssemblyPlainTable cones frees forest allowed ret key := rfl

theorem raw_focus_assembly_full_refined_acyclic (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    rawFocusAssemblyFullRefinedTable cones frees forest.val allowed ret key histogram =
      fixedFocusAssemblyFullRefinedTable cones frees forest allowed ret key histogram := rfl

/-- Cyclic input excludes every literal assembly by the ORIGINAL
acyclicity clause; emptiness is not a guard or an evaluator assumption. -/
theorem raw_focus_assembly_nonacyclic_empty (cones : FiniteListing C) (frees : FiniteListing F)
    (focus : C → Option C) (allowed : C → Prop) (ret : Option F)
    (cyclic : ¬ Acyclic (fun a b => focus a = some b)) :
    (rawFocusLevelAssemblyListing cones frees focus allowed ret).elements = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro assembly _
  apply cyclic
  have acyclic := assembly.val.property.1
  change Acyclic (fun a b => assembly.val.val.focus a = some b) at acyclic
  rw [assembly.property] at acyclic
  exact acyclic

theorem raw_focus_assembly_plain_nonacyclic_zero (cones : FiniteListing C) (frees : FiniteListing F)
    (focus : C → Option C) (allowed : C → Prop) (ret : Option F)
    (cyclic : ¬ Acyclic (fun a b => focus a = some b)) (key : Nat × Nat × Bool) :
    rawFocusAssemblyPlainTable cones frees focus allowed ret key = 0 := by
  unfold rawFocusAssemblyPlainTable
  rw [raw_focus_assembly_nonacyclic_empty cones frees focus allowed ret cyclic]
  rfl

theorem raw_focus_assembly_full_refined_nonacyclic_zero (cones : FiniteListing C) (frees : FiniteListing F)
    (focus : C → Option C) (allowed : C → Prop) (ret : Option F)
    (cyclic : ¬ Acyclic (fun a b => focus a = some b))
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    rawFocusAssemblyFullRefinedTable cones frees focus allowed ret key histogram = 0 := by
  unfold rawFocusAssemblyFullRefinedTable
  rw [raw_focus_assembly_nonacyclic_empty cones frees focus allowed ret cyclic]
  rfl

end ReducibleFlow.Formal

