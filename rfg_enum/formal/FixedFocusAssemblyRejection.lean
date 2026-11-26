module
public import CompleteFutureAssemblyTables

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v
variable {C : Type u} {F : Type v}

theorem fixed_focus_assembly_portals (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (assembly : FixedFocusLevelAssembly forest allowed ret) :
    ∀ vertex, ¬ allowed vertex → ∃ child, forest.val child = some vertex := by
  have portals := assembly.val.property.2.2.2.1
  rw [assembly.property] at portals
  exact portals

/-- An incompatible exit-allowed mask makes the entire independently
specified fixed-focus assembly family empty, for every key and weight. -/
theorem fixed_focus_assembly_listing_empty (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (rejected : ¬ ∀ vertex, ¬ allowed vertex → ∃ child, forest.val child = some vertex) :
    (fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements = [] :=
  List.eq_nil_iff_forall_not_mem.mpr
    (fun assembly _ => rejected (fixed_focus_assembly_portals forest allowed ret assembly))

theorem fixed_focus_assembly_plain_table_rejected (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (rejected : ¬ ∀ vertex, ¬ allowed vertex → ∃ child, forest.val child = some vertex)
    (key : Nat × Nat × Bool) : fixedFocusAssemblyPlainTable cones frees forest allowed ret key = 0 := by
  unfold fixedFocusAssemblyPlainTable
  rw [fixed_focus_assembly_listing_empty cones frees forest allowed ret rejected]
  rfl

theorem fixed_focus_assembly_full_refined_table_rejected (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (rejected : ¬ ∀ vertex, ¬ allowed vertex → ∃ child, forest.val child = some vertex)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    fixedFocusAssemblyFullRefinedTable cones frees forest allowed ret key histogram = 0 := by
  unfold fixedFocusAssemblyFullRefinedTable
  rw [fixed_focus_assembly_listing_empty cones frees forest allowed ret rejected]
  rfl

theorem fixed_focus_assembly_physical_refined_table_rejected (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (rejected : ¬ ∀ vertex, ¬ allowed vertex → ∃ child, forest.val child = some vertex)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    fixedFocusAssemblyPhysicalRefinedTable cones frees forest allowed ret key histogram = 0 := by
  unfold fixedFocusAssemblyPhysicalRefinedTable
  rw [fixed_focus_assembly_listing_empty cones frees forest allowed ret rejected]
  rfl

end ReducibleFlow.Formal

