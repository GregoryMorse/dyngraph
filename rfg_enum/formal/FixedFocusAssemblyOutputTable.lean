module
public import CompleteFutureAssemblyTables
public import FiniteWeightedTableBind

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v
variable {C : Type u} {F : Type v}

abbrev LevelAssemblyFullOutputKey := (Nat × Nat × Bool) × ((Nat × Bool) → Nat)

open Classical

/-- Independent complete output table: every actual assembly and every
legal escape-bit assignment emits its literal full key once. This is a
mathematical family specification, not a runtime evaluator. -/
noncomputable def fixedFocusAssemblyFullOutputTable (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :
    FiniteWeightedTable LevelAssemblyFullOutputKey :=
  weightedTableBind
    ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map (fun assembly => (assembly, 1)))
    (fun assembly => (levelFreeEscapeBitsListing cones frees assembly.val.val ret).elements.map (fun escape =>
      ((levelAssemblyPlainKey cones frees assembly.val.val ret,
        levelAssemblyFullHistogram cones frees assembly.val.val ret escape), 1)))

theorem fixed_focus_assembly_full_output_observation (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (observe : LevelAssemblyFullOutputKey → Int) :
    weightedTableObservation (fixedFocusAssemblyFullOutputTable cones frees forest allowed ret) observe =
      ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map (fun assembly =>
        ((levelFreeEscapeBitsListing cones frees assembly.val.val ret).elements.map (fun escape =>
          observe (levelAssemblyPlainKey cones frees assembly.val.val ret,
            levelAssemblyFullHistogram cones frees assembly.val.val ret escape))).sum)).sum := by
  unfold fixedFocusAssemblyFullOutputTable
  rw [weighted_table_bind_observation]
  simp only [weightedTableObservation, List.map_map, Function.comp_def, Int.one_mul]

theorem fixed_focus_assembly_full_output_lookup (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableLookup (fixedFocusAssemblyFullOutputTable cones frees forest allowed ret) (key, histogram) =
      fixedFocusAssemblyFullRefinedTable cones frees forest allowed ret key histogram := by
  unfold weightedTableLookup
  rw [fixed_focus_assembly_full_output_observation]
  unfold fixedFocusAssemblyFullRefinedTable fixedFocusAssemblyFullRefinedWeight
  apply congrArg List.sum
  apply List.map_congr_left
  intro assembly _
  by_cases same : levelAssemblyPlainKey cones frees assembly.val.val ret = key
  · simp only [Prod.mk.injEq, same, true_and, ite_true, levelAssemblyFullRefinedWeight]
  · simp only [Prod.mk.injEq, same, false_and, ite_false]
    exact sum_map_zero_integer _

/-- Forgetting the entire full histogram counts actual legal escape
assignments; their exact cardinality is the original factor 2^h. -/
theorem fixed_focus_assembly_full_output_plain_marginal (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (key : Nat × Nat × Bool) :
    weightedTableObservation (fixedFocusAssemblyFullOutputTable cones frees forest allowed ret)
      (fun output => if output.fst = key then 1 else 0) =
      fixedFocusAssemblyPlainTable cones frees forest allowed ret key := by
  rw [fixed_focus_assembly_full_output_observation]
  unfold fixedFocusAssemblyPlainTable fixedFocusAssemblyPlainWeight
  apply congrArg List.sum
  apply List.map_congr_left
  intro assembly _
  by_cases same : levelAssemblyPlainKey cones frees assembly.val.val ret = key
  · simp only [same, ite_true]
    have ones := sum_map_nat_cast (levelFreeEscapeBitsListing cones frees assembly.val.val ret).elements (fun _ => 1)
    rw [sum_map_constant, Nat.mul_one] at ones
    have counted := level_plain_terminal_escape_count cones frees assembly.val.val ret
    rw [cardinality_from_listing] at counted
    exact ones.trans (congrArg (fun count : Nat => (count : Int)) counted)
  · simp only [same, ite_false]
    exact sum_map_zero_integer _

end ReducibleFlow.Formal

