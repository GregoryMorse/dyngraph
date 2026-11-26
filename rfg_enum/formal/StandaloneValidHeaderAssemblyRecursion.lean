module
public import StandaloneValidHeaderAssemblies

@[expose] public section

/-! ENTIRE actual functional assembly tables, not just observations, are
stable at every sufficient bound and obey their original source recursion. -/
namespace ReducibleFlow.Formal

theorem standalone_valid_header_assembly_step_congr (head : Nat) (tail : List Nat)
    (first second : List Nat → FiniteWeightedTable (List Nat))
    (same : ∀ choice ∈ standaloneValidHeaderSubsetPairs tail, first choice.snd.fst = second choice.snd.fst) :
    standaloneValidHeaderAssemblyStep head tail first = standaloneValidHeaderAssemblyStep head tail second := by
  unfold standaloneValidHeaderAssemblyStep standaloneValidHeaderAssemblyEntries
  apply congrArg (standaloneValidHeaderCounterFinish (fun a b => compare a b != .gt))
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro choice member
  rw [same choice member]

theorem standalone_valid_header_assemblies_fuel_entire_stable (fuel other : Nat) (weights : List Nat)
    (enough : weights.length ≤ fuel) (otherEnough : weights.length ≤ other) :
    standaloneValidHeaderAssembliesFuel fuel weights = standaloneValidHeaderAssembliesFuel other weights := by
  induction fuel generalizing other weights with
  | zero =>
    have empty : weights = [] := List.length_eq_zero_iff.mp (by omega)
    rw [empty, standalone_valid_header_assemblies_fuel_empty, standalone_valid_header_assemblies_fuel_empty]
  | succ fuel ih =>
    cases weights with
    | nil => rw [standalone_valid_header_assemblies_fuel_empty, standalone_valid_header_assemblies_fuel_empty]
    | cons head tail =>
      cases other with
      | zero => simp only [List.length_cons] at otherEnough; omega
      | succ other =>
        rw [standaloneValidHeaderAssembliesFuel, standaloneValidHeaderAssembliesFuel]
        apply standalone_valid_header_assembly_step_congr
        intro choice member
        have strict := standalone_valid_header_assembly_child_strict head tail choice member
        exact ih other choice.snd.fst (by omega) (by omega)

theorem standalone_valid_header_assemblies_actual_recursion (head : Nat) (tail : List Nat) :
    standaloneValidHeaderAssemblies (head :: tail) = standaloneValidHeaderAssemblyStep head tail standaloneValidHeaderAssemblies := by
  change standaloneValidHeaderAssembliesFuel ((head :: tail).length) (head :: tail) = _
  rw [List.length_cons, standaloneValidHeaderAssembliesFuel]
  apply standalone_valid_header_assembly_step_congr
  intro choice member
  have strict := standalone_valid_header_assembly_child_strict head tail choice member
  exact standalone_valid_header_assemblies_fuel_entire_stable tail.length choice.snd.fst.length choice.snd.fst
    (by simp only [List.length_cons] at strict; omega) (Nat.le_refl _)

end ReducibleFlow.Formal

