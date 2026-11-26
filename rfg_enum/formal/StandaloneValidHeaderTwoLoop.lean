module
public import StandaloneValidHeaderTwoAssemblyDomain
public import StandaloneValidHeaderSomeLoop
public import StandaloneValidHeaderTerminalNativeCounts

@[expose] public section

/-! Actual two-root terminal.values initialization and ordered signed
scalar += assembly loop. Its literal min/max key is converted by the
proved ORIGINAL two-header symmetry, without swapping terminal roles. -/
namespace ReducibleFlow.Formal

theorem standalone_valid_header_two_count_minmax (a b : Nat) (ordinary : List Nat) :
    listTwoHeaderMass (min a b) (max a b) ordinary = listTwoHeaderMass a b ordinary := by
  by_cases order : a ≤ b
  · rw [Nat.min_eq_left order, Nat.max_eq_right order]
  · have reversed : b ≤ a := by omega
    rw [Nat.min_eq_right reversed, Nat.max_eq_left reversed]
    exact list_two_header_mass_swap b a ordinary

def standaloneValidHeaderTwoRows (ordinary : List Nat) (child : Nat → Nat → List Nat → Int) :
    FiniteWeightedTable (Nat × Nat × List Nat) → Int → Int
  | [], total => total
  | entry :: rows, total =>
    if entry.fst.snd.snd.length = ordinary.length then standaloneValidHeaderTwoRows ordinary child rows total
    else standaloneValidHeaderTwoRows ordinary child rows
      (total + standaloneValidHeaderSomeSign ((ordinary.length + 2) - (entry.fst.snd.snd.length + 2)) *
        entry.snd * child entry.fst.fst entry.fst.snd.fst entry.fst.snd.snd)

theorem standalone_valid_header_two_rows_whole (ordinary : List Nat) (child : Nat → Nat → List Nat → Int)
    (rows : FiniteWeightedTable (Nat × Nat × List Nat)) (total : Int) :
    standaloneValidHeaderTwoRows ordinary child rows total = total + weightedTableObservation rows (fun key =>
      if key.snd.snd.length = ordinary.length then 0 else
        standaloneValidHeaderSomeSign ((ordinary.length + 2) - (key.snd.snd.length + 2)) * child key.fst key.snd.fst key.snd.snd) := by
  induction rows generalizing total with
  | nil => simp only [standaloneValidHeaderTwoRows, weightedTableObservation, List.map_nil, List.sum_nil, Int.add_zero]
  | cons entry rows ih =>
    by_cases full : entry.fst.snd.snd.length = ordinary.length
    · simp only [standaloneValidHeaderTwoRows, full, ite_true, ih, weightedTableObservation,
        List.map_cons, List.sum_cons, Int.mul_zero, Int.zero_add]
    · simp only [standaloneValidHeaderTwoRows, full, ite_false, ih, weightedTableObservation,
        List.map_cons, List.sum_cons, Int.mul_assoc, Int.mul_left_comm, Int.add_assoc]

def standaloneValidHeaderTwoStep (a b : Nat) (ordinary : List Nat) (child : Nat → Nat → List Nat → Int) : Int :=
  standaloneValidHeaderTwoRows ordinary child (standaloneValidHeaderTwoAssemblies a b ordinary)
    ((standaloneValidHeaderTerminal a b ordinary).map Prod.snd).sum

theorem standalone_valid_header_two_step_count (a b : Nat) (ordinary : List Nat)
    (child : Nat → Nat → List Nat → Int)
    (models : ∀ entry ∈ standaloneValidHeaderTwoAssemblies a b ordinary,
      entry.fst.snd.snd.length ≠ ordinary.length →
        child entry.fst.fst entry.fst.snd.fst entry.fst.snd.snd =
          (listTwoHeaderMass entry.fst.fst entry.fst.snd.fst entry.fst.snd.snd : Int)) :
    standaloneValidHeaderTwoStep a b ordinary child = (listTwoHeaderMass a b ordinary : Int) := by
  rw [standaloneValidHeaderTwoStep, standalone_valid_header_two_rows_whole,
    standalone_valid_header_terminal_native_values_total]
  have values : weightedTableObservation (standaloneValidHeaderTwoAssemblies a b ordinary) (fun key =>
      if key.snd.snd.length = ordinary.length then 0 else
        standaloneValidHeaderSomeSign ((ordinary.length + 2) - (key.snd.snd.length + 2)) * child key.fst key.snd.fst key.snd.snd) =
      weightedTableObservation (standaloneValidHeaderTwoAssemblies a b ordinary) (fun key =>
        inverseTwoProtectedAssemblyValue (2 + ordinary.length) key.fst key.snd.fst key.snd.snd) := by
    unfold weightedTableObservation
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry member
    dsimp only
    unfold inverseTwoProtectedAssemblyValue
    simp only [Nat.add_left_cancel_iff]
    by_cases full : entry.fst.snd.snd.length = ordinary.length
    · simp only [full, ite_true]
    · rw [ite_eq_right full, ite_eq_right full, models entry member full,
        standalone_valid_header_some_sign_exact, Nat.add_comm ordinary.length 2,
        Nat.add_comm entry.fst.snd.snd.length 2]
  rw [values, standalone_valid_header_two_assemblies_whole_count]
  have normalized : (fun first second word => inverseTwoProtectedAssemblyValue (2 + ordinary.length)
      (min first second) (max first second) word) = inverseTwoProtectedAssemblyValue (2 + ordinary.length) := by
    funext first second word
    unfold inverseTwoProtectedAssemblyValue
    rw [standalone_valid_header_two_count_minmax]
  rw [normalized]
  have recurrence := two_header_compact_signed_assembly_recurrence a b ordinary
  rw [executable_two_protected_mass_assemblies_exact] at recurrence
  exact recurrence.symm

end ReducibleFlow.Formal

