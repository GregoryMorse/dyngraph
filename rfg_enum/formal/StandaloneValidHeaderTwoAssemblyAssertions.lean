module
public import TwoProtectedFullSizeBoundary
public import StandaloneValidHeaderAssemblyAssertions

@[expose] public section

/-! Exact written two-root full-size assertion and proper row size.
The literal min/max key is retained; it is not a marked-role swap in
the terminal distribution. -/
namespace ReducibleFlow.Formal
open Classical

theorem standalone_valid_header_two_assembly_row_size_bound (a b : Nat) (ordinary : List Nat)
    (entry : (Nat × Nat × List Nat) × Int) (member : entry ∈ standaloneValidHeaderTwoAssemblies a b ordinary) :
    entry.fst.snd.snd.length ≤ ordinary.length := by
  apply Classical.byContradiction
  intro large
  have coefficient := standalone_valid_header_unique_row_coefficient (standaloneValidHeaderTwoAssemblies a b ordinary)
    (standalone_valid_header_two_assemblies_unique a b ordinary) entry member
  rw [standalone_valid_header_two_assemblies_every_key] at coefficient
  have bounded := list_two_protected_assembly_value_bounded a b ordinary
    (fun first second word => if (min first second, max first second, word) = entry.fst then 1 else 0)
    (fun _ _ _ => 0) (by
      intro first second word size
      have different : (min first second, max first second, word) ≠ entry.fst := by
        intro same
        have length := congrArg (fun key : Nat × Nat × List Nat => key.snd.snd.length) same
        change word.length = entry.fst.snd.snd.length at length
        rw [length] at size
        exact large size
      exact ite_eq_right different)
  rw [bounded] at coefficient
  have zero : listTwoProtectedMassAssemblySum a b ordinary (fun _ _ _ => 0) = 0 := by
    simp only [listTwoProtectedMassAssemblySum, twoProtectedMassAssemblySum, Int.mul_zero, sum_map_zero_integer]
  rw [zero] at coefficient
  exact standalone_valid_header_two_assemblies_nonzero a b ordinary entry member coefficient.symm

theorem standalone_valid_header_two_assembly_full_size_getter (a b : Nat) (ordinary : List Nat)
    (key : Nat × Nat × List Nat) (full : key.snd.snd.length = ordinary.length) :
    weightedTableLookup (standaloneValidHeaderTwoAssemblies a b ordinary) key =
      if (min a b, max a b, sortedMassList ordinary) = key then 1 else 0 := by
  have masked : (fun first second word => if (min first second, max first second, word) = key then (1 : Int) else 0) =
      (fun first second word => if word.length = ordinary.length then
        (if (min first second, max first second, word) = key then 1 else 0) else 0) := by
    funext first second word
    by_cases same : (min first second, max first second, word) = key
    · have length := congrArg (fun state : Nat × Nat × List Nat => state.snd.snd.length) same
      change word.length = key.snd.snd.length at length
      rw [full] at length
      simp only [same, length, ite_true]
    · simp only [same, ite_false, ite_self]
  rw [standalone_valid_header_two_assemblies_every_key, masked, list_two_protected_original_full_size_stratum]

theorem standalone_valid_header_two_full_size_assertion (a b : Nat) (ordinary : List Nat)
    (orderedRoots : a ≤ b) (ordered : sortedMassList ordinary = ordinary)
    (entry : (Nat × Nat × List Nat) × Int) (member : entry ∈ standaloneValidHeaderTwoAssemblies a b ordinary)
    (full : entry.fst.snd.snd.length = ordinary.length) : entry.fst = (a, b, ordinary) ∧ entry.snd = 1 := by
  have coefficient := standalone_valid_header_unique_row_coefficient (standaloneValidHeaderTwoAssemblies a b ordinary)
    (standalone_valid_header_two_assemblies_unique a b ordinary) entry member
  rw [standalone_valid_header_two_assembly_full_size_getter a b ordinary entry.fst full] at coefficient
  by_cases same : (min a b, max a b, sortedMassList ordinary) = entry.fst
  · rw [ite_eq_left same] at coefficient
    have state : entry.fst = (a, b, ordinary) := by
      rw [← same, Nat.min_eq_left orderedRoots, Nat.max_eq_right orderedRoots, ordered]
    exact ⟨state, coefficient.symm⟩
  · rw [ite_eq_right same] at coefficient
    exact False.elim (standalone_valid_header_two_assemblies_nonzero a b ordinary entry member coefficient.symm)

theorem standalone_valid_header_two_proper_child_strict (a b : Nat) (ordinary : List Nat)
    (entry : (Nat × Nat × List Nat) × Int) (member : entry ∈ standaloneValidHeaderTwoAssemblies a b ordinary)
    (proper : entry.fst.snd.snd.length ≠ ordinary.length) : entry.fst.snd.snd.length < ordinary.length := by
  have bound := standalone_valid_header_two_assembly_row_size_bound a b ordinary entry member
  omega

end ReducibleFlow.Formal

