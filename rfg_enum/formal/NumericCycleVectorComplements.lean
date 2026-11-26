module
public import EquivariantRootedExitNumericVectorFormula
public import ExponentialFactorials

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem binomial_complement (n k : Nat) (bounded : k ≤ n) : Binomial n (n - k) = Binomial n k := by
  have first := binomial_factorial_identity n k bounded
  have second := binomial_factorial_identity n (n - k) (Nat.sub_le n k)
  have twice : n - (n - k) = k := by omega
  rw [twice] at second
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (factorial_positive k) (factorial_positive (n - k)))
  calc
    Binomial n (n - k) * (Factorial k * Factorial (n - k)) =
        Binomial n (n - k) * Factorial (n - k) * Factorial k := by
          rw [Nat.mul_comm (Factorial k) (Factorial (n - k)), ← Nat.mul_assoc]
    _ = Factorial n := second
    _ = Binomial n k * (Factorial k * Factorial (n - k)) :=
      first.symm.trans (Nat.mul_assoc _ _ _)

def numericCycleComplementVector (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    NumericCycleSelectionVector profile := fun length =>
  ⟨profile.multiplicity length.val - (selected length).val, by
    have bound := Nat.sub_le (profile.multiplicity length.val) (selected length).val
    omega⟩

theorem numeric_cycle_complement_vector_roundtrip (profile : NumericCycleProfile)
    (selected : NumericCycleSelectionVector profile) :
    numericCycleComplementVector profile (numericCycleComplementVector profile selected) = selected := by
  funext length
  apply Fin.ext
  have bounded := numeric_cycle_selection_bound profile selected length
  change profile.multiplicity length.val - (profile.multiplicity length.val - (selected length).val) = (selected length).val
  omega

def numericCycleComplementVectorLabels (profile : NumericCycleProfile) :
    LabelIso (NumericCycleSelectionVector profile) (NumericCycleSelectionVector profile) :=
  ⟨numericCycleComplementVector profile, numericCycleComplementVector profile,
    numeric_cycle_complement_vector_roundtrip profile, numeric_cycle_complement_vector_roundtrip profile⟩

theorem numeric_cycle_complement_selected_profile (profile : NumericCycleProfile)
    (selected : NumericCycleSelectionVector profile) :
    (numericCycleSelectedProfile profile (numericCycleComplementVector profile selected)).multiplicity =
      (numericCycleRemainderProfile profile selected).multiplicity := by
  funext length
  by_cases within : length ≤ profile.bound
  · let index : Fin (profile.bound + 1) := ⟨length, by omega⟩
    exact (numeric_selected_profile_multiplicity_at profile (numericCycleComplementVector profile selected) index).trans
      (numeric_remainder_profile_multiplicity_at profile selected index).symm
  · have above : profile.bound < length := by omega
    exact ((numericCycleSelectedProfile profile (numericCycleComplementVector profile selected)).outside length above).trans
      ((numericCycleRemainderProfile profile selected).outside length above).symm

theorem numeric_cycle_complement_remainder_profile (profile : NumericCycleProfile)
    (selected : NumericCycleSelectionVector profile) :
    (numericCycleRemainderProfile profile (numericCycleComplementVector profile selected)).multiplicity =
      (numericCycleSelectedProfile profile selected).multiplicity := by
  have same := numeric_cycle_complement_selected_profile profile (numericCycleComplementVector profile selected)
  rw [numeric_cycle_complement_vector_roundtrip] at same
  exact same.symm

theorem numeric_cycle_complement_binomial (profile : NumericCycleProfile)
    (selected : NumericCycleSelectionVector profile) :
    numericCycleSelectionBinomial profile (numericCycleComplementVector profile selected) =
      numericCycleSelectionBinomial profile selected := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro length _
  exact congrArg (fun n : Nat => (n : Int))
    (binomial_complement (profile.multiplicity length.val) (selected length).val
      (numeric_cycle_selection_bound profile selected length))

theorem numeric_rooted_exit_fixed_root_vector_formula (profile : NumericCycleProfile) :
    numericRootedExitFixedCount profile =
      (numericFixedHeaderTable (numericRootPoolProfile profile) : Int) +
        ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
          numericCycleSelectionBinomial profile selected *
            numericRootedExitFixedProfileTerm (numericCycleSelectedProfile profile selected)
              (numericRootPoolProfile (numericCycleRemainderProfile profile selected)))).sum := by
  have relabeled := weighted_sum_relabel_integer (numericCycleSelectionVectorListing profile)
    (numericCycleSelectionVectorListing profile) (numericCycleComplementVectorLabels profile)
    (fun outside => numericCycleSelectionBinomial profile outside *
      numericRootedExitFixedProfileTerm (numericCycleRemainderProfile profile outside)
        (numericRootPoolProfile (numericCycleSelectedProfile profile outside)))
    (fun selected => numericCycleSelectionBinomial profile selected *
      numericRootedExitFixedProfileTerm (numericCycleSelectedProfile profile selected)
        (numericRootPoolProfile (numericCycleRemainderProfile profile selected))) (by
      intro outside
      have sameSelected := numeric_cycle_complement_selected_profile profile outside
      have sameRemainder := numeric_cycle_complement_remainder_profile profile outside
      have sameOuter : (numericRootPoolProfile (numericCycleRemainderProfile profile (numericCycleComplementVector profile outside))).multiplicity =
          (numericRootPoolProfile (numericCycleSelectedProfile profile outside)).multiplicity :=
        congrArg (fun inventory => addOrbitInventories numericFixedRootProfile.multiplicity inventory) sameRemainder
      have terms := numeric_rooted_exit_fixed_profile_term_invariant _ _ _ _ sameSelected sameOuter
      change numericCycleSelectionBinomial profile outside * _ =
        numericCycleSelectionBinomial profile (numericCycleComplementVector profile outside) * _
      rw [numeric_cycle_complement_binomial]
      exact congrArg (fun n : Int => numericCycleSelectionBinomial profile outside * n) terms.symm)
  exact congrArg (fun n : Int => (numericFixedHeaderTable (numericRootPoolProfile profile) : Int) + n) relabeled

end ReducibleFlow.Formal

