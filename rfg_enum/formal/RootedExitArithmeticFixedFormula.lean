module
public import NumericCycleVectorComplements

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem numeric_root_pool_remove_unit_profile (profile : NumericCycleProfile) :
    (numericCycleProfileRemoveUnit (numericRootPoolProfile profile)).multiplicity = profile.multiplicity := by
  funext length
  by_cases same : 1 = length
  · simp only [numericCycleProfileRemoveUnit, numericRootPoolProfile, numericCycleProfileSum,
      numericFixedRootProfile, unitPoolNumericProfile, removeOrbitInventory, singletonOrbitInventory,
      if_pos same]
    omega
  · simp only [numericCycleProfileRemoveUnit, numericRootPoolProfile, numericCycleProfileSum,
      numericFixedRootProfile, unitPoolNumericProfile, removeOrbitInventory, singletonOrbitInventory,
      if_neg same, Nat.zero_add]

theorem numeric_rooted_exit_term_with_exit_profile (selected remainder : NumericCycleProfile) :
    numericRootedExitFixedProfileTerm selected (numericRootPoolProfile remainder) =
      (numericFixedHeaderTable selected : Int) *
        numericInventorySum (numericRootPoolProfile remainder) (fun inventory =>
          (numericPointedCoReachTable (numericRootPoolProfile selected) remainder inventory : Int)) := by
  have numbers : (fun inventory => (numericPointedCoReachTable (numericRootPoolProfile selected)
      (numericCycleProfileRemoveUnit (numericRootPoolProfile remainder)) inventory : Int)) =
      (fun inventory => (numericPointedCoReachTable (numericRootPoolProfile selected) remainder inventory : Int)) :=
    funext (fun inventory => congrArg (fun n : Nat => (n : Int))
      (numeric_pointed_coreach_table_profile_invariant _ _ _ _ rfl
        (numeric_root_pool_remove_unit_profile remainder) inventory))
  unfold numericRootedExitFixedProfileTerm
  rw [numbers]

noncomputable def numericRootedExitArithmeticCount (profile : NumericCycleProfile) : Int :=
  (numericFixedHeaderTable (numericRootPoolProfile profile) : Int) +
    ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
      numericCycleSelectionBinomial profile selected *
        ((numericFixedHeaderTable (numericCycleSelectedProfile profile selected) : Int) *
          numericInventorySum (numericRootPoolProfile (numericCycleRemainderProfile profile selected))
            (fun inventory => (numericPointedCoReachTable
              (numericRootPoolProfile (numericCycleSelectedProfile profile selected))
              (numericCycleRemainderProfile profile selected) inventory : Int))))).sum

theorem numeric_rooted_exit_fixed_arithmetic_formula (profile : NumericCycleProfile) :
    numericRootedExitFixedCount profile = numericRootedExitArithmeticCount profile := by
  have normalized := congrArg List.sum (List.map_congr_left
    (l := (numericCycleSelectionVectorListing profile).elements) (fun selected _ =>
      congrArg (fun n : Int => numericCycleSelectionBinomial profile selected * n)
        (numeric_rooted_exit_term_with_exit_profile (numericCycleSelectedProfile profile selected)
          (numericCycleRemainderProfile profile selected))))
  exact (numeric_rooted_exit_fixed_root_vector_formula profile).trans
    (congrArg (fun n : Int => (numericFixedHeaderTable (numericRootPoolProfile profile) : Int) + n) normalized)

/-- Literal permutation-fixed rooted graphs with a distinct fixed exit
equal the W/F arithmetic formula, grouped by the undistinguished cycles.
Both endpoints are removed before the cycle-vector binomial grouping. -/
theorem actual_rooted_exit_fixed_arithmetic_count {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) (exit : V)
    (fixedExit : permutation.forward exit = exit) (distinct : exit ≠ h) :
    ((rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedExit h exit edges) permutation).elements.length : Int) =
      numericRootedExitArithmeticCount
        (actualPermutationNumericProfile
          (subtypeListing (subtypeListing vertices (fun v => v ≠ h)) (fun v => v ≠ (⟨exit, distinct⟩ : RootComplement h)))
          (fixedRootComplementPermutation (fixedRootComplementPermutation permutation h fixed)
            (⟨exit, distinct⟩ : RootComplement h) (Subtype.ext fixedExit))) :=
  (actual_rooted_exit_numeric_fixed_count vertices permutation h fixed exit fixedExit distinct).trans
    (numeric_rooted_exit_fixed_arithmetic_formula _)

end ReducibleFlow.Formal

