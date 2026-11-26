module
public import EquivariantRootedExitBlockPoolFormula
public import EquivariantCoReachPoolInventoryFormula
public import EquivariantRootedBlockNumericFormula
public import NumericPointedCoReachProfileInvariance

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

open Classical

theorem equivariant_protected_option_coreach_pool_numeric_sum {V P : Type}
    (pools : FiniteListing P) (poolPermutation : LabelIso P P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (exit : V)
    (fixed : permutation.forward exit = exit) :
    (finiteCardinality ⟨equivariantPointedCoReachPoolComponentsListing pools (optionListing vertices)
      (protectedOptionLabels permutation) none rfl poolPermutation ⟨some exit, by simp⟩⟩ : Int) =
        numericInventorySum (actualPermutationNumericProfile vertices permutation)
          (fun inventory => (numericPointedCoReachTable
            (actualPermutationNumericProfile pools poolPermutation)
            (numericCycleProfileRemoveUnit (actualPermutationNumericProfile vertices permutation)) inventory : Int)) := by
  let oldProfile := actualPermutationNumericProfile
    (subtypeListing (optionListing vertices) (fun v => v ≠ none))
    (fixedRootComplementPermutation (protectedOptionLabels permutation) none rfl)
  let profile := actualPermutationNumericProfile vertices permutation
  let poolProfile := actualPermutationNumericProfile pools poolPermutation
  have same : oldProfile.multiplicity = profile.multiplicity :=
    protected_option_complement_profile vertices permutation
  have removed : (numericCycleProfileRemoveUnit oldProfile).multiplicity =
      (numericCycleProfileRemoveUnit profile).multiplicity :=
    congrArg (fun inventory => removeOrbitInventory inventory 1) same
  have actual := equivariant_pointed_coreach_pool_numeric_inventory_sum pools poolPermutation
    (optionListing vertices) (protectedOptionLabels permutation) (h := none) rfl
    ⟨some exit, by simp⟩ (congrArg some fixed)
  have numbers : (fun inventory => (numericPointedCoReachTable poolProfile (numericCycleProfileRemoveUnit oldProfile) inventory : Int)) =
      (fun inventory => (numericPointedCoReachTable poolProfile (numericCycleProfileRemoveUnit profile) inventory : Int)) :=
    funext (fun inventory => congrArg (fun n : Nat => (n : Int))
      (numeric_pointed_coreach_table_profile_invariant poolProfile poolProfile
        (numericCycleProfileRemoveUnit oldProfile) (numericCycleProfileRemoveUnit profile) rfl removed inventory))
  change _ = numericInventorySum oldProfile
    (fun inventory => (numericPointedCoReachTable poolProfile (numericCycleProfileRemoveUnit oldProfile) inventory : Int)) at actual
  rw [numbers] at actual
  exact actual.trans (numeric_inventory_sum_profile_invariant oldProfile profile same _)

theorem rooted_exit_block_outside_pool_numeric {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (exit : V) (fixedExit : permutation.forward exit = exit)
    (block : EquivariantRootedBlock permutation h) (away : ¬ block.val.val exit) :
    (rootedExitBlockOutsidePoolNumber vertices permutation exit block : Int) =
      numericInventorySum (rootedBlockOutsideProfile vertices permutation block)
        (fun inventory => (numericPointedCoReachTable (rootedBlockPoolProfile vertices permutation block)
          (numericCycleProfileRemoveUnit (rootedBlockOutsideProfile vertices permutation block)) inventory : Int)) := by
  unfold rootedExitBlockOutsidePoolNumber
  rw [dif_pos away]
  exact equivariant_protected_option_coreach_pool_numeric_sum (subtypeListing vertices block.val.val)
    (rootedBlockPoolPermutation permutation block) (subtypeListing vertices (fun v => ¬ block.val.val v))
    (rootedBlockComplementPermutation permutation block) ⟨exit, away⟩ (Subtype.ext fixedExit)

theorem actual_rooted_exit_fixed_block_numeric_sum {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) (exit : V)
    (fixedExit : permutation.forward exit = exit) :
    ((rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedExit h exit edges) permutation).elements.length : Int) =
      (numericFixedHeaderTable (numericCycleProfileRemoveUnit (actualPermutationNumericProfile vertices permutation)) : Int) +
        ((equivariantRootedBlockListing vertices permutation h).elements.map (fun block =>
          if ¬ block.val.val exit then
            (numericFixedHeaderTable (numericCycleProfileRemoveUnit (rootedBlockPoolProfile vertices permutation block)) : Int) *
              numericInventorySum (rootedBlockOutsideProfile vertices permutation block)
                (fun inventory => (numericPointedCoReachTable (rootedBlockPoolProfile vertices permutation block)
                  (numericCycleProfileRemoveUnit (rootedBlockOutsideProfile vertices permutation block)) inventory : Int))
          else 0)).sum := by
  have actual := actual_rooted_exit_fixed_block_pool_formula vertices permutation h fixed exit
  have strong := numeric_unit_cycle_removal_region_model vertices permutation
    (actualPermutationNumericProfile vertices permutation) rfl h fixed
  rw [strong] at actual
  refine actual.trans (congrArg (fun n : Int =>
    (numericFixedHeaderTable (numericCycleProfileRemoveUnit (actualPermutationNumericProfile vertices permutation)) : Int) + n)
    ((sum_map_nat_cast _ _).symm.trans ?_))
  apply congrArg List.sum
  apply List.map_congr_left
  intro block _
  by_cases away : ¬ block.val.val exit
  · rw [if_pos away, Int.natCast_mul, rooted_block_region_numeric vertices permutation fixed block,
      rooted_exit_block_outside_pool_numeric vertices permutation exit fixedExit block away]
  · rw [if_neg away]
    unfold rootedExitBlockOutsidePoolNumber
    rw [dif_neg away, Nat.mul_zero, Int.natCast_zero]

end ReducibleFlow.Formal

