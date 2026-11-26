module
public import EquivariantRootedExitBlockNumericFormula
public import EquivariantRootedSelectionFormula
public import EquivariantRootedNumericVectorFormula

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

open Classical

noncomputable def numericRootedExitFixedProfileTerm (selected remainder : NumericCycleProfile) : Int :=
  (numericFixedHeaderTable selected : Int) *
    numericInventorySum remainder (fun inventory =>
      (numericPointedCoReachTable (numericRootPoolProfile selected) (numericCycleProfileRemoveUnit remainder) inventory : Int))

theorem numeric_rooted_exit_fixed_profile_term_invariant
    (firstSelected secondSelected firstRemainder secondRemainder : NumericCycleProfile)
    (sameSelected : firstSelected.multiplicity = secondSelected.multiplicity)
    (sameRemainder : firstRemainder.multiplicity = secondRemainder.multiplicity) :
    numericRootedExitFixedProfileTerm firstSelected firstRemainder =
      numericRootedExitFixedProfileTerm secondSelected secondRemainder := by
  have samePool : (numericRootPoolProfile firstSelected).multiplicity =
      (numericRootPoolProfile secondSelected).multiplicity :=
    congrArg (fun inventory => addOrbitInventories numericFixedRootProfile.multiplicity inventory) sameSelected
  have removed : (numericCycleProfileRemoveUnit firstRemainder).multiplicity =
      (numericCycleProfileRemoveUnit secondRemainder).multiplicity :=
    congrArg (fun inventory => removeOrbitInventory inventory 1) sameRemainder
  have numbers : (fun inventory => (numericPointedCoReachTable (numericRootPoolProfile firstSelected)
      (numericCycleProfileRemoveUnit firstRemainder) inventory : Int)) =
      (fun inventory => (numericPointedCoReachTable (numericRootPoolProfile secondSelected)
        (numericCycleProfileRemoveUnit secondRemainder) inventory : Int)) :=
    funext (fun inventory => congrArg (fun n : Nat => (n : Int))
      (numeric_pointed_coreach_table_profile_invariant (numericRootPoolProfile firstSelected)
        (numericRootPoolProfile secondSelected) (numericCycleProfileRemoveUnit firstRemainder)
        (numericCycleProfileRemoveUnit secondRemainder) samePool removed inventory))
  unfold numericRootedExitFixedProfileTerm
  rw [numeric_fixed_header_table_profile_invariant firstSelected secondSelected sameSelected, numbers,
    numeric_inventory_sum_profile_invariant firstRemainder secondRemainder sameRemainder]

theorem rooted_exit_block_numeric_term {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (fixed : permutation.forward h = h)
    (block : EquivariantRootedBlock permutation h) :
    (numericFixedHeaderTable (numericCycleProfileRemoveUnit (rootedBlockPoolProfile vertices permutation block)) : Int) *
      numericInventorySum (rootedBlockOutsideProfile vertices permutation block)
        (fun inventory => (numericPointedCoReachTable (rootedBlockPoolProfile vertices permutation block)
          (numericCycleProfileRemoveUnit (rootedBlockOutsideProfile vertices permutation block)) inventory : Int)) =
    numericRootedExitFixedProfileTerm
      (actualMarkedNumericProfile (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed) (rootedBlockNonrootSelection permutation fixed block))
      (actualUnmarkedNumericProfile (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed) (rootedBlockNonrootSelection permutation fixed block)) := by
  let oldSelected := numericCycleProfileRemoveUnit (rootedBlockPoolProfile vertices permutation block)
  let oldRemainder := rootedBlockOutsideProfile vertices permutation block
  let oldPool := rootedBlockPoolProfile vertices permutation block
  let selected := actualMarkedNumericProfile (subtypeListing vertices (fun v => v ≠ h))
    (fixedRootComplementPermutation permutation h fixed) (rootedBlockNonrootSelection permutation fixed block)
  let remainder := actualUnmarkedNumericProfile (subtypeListing vertices (fun v => v ≠ h))
    (fixedRootComplementPermutation permutation h fixed) (rootedBlockNonrootSelection permutation fixed block)
  have sameSelected : oldSelected.multiplicity = selected.multiplicity := rooted_block_inner_profile vertices permutation fixed block
  have sameRemainder : oldRemainder.multiplicity = remainder.multiplicity := rooted_block_outside_profile vertices permutation fixed block
  have samePool : oldPool.multiplicity = (numericRootPoolProfile selected).multiplicity := rooted_block_pool_profile vertices permutation fixed block
  have removed : (numericCycleProfileRemoveUnit oldRemainder).multiplicity =
      (numericCycleProfileRemoveUnit remainder).multiplicity :=
    congrArg (fun inventory => removeOrbitInventory inventory 1) sameRemainder
  have numbers : (fun inventory => (numericPointedCoReachTable oldPool (numericCycleProfileRemoveUnit oldRemainder) inventory : Int)) =
      (fun inventory => (numericPointedCoReachTable (numericRootPoolProfile selected) (numericCycleProfileRemoveUnit remainder) inventory : Int)) :=
    funext (fun inventory => congrArg (fun n : Nat => (n : Int))
      (numeric_pointed_coreach_table_profile_invariant oldPool (numericRootPoolProfile selected)
        (numericCycleProfileRemoveUnit oldRemainder) (numericCycleProfileRemoveUnit remainder) samePool removed inventory))
  change (numericFixedHeaderTable oldSelected : Int) * numericInventorySum oldRemainder
    (fun inventory => (numericPointedCoReachTable oldPool (numericCycleProfileRemoveUnit oldRemainder) inventory : Int)) =
      (numericFixedHeaderTable selected : Int) * numericInventorySum remainder
        (fun inventory => (numericPointedCoReachTable (numericRootPoolProfile selected) (numericCycleProfileRemoveUnit remainder) inventory : Int))
  rw [numeric_fixed_header_table_profile_invariant oldSelected selected sameSelected, numbers,
    numeric_inventory_sum_profile_invariant oldRemainder remainder sameRemainder]

theorem actual_rooted_exit_fixed_selection_numeric_sum {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) (exit : V)
    (fixedExit : permutation.forward exit = exit) (distinct : exit ≠ h) :
    ((rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedExit h exit edges) permutation).elements.length : Int) =
      (numericFixedHeaderTable (actualPermutationNumericProfile (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)) : Int) +
        ((invariantPredicateListing (subtypeListing vertices (fun v => v ≠ h))
          (fixedRootComplementPermutation permutation h fixed)).elements.map (fun selected =>
            if ¬ selected.val ⟨exit, distinct⟩ then
              numericRootedExitFixedProfileTerm
                (actualMarkedNumericProfile (subtypeListing vertices (fun v => v ≠ h))
                  (fixedRootComplementPermutation permutation h fixed) selected)
                (actualUnmarkedNumericProfile (subtypeListing vertices (fun v => v ≠ h))
                  (fixedRootComplementPermutation permutation h fixed) selected)
            else 0)).sum := by
  have actual := actual_rooted_exit_fixed_block_numeric_sum vertices permutation h fixed exit fixedExit
  have same : (numericCycleProfileRemoveUnit (actualPermutationNumericProfile vertices permutation)).multiplicity =
      (actualPermutationNumericProfile (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)).multiplicity :=
    (numeric_unit_cycle_removal_complement_profile vertices permutation _ rfl h fixed).symm
  rw [numeric_fixed_header_table_profile_invariant _ _ same] at actual
  have changed := congrArg List.sum (List.map_congr_left
    (l := (equivariantRootedBlockListing vertices permutation h).elements) (fun block _ => show
      (if ¬ block.val.val exit then
        (numericFixedHeaderTable (numericCycleProfileRemoveUnit (rootedBlockPoolProfile vertices permutation block)) : Int) *
          numericInventorySum (rootedBlockOutsideProfile vertices permutation block)
            (fun inventory => (numericPointedCoReachTable (rootedBlockPoolProfile vertices permutation block)
              (numericCycleProfileRemoveUnit (rootedBlockOutsideProfile vertices permutation block)) inventory : Int)) else 0) =
      (if ¬ block.val.val exit then numericRootedExitFixedProfileTerm
        (actualMarkedNumericProfile (subtypeListing vertices (fun v => v ≠ h))
          (fixedRootComplementPermutation permutation h fixed) (rootedBlockNonrootSelection permutation fixed block))
        (actualUnmarkedNumericProfile (subtypeListing vertices (fun v => v ≠ h))
          (fixedRootComplementPermutation permutation h fixed) (rootedBlockNonrootSelection permutation fixed block)) else 0) from by
        rw [rooted_exit_block_numeric_term vertices permutation fixed block]))
  have relabeled := weighted_sum_relabel_integer (equivariantRootedBlockListing vertices permutation h)
    (invariantPredicateListing (subtypeListing vertices (fun v => v ≠ h)) (fixedRootComplementPermutation permutation h fixed))
    (rootedBlockNonrootSelectionLabels permutation h fixed)
    (fun block => if ¬ block.val.val exit then numericRootedExitFixedProfileTerm
      (actualMarkedNumericProfile (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed) (rootedBlockNonrootSelection permutation fixed block))
      (actualUnmarkedNumericProfile (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed) (rootedBlockNonrootSelection permutation fixed block)) else 0)
    (fun selected => if ¬ selected.val ⟨exit, distinct⟩ then numericRootedExitFixedProfileTerm
      (actualMarkedNumericProfile (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed) selected)
      (actualUnmarkedNumericProfile (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed) selected) else 0)
    (fun _ => rfl)
  exact actual.trans (congrArg (fun n : Int =>
    (numericFixedHeaderTable (actualPermutationNumericProfile (subtypeListing vertices (fun v => v ≠ h))
      (fixedRootComplementPermutation permutation h fixed)) : Int) + n) (changed.trans relabeled))

end ReducibleFlow.Formal

