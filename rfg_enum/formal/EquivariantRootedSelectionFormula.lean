module
public import RootedBlockNonrootSelections
public import NumericCombinedCycleProfiles
public import NumericUnitPoolProfile

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

abbrev numericFixedRootProfile := unitPoolNumericProfile

def numericRootPoolProfile (selected : NumericCycleProfile) : NumericCycleProfile :=
  numericCycleProfileSum numericFixedRootProfile selected

noncomputable def numericRootedFixedProfileTerm (selected remainder : NumericCycleProfile) : Int :=
  (numericFixedHeaderTable selected : Int) *
    numericInventorySum remainder (fun inventory =>
      (numericEquivariantReachableTable (numericRootPoolProfile selected) remainder inventory : Int))

theorem rooted_block_pool_profile {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (fixed : permutation.forward h = h)
    (block : EquivariantRootedBlock permutation h) :
    (rootedBlockPoolProfile vertices permutation block).multiplicity =
      (numericRootPoolProfile (actualMarkedNumericProfile (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)
        (rootedBlockNonrootSelection permutation fixed block))).multiplicity := by
  let pools := subtypeListing vertices block.val.val
  let phi := rootedBlockPoolPermutation permutation block
  let root : {v // block.val.val v} := ⟨h, block.val.property⟩
  have rootFixed : phi.forward root = root := Subtype.ext fixed
  have removed := numeric_unit_cycle_removal_complement_profile pools phi
    (rootedBlockPoolProfile vertices permutation block) rfl root rootFixed
  have inner := rooted_block_inner_profile vertices permutation fixed block
  funext length
  have split := invariant_selection_cycle_inventory_split pools phi (fixedSingletonPredicate phi root rootFixed) length
  rw [fixed_singleton_orbit_inventory pools phi root rootFixed] at split
  change PermutationOrbitInventory pools phi length = singletonOrbitInventory 1 length +
    PermutationOrbitInventory (subtypeListing pools (fun v => v ≠ root))
      (fixedRootComplementPermutation phi root rootFixed) length at split
  rw [removed, inner] at split
  exact split

theorem rooted_block_numeric_term {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (fixed : permutation.forward h = h)
    (block : EquivariantRootedBlock permutation h) :
    (numericFixedHeaderTable (numericCycleProfileRemoveUnit (rootedBlockPoolProfile vertices permutation block)) : Int) *
      numericInventorySum (rootedBlockOutsideProfile vertices permutation block)
        (fun inventory => (numericEquivariantReachableTable (rootedBlockPoolProfile vertices permutation block)
          (rootedBlockOutsideProfile vertices permutation block) inventory : Int)) =
    numericRootedFixedProfileTerm
      (actualMarkedNumericProfile (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)
        (rootedBlockNonrootSelection permutation fixed block))
      (actualUnmarkedNumericProfile (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)
        (rootedBlockNonrootSelection permutation fixed block)) := by
  let oldSelected := numericCycleProfileRemoveUnit (rootedBlockPoolProfile vertices permutation block)
  let oldRemainder := rootedBlockOutsideProfile vertices permutation block
  let oldPool := rootedBlockPoolProfile vertices permutation block
  let selected := actualMarkedNumericProfile (subtypeListing vertices (fun v => v ≠ h))
    (fixedRootComplementPermutation permutation h fixed) (rootedBlockNonrootSelection permutation fixed block)
  let remainder := actualUnmarkedNumericProfile (subtypeListing vertices (fun v => v ≠ h))
    (fixedRootComplementPermutation permutation h fixed) (rootedBlockNonrootSelection permutation fixed block)
  have sameSelected : oldSelected.multiplicity = selected.multiplicity := rooted_block_inner_profile vertices permutation fixed block
  have sameRemainder : oldRemainder.multiplicity = remainder.multiplicity := rooted_block_outside_profile vertices permutation fixed block
  have samePool : oldPool.multiplicity = (numericRootPoolProfile selected).multiplicity :=
    rooted_block_pool_profile vertices permutation fixed block
  have numbers : (fun inventory => (numericEquivariantReachableTable oldPool oldRemainder inventory : Int)) =
      (fun inventory => (numericEquivariantReachableTable (numericRootPoolProfile selected) remainder inventory : Int)) :=
    funext (fun inventory => congrArg (fun n : Nat => (n : Int))
      (numeric_equivariant_reachable_table_profile_invariant oldPool (numericRootPoolProfile selected)
        oldRemainder remainder samePool sameRemainder inventory))
  change (numericFixedHeaderTable oldSelected : Int) *
    numericInventorySum oldRemainder (fun inventory => (numericEquivariantReachableTable oldPool oldRemainder inventory : Int)) =
      (numericFixedHeaderTable selected : Int) *
        numericInventorySum remainder (fun inventory =>
          (numericEquivariantReachableTable (numericRootPoolProfile selected) remainder inventory : Int))
  rw [numeric_fixed_header_table_profile_invariant oldSelected selected sameSelected, numbers,
    numeric_inventory_sum_profile_invariant oldRemainder remainder sameRemainder]

theorem actual_rooted_fixed_selection_numeric_sum {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) :
    ((rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedReducible h edges)
      permutation).elements.length : Int) =
        ((invariantPredicateListing (subtypeListing vertices (fun v => v ≠ h))
          (fixedRootComplementPermutation permutation h fixed)).elements.map (fun selected =>
            numericRootedFixedProfileTerm
              (actualMarkedNumericProfile (subtypeListing vertices (fun v => v ≠ h))
                (fixedRootComplementPermutation permutation h fixed) selected)
              (actualUnmarkedNumericProfile (subtypeListing vertices (fun v => v ≠ h))
                (fixedRootComplementPermutation permutation h fixed) selected))).sum := by
  have actual := actual_rooted_fixed_block_numeric_sum vertices permutation h fixed
  have changed := congrArg List.sum (List.map_congr_left
    (l := (equivariantRootedBlockListing vertices permutation h).elements)
    (fun block _ => rooted_block_numeric_term vertices permutation fixed block))
  exact actual.trans (changed.trans (weighted_sum_relabel_integer
    (equivariantRootedBlockListing vertices permutation h)
    (invariantPredicateListing (subtypeListing vertices (fun v => v ≠ h))
      (fixedRootComplementPermutation permutation h fixed))
    (rootedBlockNonrootSelectionLabels permutation h fixed) _ _ (fun _ => rfl)))

end ReducibleFlow.Formal

