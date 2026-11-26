module
public import NumericCombinedCycleProfiles

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem numeric_marked_reachable_profile_selection_recurrence
    (unmarked marked : NumericCycleProfile) (inventory : Nat → Nat) :
    numericEquivariantMarkedReachableTable unmarked marked inventory =
      numericEquivariantMarkedAcyclicTable unmarked marked inventory *
        numericPoolInventoryKernel (actualPermutationNumericProfile unitListing sourceRootPoolPermutation)
          (numericCycleProfileSum unmarked marked) inventory -
      ((invariantPredicateListing (numericMarkedProfileVertexListing unmarked marked)
        (numericMarkedProfilePermutation unmarked marked)).elements.map (fun support =>
        numericMarkedReachedInventoryConvolution
          (actualUnmarkedNumericProfile
            (subtypeListing (numericMarkedProfileVertexListing unmarked marked) support.val)
            (invariantSubsetPermutation (numericMarkedProfilePermutation unmarked marked) support)
            (invariantPredicateRestriction (numericMarkedProfilePermutation unmarked marked) support
              (numericMarkedProfileMarks unmarked marked)))
          (actualMarkedNumericProfile
            (subtypeListing (numericMarkedProfileVertexListing unmarked marked) support.val)
            (invariantSubsetPermutation (numericMarkedProfilePermutation unmarked marked) support)
            (invariantPredicateRestriction (numericMarkedProfilePermutation unmarked marked) support
              (numericMarkedProfileMarks unmarked marked)))
          (actualUnmarkedNumericProfile
            (subtypeListing (numericMarkedProfileVertexListing unmarked marked) (fun vertex => ¬ support.val vertex))
            (invariantSubsetPermutation (numericMarkedProfilePermutation unmarked marked)
              (complementInvariantPredicate (numericMarkedProfilePermutation unmarked marked) support))
            (invariantPredicateRestriction (numericMarkedProfilePermutation unmarked marked)
              (complementInvariantPredicate (numericMarkedProfilePermutation unmarked marked) support)
              (numericMarkedProfileMarks unmarked marked)))
          (actualMarkedNumericProfile
            (subtypeListing (numericMarkedProfileVertexListing unmarked marked) (fun vertex => ¬ support.val vertex))
            (invariantSubsetPermutation (numericMarkedProfilePermutation unmarked marked)
              (complementInvariantPredicate (numericMarkedProfilePermutation unmarked marked) support))
            (invariantPredicateRestriction (numericMarkedProfilePermutation unmarked marked)
              (complementInvariantPredicate (numericMarkedProfilePermutation unmarked marked) support)
              (numericMarkedProfileMarks unmarked marked))) inventory)).sum := by
  let vertices := numericMarkedProfileVertexListing unmarked marked
  let permutation := numericMarkedProfilePermutation unmarked marked
  let marks := numericMarkedProfileMarks unmarked marked
  have sameUnmarked : (actualUnmarkedNumericProfile vertices permutation marks).multiplicity = unmarked.multiplicity :=
    numeric_marked_profile_unmarked_inventory unmarked marked
  have sameMarked : (actualMarkedNumericProfile vertices permutation marks).multiplicity = marked.multiplicity :=
    numeric_marked_profile_marked_inventory unmarked marked
  have reachable := numeric_equivariant_marked_reachable_table_profile_invariant
    (actualUnmarkedNumericProfile vertices permutation marks) unmarked
    (actualMarkedNumericProfile vertices permutation marks) marked sameUnmarked sameMarked inventory
  have acyclic := numeric_equivariant_marked_acyclic_table_profile_invariant
    (actualUnmarkedNumericProfile vertices permutation marks) unmarked
    (actualMarkedNumericProfile vertices permutation marks) marked sameUnmarked sameMarked inventory
  have kernel := numeric_pool_inventory_kernel_profile_invariant
    (actualPermutationNumericProfile unitListing sourceRootPoolPermutation)
    (actualPermutationNumericProfile unitListing sourceRootPoolPermutation)
    (actualPermutationNumericProfile vertices permutation) (numericCycleProfileSum unmarked marked)
    rfl (numeric_marked_pair_combined_numeric_profile unmarked marked) inventory
  have recurrence := actual_numeric_marked_reachable_selection_recurrence vertices permutation marks inventory
  rw [reachable, acyclic, kernel] at recurrence
  exact recurrence

end ReducibleFlow.Formal


