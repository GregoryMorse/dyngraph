module
public import NumericMarkedPairSupportProfiles
public import NumericMarkedProfileSelectionRecurrences

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

noncomputable def numericMarkedSupportInventoryWeight (unmarked marked : NumericCycleProfile)
    (inventory : Nat → Nat) (support : InvariantPredicate (numericMarkedProfilePermutation unmarked marked)) : Int :=
  numericMarkedReachedInventoryConvolution
    (actualUnmarkedNumericProfile
      (subtypeListing (numericMarkedProfileVertexListing unmarked marked) support.val)
      (invariantSubsetPermutation (numericMarkedProfilePermutation unmarked marked) support)
      (invariantPredicateRestriction (numericMarkedProfilePermutation unmarked marked) support (numericMarkedProfileMarks unmarked marked)))
    (actualMarkedNumericProfile
      (subtypeListing (numericMarkedProfileVertexListing unmarked marked) support.val)
      (invariantSubsetPermutation (numericMarkedProfilePermutation unmarked marked) support)
      (invariantPredicateRestriction (numericMarkedProfilePermutation unmarked marked) support (numericMarkedProfileMarks unmarked marked)))
    (actualUnmarkedNumericProfile
      (subtypeListing (numericMarkedProfileVertexListing unmarked marked) (fun vertex => ¬ support.val vertex))
      (invariantSubsetPermutation (numericMarkedProfilePermutation unmarked marked)
        (complementInvariantPredicate (numericMarkedProfilePermutation unmarked marked) support))
      (invariantPredicateRestriction (numericMarkedProfilePermutation unmarked marked)
        (complementInvariantPredicate (numericMarkedProfilePermutation unmarked marked) support) (numericMarkedProfileMarks unmarked marked)))
    (actualMarkedNumericProfile
      (subtypeListing (numericMarkedProfileVertexListing unmarked marked) (fun vertex => ¬ support.val vertex))
      (invariantSubsetPermutation (numericMarkedProfilePermutation unmarked marked)
        (complementInvariantPredicate (numericMarkedProfilePermutation unmarked marked) support))
      (invariantPredicateRestriction (numericMarkedProfilePermutation unmarked marked)
        (complementInvariantPredicate (numericMarkedProfilePermutation unmarked marked) support) (numericMarkedProfileMarks unmarked marked))) inventory

noncomputable def numericMarkedPairSupportWeight (unmarked marked : NumericCycleProfile) (inventory : Nat → Nat)
    (left : InvariantPredicate (numericCycleProfilePermutation marked))
    (right : InvariantPredicate (numericCycleProfilePermutation unmarked)) : Int :=
  numericMarkedReachedInventoryConvolution
    (actualMarkedNumericProfile (numericCycleProfileVertexListing unmarked) (numericCycleProfilePermutation unmarked) right)
    (actualMarkedNumericProfile (numericCycleProfileVertexListing marked) (numericCycleProfilePermutation marked) left)
    (actualUnmarkedNumericProfile (numericCycleProfileVertexListing unmarked) (numericCycleProfilePermutation unmarked) right)
    (actualUnmarkedNumericProfile (numericCycleProfileVertexListing marked) (numericCycleProfilePermutation marked) left) inventory

theorem numeric_marked_support_inventory_weight_pair (unmarked marked : NumericCycleProfile) (inventory : Nat → Nat)
    (left : InvariantPredicate (numericCycleProfilePermutation marked))
    (right : InvariantPredicate (numericCycleProfilePermutation unmarked)) :
    numericMarkedSupportInventoryWeight unmarked marked inventory
        (markedOrbitSumPredicate (numericCycleProfilePermutation marked) (numericCycleProfilePermutation unmarked) left right) =
      numericMarkedPairSupportWeight unmarked marked inventory left right :=
  numeric_marked_reached_convolution_profile_invariant _ _ _ _ _ _ _ _
    (numeric_marked_pair_selected_unmarked_inventory unmarked marked left right)
    (numeric_marked_pair_selected_marked_inventory unmarked marked left right)
    (numeric_marked_pair_complement_unmarked_inventory unmarked marked left right)
    (numeric_marked_pair_complement_marked_inventory unmarked marked left right) inventory

theorem numeric_marked_support_inventory_weight_pair_sum (unmarked marked : NumericCycleProfile) (inventory : Nat → Nat) :
    ((invariantPredicateListing (numericMarkedProfileVertexListing unmarked marked)
      (numericMarkedProfilePermutation unmarked marked)).elements.map (numericMarkedSupportInventoryWeight unmarked marked inventory)).sum =
      ((invariantPredicateListing (numericCycleProfileVertexListing marked) (numericCycleProfilePermutation marked)).elements.map (fun left =>
        ((invariantPredicateListing (numericCycleProfileVertexListing unmarked) (numericCycleProfilePermutation unmarked)).elements.map
          (numericMarkedPairSupportWeight unmarked marked inventory left)).sum)).sum := by
  have split := sum_invariant_selection_integer_sum (numericCycleProfileVertexListing marked) (numericCycleProfileVertexListing unmarked)
    (numericCycleProfilePermutation marked) (numericCycleProfilePermutation unmarked)
    (numericMarkedSupportInventoryWeight unmarked marked inventory)
  apply split.trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro left _
  apply congrArg List.sum
  apply List.map_congr_left
  intro right _
  exact numeric_marked_support_inventory_weight_pair unmarked marked inventory left right

end ReducibleFlow.Formal

