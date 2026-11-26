module
public import SumInvariantSelections

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ReducibleFlow.Formal

theorem numeric_marked_profile_sum_left_mark (unmarked marked : NumericCycleProfile) :
    numericMarkedProfileMarks unmarked marked =
      sumLeftInvariantMark (numericCycleProfilePermutation marked) (numericCycleProfilePermutation unmarked) := by
  apply Subtype.ext
  funext vertex
  cases vertex <;> rfl

theorem numeric_marked_pair_selected_marked_inventory (unmarked marked : NumericCycleProfile)
    (left : InvariantPredicate (numericCycleProfilePermutation marked))
    (right : InvariantPredicate (numericCycleProfilePermutation unmarked)) :
    (actualMarkedNumericProfile
      (subtypeListing (numericMarkedProfileVertexListing unmarked marked)
        (markedOrbitSumPredicate (numericCycleProfilePermutation marked) (numericCycleProfilePermutation unmarked) left right).val)
      (invariantSubsetPermutation (numericMarkedProfilePermutation unmarked marked)
        (markedOrbitSumPredicate (numericCycleProfilePermutation marked) (numericCycleProfilePermutation unmarked) left right))
      (invariantPredicateRestriction (numericMarkedProfilePermutation unmarked marked)
        (markedOrbitSumPredicate (numericCycleProfilePermutation marked) (numericCycleProfilePermutation unmarked) left right)
        (numericMarkedProfileMarks unmarked marked))).multiplicity =
      (actualMarkedNumericProfile (numericCycleProfileVertexListing marked) (numericCycleProfilePermutation marked) left).multiplicity := by
  rw [numeric_marked_profile_sum_left_mark]
  exact sum_invariant_selected_marked_inventory (numericCycleProfileVertexListing marked) (numericCycleProfileVertexListing unmarked)
    (numericCycleProfilePermutation marked) (numericCycleProfilePermutation unmarked) left right

theorem numeric_marked_pair_selected_unmarked_inventory (unmarked marked : NumericCycleProfile)
    (left : InvariantPredicate (numericCycleProfilePermutation marked))
    (right : InvariantPredicate (numericCycleProfilePermutation unmarked)) :
    (actualUnmarkedNumericProfile
      (subtypeListing (numericMarkedProfileVertexListing unmarked marked)
        (markedOrbitSumPredicate (numericCycleProfilePermutation marked) (numericCycleProfilePermutation unmarked) left right).val)
      (invariantSubsetPermutation (numericMarkedProfilePermutation unmarked marked)
        (markedOrbitSumPredicate (numericCycleProfilePermutation marked) (numericCycleProfilePermutation unmarked) left right))
      (invariantPredicateRestriction (numericMarkedProfilePermutation unmarked marked)
        (markedOrbitSumPredicate (numericCycleProfilePermutation marked) (numericCycleProfilePermutation unmarked) left right)
        (numericMarkedProfileMarks unmarked marked))).multiplicity =
      (actualMarkedNumericProfile (numericCycleProfileVertexListing unmarked) (numericCycleProfilePermutation unmarked) right).multiplicity := by
  rw [numeric_marked_profile_sum_left_mark]
  exact sum_invariant_selected_unmarked_inventory (numericCycleProfileVertexListing marked) (numericCycleProfileVertexListing unmarked)
    (numericCycleProfilePermutation marked) (numericCycleProfilePermutation unmarked) left right

theorem numeric_marked_pair_complement_marked_inventory (unmarked marked : NumericCycleProfile)
    (left : InvariantPredicate (numericCycleProfilePermutation marked))
    (right : InvariantPredicate (numericCycleProfilePermutation unmarked)) :
    (actualMarkedNumericProfile
      (subtypeListing (numericMarkedProfileVertexListing unmarked marked) (fun vertex =>
        ¬ (markedOrbitSumPredicate (numericCycleProfilePermutation marked) (numericCycleProfilePermutation unmarked) left right).val vertex))
      (invariantSubsetPermutation (numericMarkedProfilePermutation unmarked marked)
        (complementInvariantPredicate (numericMarkedProfilePermutation unmarked marked)
          (markedOrbitSumPredicate (numericCycleProfilePermutation marked) (numericCycleProfilePermutation unmarked) left right)))
      (invariantPredicateRestriction (numericMarkedProfilePermutation unmarked marked)
        (complementInvariantPredicate (numericMarkedProfilePermutation unmarked marked)
          (markedOrbitSumPredicate (numericCycleProfilePermutation marked) (numericCycleProfilePermutation unmarked) left right))
        (numericMarkedProfileMarks unmarked marked))).multiplicity =
      (actualUnmarkedNumericProfile (numericCycleProfileVertexListing marked) (numericCycleProfilePermutation marked) left).multiplicity := by
  have same : complementInvariantPredicate (numericMarkedProfilePermutation unmarked marked)
      (markedOrbitSumPredicate (numericCycleProfilePermutation marked) (numericCycleProfilePermutation unmarked) left right) =
    markedOrbitSumPredicate (numericCycleProfilePermutation marked) (numericCycleProfilePermutation unmarked)
      (complementInvariantPredicate (numericCycleProfilePermutation marked) left)
      (complementInvariantPredicate (numericCycleProfilePermutation unmarked) right) := by
    apply Subtype.ext
    funext vertex
    cases vertex <;> rfl
  change (actualMarkedNumericProfile
    (subtypeListing (numericMarkedProfileVertexListing unmarked marked)
      (complementInvariantPredicate (numericMarkedProfilePermutation unmarked marked)
        (markedOrbitSumPredicate (numericCycleProfilePermutation marked) (numericCycleProfilePermutation unmarked) left right)).val)
    _ _).multiplicity = _
  rw [same]
  exact numeric_marked_pair_selected_marked_inventory unmarked marked
    (complementInvariantPredicate (numericCycleProfilePermutation marked) left)
    (complementInvariantPredicate (numericCycleProfilePermutation unmarked) right)

theorem numeric_marked_pair_complement_unmarked_inventory (unmarked marked : NumericCycleProfile)
    (left : InvariantPredicate (numericCycleProfilePermutation marked))
    (right : InvariantPredicate (numericCycleProfilePermutation unmarked)) :
    (actualUnmarkedNumericProfile
      (subtypeListing (numericMarkedProfileVertexListing unmarked marked) (fun vertex =>
        ¬ (markedOrbitSumPredicate (numericCycleProfilePermutation marked) (numericCycleProfilePermutation unmarked) left right).val vertex))
      (invariantSubsetPermutation (numericMarkedProfilePermutation unmarked marked)
        (complementInvariantPredicate (numericMarkedProfilePermutation unmarked marked)
          (markedOrbitSumPredicate (numericCycleProfilePermutation marked) (numericCycleProfilePermutation unmarked) left right)))
      (invariantPredicateRestriction (numericMarkedProfilePermutation unmarked marked)
        (complementInvariantPredicate (numericMarkedProfilePermutation unmarked marked)
          (markedOrbitSumPredicate (numericCycleProfilePermutation marked) (numericCycleProfilePermutation unmarked) left right))
        (numericMarkedProfileMarks unmarked marked))).multiplicity =
      (actualUnmarkedNumericProfile (numericCycleProfileVertexListing unmarked) (numericCycleProfilePermutation unmarked) right).multiplicity := by
  have same : complementInvariantPredicate (numericMarkedProfilePermutation unmarked marked)
      (markedOrbitSumPredicate (numericCycleProfilePermutation marked) (numericCycleProfilePermutation unmarked) left right) =
    markedOrbitSumPredicate (numericCycleProfilePermutation marked) (numericCycleProfilePermutation unmarked)
      (complementInvariantPredicate (numericCycleProfilePermutation marked) left)
      (complementInvariantPredicate (numericCycleProfilePermutation unmarked) right) := by
    apply Subtype.ext
    funext vertex
    cases vertex <;> rfl
  change (actualUnmarkedNumericProfile
    (subtypeListing (numericMarkedProfileVertexListing unmarked marked)
      (complementInvariantPredicate (numericMarkedProfilePermutation unmarked marked)
        (markedOrbitSumPredicate (numericCycleProfilePermutation marked) (numericCycleProfilePermutation unmarked) left right)).val)
    _ _).multiplicity = _
  rw [same]
  exact numeric_marked_pair_selected_unmarked_inventory unmarked marked
    (complementInvariantPredicate (numericCycleProfilePermutation marked) left)
    (complementInvariantPredicate (numericCycleProfilePermutation unmarked) right)

end ReducibleFlow.Formal

