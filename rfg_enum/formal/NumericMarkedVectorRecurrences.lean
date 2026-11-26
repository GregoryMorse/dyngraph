module
public import NumericMarkedSupportWeightSplitting
public import NumericInvariantVectorSummation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

set_option maxHeartbeats 2000000 in
theorem numeric_marked_pair_support_vector_sum (unmarked marked : NumericCycleProfile) (inventory : Nat → Nat) :
    ((invariantPredicateListing (numericCycleProfileVertexListing marked) (numericCycleProfilePermutation marked)).elements.map (fun left =>
      ((invariantPredicateListing (numericCycleProfileVertexListing unmarked) (numericCycleProfilePermutation unmarked)).elements.map
        (numericMarkedPairSupportWeight unmarked marked inventory left)).sum)).sum =
      ((numericCycleVectorArithmeticListing unmarked).elements.map (fun unmarkedVector =>
        numericCycleSelectionBinomial unmarked unmarkedVector *
          ((numericCycleVectorArithmeticListing marked).elements.map (fun markedVector =>
            numericCycleSelectionBinomial marked markedVector *
              numericMarkedReachedInventoryConvolution
                (numericCycleSelectedProfile unmarked unmarkedVector) (numericCycleSelectedProfile marked markedVector)
                (numericCycleRemainderProfile unmarked unmarkedVector) (numericCycleRemainderProfile marked markedVector) inventory)).sum)).sum := by
  let markedSelections := invariantPredicateListing (numericCycleProfileVertexListing marked) (numericCycleProfilePermutation marked)
  let unmarkedSelections := invariantPredicateListing (numericCycleProfileVertexListing unmarked) (numericCycleProfilePermutation unmarked)
  let unmarkedVectors := numericCycleVectorArithmeticListing unmarked
  let markedSelected := fun left : InvariantPredicate (numericCycleProfilePermutation marked) =>
    actualMarkedNumericProfile (numericCycleProfileVertexListing marked) (numericCycleProfilePermutation marked) left
  let markedRemainder := fun left : InvariantPredicate (numericCycleProfilePermutation marked) =>
    actualUnmarkedNumericProfile (numericCycleProfileVertexListing marked) (numericCycleProfilePermutation marked) left
  let vectorValue := fun left unmarkedVector =>
    numericMarkedReachedInventoryConvolution
      (numericCycleSelectedProfile unmarked unmarkedVector) (markedSelected left)
      (numericCycleRemainderProfile unmarked unmarkedVector) (markedRemainder left) inventory
  have firstGrouping : ∀ left,
      (unmarkedSelections.elements.map (numericMarkedPairSupportWeight unmarked marked inventory left)).sum =
        (unmarkedVectors.elements.map (fun vector => numericCycleSelectionBinomial unmarked vector * vectorValue left vector)).sum := by
    intro left
    exact numeric_invariant_profile_vector_sum unmarked
      (fun selected remainder => numericMarkedReachedInventoryConvolution selected (markedSelected left) remainder (markedRemainder left) inventory)
      (by
        intro firstSelected secondSelected firstRemainder secondRemainder sameSelected sameRemainder
        exact numeric_marked_reached_convolution_profile_invariant firstSelected secondSelected
          (markedSelected left) (markedSelected left) firstRemainder secondRemainder
          (markedRemainder left) (markedRemainder left) sameSelected rfl sameRemainder rfl inventory)
  have first : (markedSelections.elements.map (fun left =>
      (unmarkedSelections.elements.map (numericMarkedPairSupportWeight unmarked marked inventory left)).sum)).sum =
        (markedSelections.elements.map (fun left =>
          (unmarkedVectors.elements.map (fun vector => numericCycleSelectionBinomial unmarked vector * vectorValue left vector)).sum)).sum :=
    congrArg List.sum (List.map_congr_left (fun left _ => firstGrouping left))
  have exchanged := sum_map_exchange_integer markedSelections.elements unmarkedVectors.elements
    (fun left vector => numericCycleSelectionBinomial unmarked vector * vectorValue left vector)
  apply first.trans (exchanged.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro unmarkedVector _
  have factored := sum_map_mul_left_integer markedSelections.elements
    (numericCycleSelectionBinomial unmarked unmarkedVector) (fun left => vectorValue left unmarkedVector)
  apply factored.trans
  apply congrArg (numericCycleSelectionBinomial unmarked unmarkedVector * ·)
  exact numeric_invariant_profile_vector_sum marked
    (fun selected remainder => numericMarkedReachedInventoryConvolution
      (numericCycleSelectedProfile unmarked unmarkedVector) selected
      (numericCycleRemainderProfile unmarked unmarkedVector) remainder inventory)
    (by
      intro firstSelected secondSelected firstRemainder secondRemainder sameSelected sameRemainder
      exact numeric_marked_reached_convolution_profile_invariant
        (numericCycleSelectedProfile unmarked unmarkedVector) (numericCycleSelectedProfile unmarked unmarkedVector)
        firstSelected secondSelected
        (numericCycleRemainderProfile unmarked unmarkedVector) (numericCycleRemainderProfile unmarked unmarkedVector)
        firstRemainder secondRemainder rfl sameSelected rfl sameRemainder inventory)

set_option maxHeartbeats 2000000 in
theorem numeric_marked_reachable_arithmetic_vector_recurrence (unmarked marked : NumericCycleProfile) (inventory : Nat → Nat) :
    numericEquivariantMarkedReachableTable unmarked marked inventory =
      numericEquivariantMarkedAcyclicTable unmarked marked inventory *
        numericPoolInventoryKernel (actualPermutationNumericProfile unitListing sourceRootPoolPermutation)
          (numericCycleProfileSum unmarked marked) inventory -
      ((numericCycleVectorArithmeticListing unmarked).elements.map (fun unmarkedVector =>
        numericCycleSelectionBinomial unmarked unmarkedVector *
          ((numericCycleVectorArithmeticListing marked).elements.map (fun markedVector =>
            numericCycleSelectionBinomial marked markedVector *
              numericMarkedReachedInventoryConvolution
                (numericCycleSelectedProfile unmarked unmarkedVector) (numericCycleSelectedProfile marked markedVector)
                (numericCycleRemainderProfile unmarked unmarkedVector) (numericCycleRemainderProfile marked markedVector) inventory)).sum)).sum := by
  have recurrence := numeric_marked_reachable_profile_selection_recurrence unmarked marked inventory
  change numericEquivariantMarkedReachableTable unmarked marked inventory =
    numericEquivariantMarkedAcyclicTable unmarked marked inventory *
      numericPoolInventoryKernel (actualPermutationNumericProfile unitListing sourceRootPoolPermutation)
        (numericCycleProfileSum unmarked marked) inventory -
      ((invariantPredicateListing (numericMarkedProfileVertexListing unmarked marked)
        (numericMarkedProfilePermutation unmarked marked)).elements.map (numericMarkedSupportInventoryWeight unmarked marked inventory)).sum at recurrence
  rw [numeric_marked_support_inventory_weight_pair_sum, numeric_marked_pair_support_vector_sum] at recurrence
  exact recurrence

end ReducibleFlow.Formal

