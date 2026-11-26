module
public import NumericCoReachedInventoryConvolution
public import NumericInvariantVectorSummation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe p
variable {V : Type} {P : Type p}

theorem numeric_coreached_inventory_coefficient_profile_invariant
    (firstSelected secondSelected firstRemainder secondRemainder : NumericCycleProfile)
    (_sameSelected : firstSelected.multiplicity = secondSelected.multiplicity)
    (sameRemainder : firstRemainder.multiplicity = secondRemainder.multiplicity)
    (inventory leftInventory rightInventory : Nat → Nat) :
    numericCoReachedInventoryCoefficient firstSelected firstRemainder inventory leftInventory rightInventory =
      numericCoReachedInventoryCoefficient secondSelected secondRemainder inventory leftInventory rightInventory := by
  unfold numericCoReachedInventoryCoefficient
  rw [numeric_cycle_profile_weight_invariant firstRemainder secondRemainder sameRemainder]

theorem numeric_coreached_inventory_convolution_profile_invariant
    (firstPool secondPool firstSelected secondSelected firstRemainder secondRemainder : NumericCycleProfile)
    (samePool : firstPool.multiplicity = secondPool.multiplicity)
    (sameSelected : firstSelected.multiplicity = secondSelected.multiplicity)
    (sameRemainder : firstRemainder.multiplicity = secondRemainder.multiplicity) (inventory : Nat → Nat) :
    numericCoReachedInventoryConvolution firstPool firstSelected firstRemainder inventory =
      numericCoReachedInventoryConvolution secondPool secondSelected secondRemainder inventory := by
  let firstWeight := fun leftInventory rightInventory : Nat → Nat =>
    (numericEquivariantCoReachSinkTable firstPool firstSelected leftInventory : Int) *
      (numericEquivariantReachableTable (numericCycleProfileSum firstPool firstSelected) firstRemainder rightInventory : Int) *
        numericCoReachedInventoryCoefficient firstSelected firstRemainder inventory leftInventory rightInventory
  let secondWeight := fun leftInventory rightInventory : Nat → Nat =>
    (numericEquivariantCoReachSinkTable secondPool secondSelected leftInventory : Int) *
      (numericEquivariantReachableTable (numericCycleProfileSum secondPool secondSelected) secondRemainder rightInventory : Int) *
        numericCoReachedInventoryCoefficient secondSelected secondRemainder inventory leftInventory rightInventory
  have sumPools : (numericCycleProfileSum firstPool firstSelected).multiplicity =
      (numericCycleProfileSum secondPool secondSelected).multiplicity := by
    funext length
    change firstPool.multiplicity length + firstSelected.multiplicity length =
      secondPool.multiplicity length + secondSelected.multiplicity length
    rw [samePool, sameSelected]
  have terms : ∀ leftInventory rightInventory, firstWeight leftInventory rightInventory = secondWeight leftInventory rightInventory := by
    intro leftInventory rightInventory
    dsimp only [firstWeight, secondWeight]
    have left := congrArg (fun count : Nat => (count : Int))
      (numeric_equivariant_coreach_sink_table_profile_invariant firstPool secondPool firstSelected secondSelected
        samePool sameSelected leftInventory)
    have right := congrArg (fun count : Nat => (count : Int))
      (numeric_equivariant_reachable_table_profile_invariant
        (numericCycleProfileSum firstPool firstSelected) (numericCycleProfileSum secondPool secondSelected)
        firstRemainder secondRemainder sumPools sameRemainder rightInventory)
    have coefficient := numeric_coreached_inventory_coefficient_profile_invariant
      firstSelected secondSelected firstRemainder secondRemainder sameSelected sameRemainder inventory leftInventory rightInventory
    exact congr (congrArg Int.mul (congr (congrArg Int.mul left) right)) coefficient
  have inner : ∀ leftInventory, numericInventorySum firstRemainder (firstWeight leftInventory) =
      numericInventorySum secondRemainder (secondWeight leftInventory) := by
    intro leftInventory
    exact (congrArg (numericInventorySum firstRemainder) (funext (terms leftInventory))).trans
      (numeric_inventory_sum_profile_invariant firstRemainder secondRemainder sameRemainder (secondWeight leftInventory))
  exact (congrArg (numericInventorySum firstSelected) (funext inner)).trans
    (numeric_inventory_sum_profile_invariant firstSelected secondSelected sameSelected
      (fun leftInventory => numericInventorySum secondRemainder (secondWeight leftInventory)))

theorem actual_numeric_coreach_sink_selection_recurrence (pools : FiniteListing P) (pool : LabelIso P P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (inventory : Nat → Nat) :
    (numericEquivariantCoReachSinkTable (actualPermutationNumericProfile pools pool)
      (actualPermutationNumericProfile vertices permutation) inventory : Int) =
      (2 ^ numericCycleProfileCycleCount (actualPermutationNumericProfile vertices permutation) : Nat) *
        (numericEquivariantReachableTable (actualPermutationNumericProfile pools pool)
          (actualPermutationNumericProfile vertices permutation) inventory : Int) -
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        numericCoReachedInventoryConvolution (actualPermutationNumericProfile pools pool)
          (actualMarkedNumericProfile vertices permutation selected)
          (actualUnmarkedNumericProfile vertices permutation selected) inventory)).sum := by
  have recurrence := equivariant_coreach_sink_inventory_convolution pools pool vertices permutation inventory
  rw [actual_equivariant_coreach_sink_table_numeric pools pool vertices permutation inventory,
    actual_equivariant_reachable_table_numeric pools pool vertices permutation inventory] at recurrence
  have cycles := actual_numeric_cycle_profile_cycle_count vertices permutation
  change numericCycleProfileCycleCount (actualPermutationNumericProfile vertices permutation) =
    (quotientListing vertices (permutationOrbitSetoid permutation)).elements.length at cycles
  rw [← cycles] at recurrence
  exact recurrence.trans (congrArg (fun number : Int =>
    (2 ^ numericCycleProfileCycleCount (actualPermutationNumericProfile vertices permutation) : Nat) *
      (numericEquivariantReachableTable (actualPermutationNumericProfile pools pool)
        (actualPermutationNumericProfile vertices permutation) inventory : Int) - number)
    (congrArg List.sum (List.map_congr_left (fun selected _ =>
      equivariant_coreached_inventory_convolution_numeric pools pool vertices permutation selected inventory))))

theorem numeric_coreach_sink_profile_selection_recurrence (pools profile : NumericCycleProfile)
    (inventory : Nat → Nat) :
    (numericEquivariantCoReachSinkTable pools profile inventory : Int) =
      (2 ^ numericCycleProfileCycleCount profile : Nat) *
        (numericEquivariantReachableTable pools profile inventory : Int) -
      ((invariantPredicateListing (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)).elements.map
        (fun selected => numericCoReachedInventoryConvolution pools
          (actualMarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) selected)
          (actualUnmarkedNumericProfile (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) selected)
          inventory)).sum := by
  let poolVertices := numericCycleProfileVertexListing pools
  let pool := numericCycleProfilePermutation pools
  let vertices := numericCycleProfileVertexListing profile
  let permutation := numericCycleProfilePermutation profile
  let actualPool := actualPermutationNumericProfile poolVertices pool
  let actualProfile := actualPermutationNumericProfile vertices permutation
  have samePool : actualPool.multiplicity = pools.multiplicity := numeric_cycle_profile_permutation_inventory pools
  have sameProfile : actualProfile.multiplicity = profile.multiplicity := numeric_cycle_profile_permutation_inventory profile
  have eCount := numeric_equivariant_coreach_sink_table_profile_invariant actualPool pools actualProfile profile
    samePool sameProfile inventory
  have aCount := numeric_equivariant_reachable_table_profile_invariant actualPool pools actualProfile profile
    samePool sameProfile inventory
  have cycles := numeric_cycle_profile_cycle_count_invariant actualProfile profile sameProfile
  have recurrence := actual_numeric_coreach_sink_selection_recurrence poolVertices pool vertices permutation inventory
  change (numericEquivariantCoReachSinkTable actualPool actualProfile inventory : Int) =
    (2 ^ numericCycleProfileCycleCount actualProfile : Nat) *
      (numericEquivariantReachableTable actualPool actualProfile inventory : Int) -
    ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
      numericCoReachedInventoryConvolution actualPool
        (actualMarkedNumericProfile vertices permutation selected) (actualUnmarkedNumericProfile vertices permutation selected)
        inventory)).sum at recurrence
  rw [eCount, aCount, cycles] at recurrence
  exact recurrence.trans (congrArg (fun number : Int =>
    (2 ^ numericCycleProfileCycleCount profile : Nat) * (numericEquivariantReachableTable pools profile inventory : Int) - number)
    (congrArg List.sum (List.map_congr_left (fun selected _ =>
      numeric_coreached_inventory_convolution_profile_invariant actualPool pools
        (actualMarkedNumericProfile vertices permutation selected) (actualMarkedNumericProfile vertices permutation selected)
        (actualUnmarkedNumericProfile vertices permutation selected) (actualUnmarkedNumericProfile vertices permutation selected)
        samePool rfl rfl inventory))))

/-- The displayed equivariant E recurrence: the complete proper-support
sum is grouped by cycle-selection vectors, with exact binomial counts.
The augmented feeder profile is the original profile plus the selected
vertex cycles, and full selections vanish before any recursive lookup. -/
theorem numeric_coreach_sink_arithmetic_vector_recurrence (pools profile : NumericCycleProfile)
    (inventory : Nat → Nat) :
    (numericEquivariantCoReachSinkTable pools profile inventory : Int) =
      (2 ^ numericCycleProfileCycleCount profile : Nat) * (numericEquivariantReachableTable pools profile inventory : Int) -
      ((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
        numericCycleSelectionBinomial profile vector *
          numericCoReachedInventoryConvolution pools (numericCycleSelectedProfile profile vector)
            (numericCycleRemainderProfile profile vector) inventory)).sum := by
  have recurrence := numeric_coreach_sink_profile_selection_recurrence pools profile inventory
  have grouped := numeric_invariant_profile_vector_sum profile
    (fun selected remainder => numericCoReachedInventoryConvolution pools selected remainder inventory)
    (by
      intro firstSelected secondSelected firstRemainder secondRemainder sameSelected sameRemainder
      exact numeric_coreached_inventory_convolution_profile_invariant pools pools firstSelected secondSelected
        firstRemainder secondRemainder rfl sameSelected sameRemainder inventory)
  rw [grouped] at recurrence
  exact recurrence

end ReducibleFlow.Formal

