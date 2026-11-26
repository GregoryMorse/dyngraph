module
public import NumericFixedHeaderSelectionRecurrences

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

variable {V : Type}

open Classical

noncomputable def numericMarkedReachedInventoryCoefficient
    (leftUnmarked leftMarked rightUnmarked rightMarked : NumericCycleProfile)
    (inventory leftInventory rightInventory : Nat → Nat) : Int :=
  if numericCycleProfileWeight rightUnmarked + numericCycleProfileWeight rightMarked = 0 then 0 else
    if addOrbitInventories leftInventory rightInventory = inventory then
      (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight rightUnmarked)
        (numericCycleProfileWeight leftUnmarked + numericCycleProfileWeight leftMarked)
        rightUnmarked.multiplicity leftInventory : Nat)
    else 0

noncomputable def numericMarkedReachedInventoryConvolution
    (leftUnmarked leftMarked rightUnmarked rightMarked : NumericCycleProfile) (inventory : Nat → Nat) : Int :=
  numericMarkedSaturatedInventorySum leftUnmarked leftMarked (fun leftInventory =>
    numericMarkedSaturatedInventorySum rightUnmarked rightMarked (fun rightInventory =>
      numericEquivariantMarkedReachableTable leftUnmarked leftMarked leftInventory *
        numericEquivariantMarkedAcyclicTable rightUnmarked rightMarked rightInventory *
          numericMarkedReachedInventoryCoefficient leftUnmarked leftMarked rightUnmarked rightMarked
            inventory leftInventory rightInventory))

theorem equivariant_marked_reached_coefficient_numeric (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marks support : InvariantPredicate permutation)
    (inventory leftInventory rightInventory : Nat → Nat) :
    equivariantInventoryMarkedReachedCoefficient vertices permutation marks support inventory leftInventory rightInventory =
      numericMarkedReachedInventoryCoefficient
        (actualUnmarkedNumericProfile (subtypeListing vertices support.val) (invariantSubsetPermutation permutation support)
          (invariantPredicateRestriction permutation support marks))
        (actualMarkedNumericProfile (subtypeListing vertices support.val) (invariantSubsetPermutation permutation support)
          (invariantPredicateRestriction permutation support marks))
        (actualUnmarkedNumericProfile (subtypeListing vertices (fun vertex => ¬ support.val vertex))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support))
          (invariantPredicateRestriction permutation (complementInvariantPredicate permutation support) marks))
        (actualMarkedNumericProfile (subtypeListing vertices (fun vertex => ¬ support.val vertex))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support))
          (invariantPredicateRestriction permutation (complementInvariantPredicate permutation support) marks))
        inventory leftInventory rightInventory := by
  let rightVertices := subtypeListing vertices (fun vertex => ¬ support.val vertex)
  let rightPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation support)
  let rightMarks := invariantPredicateRestriction permutation (complementInvariantPredicate permutation support) marks
  have zeroIff : support = allInvariantPredicate permutation ↔ rightVertices.elements.length = 0 := by
    have count : numericCycleProfileWeight (actualUnmarkedNumericProfile vertices permutation support) =
        rightVertices.elements.length := actual_permutation_numeric_profile_weight _ _
    exact (invariant_selection_full_iff_zero_remainder vertices permutation support).trans (by rw [count])
  unfold equivariantInventoryMarkedReachedCoefficient numericMarkedReachedInventoryCoefficient
  rw [actual_marked_pair_numeric_weight rightVertices rightPermutation rightMarks]
  by_cases full : support = allInvariantPredicate permutation
  · rw [if_pos full, if_pos (zeroIff.mp full)]
  · have nonzero : rightVertices.elements.length ≠ 0 := fun zero => full (zeroIff.mpr zero)
    rw [if_neg full, if_neg nonzero]
    rw [actual_marked_pair_numeric_weight]
    unfold actualUnmarkedNumericProfile invariantPredicateRestriction equivariantMarkedUnreachedTailPredicate
      complementInvariantPredicate
    simp only [actual_permutation_numeric_profile_weight, actual_permutation_numeric_profile_inventory]

theorem equivariant_marked_reached_inventory_convolution_numeric (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marks support : InvariantPredicate permutation) (inventory : Nat → Nat) :
    equivariantMarkedReachedInventoryConvolution unitListing sourceRootPoolPermutation vertices permutation marks support inventory =
      numericMarkedReachedInventoryConvolution
        (actualUnmarkedNumericProfile (subtypeListing vertices support.val) (invariantSubsetPermutation permutation support)
          (invariantPredicateRestriction permutation support marks))
        (actualMarkedNumericProfile (subtypeListing vertices support.val) (invariantSubsetPermutation permutation support)
          (invariantPredicateRestriction permutation support marks))
        (actualUnmarkedNumericProfile (subtypeListing vertices (fun vertex => ¬ support.val vertex))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support))
          (invariantPredicateRestriction permutation (complementInvariantPredicate permutation support) marks))
        (actualMarkedNumericProfile (subtypeListing vertices (fun vertex => ¬ support.val vertex))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support))
          (invariantPredicateRestriction permutation (complementInvariantPredicate permutation support) marks)) inventory := by
  let leftVertices := subtypeListing vertices support.val
  let rightVertices := subtypeListing vertices (fun vertex => ¬ support.val vertex)
  let leftPermutation := invariantSubsetPermutation permutation support
  let rightPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation support)
  let leftMarks := invariantPredicateRestriction permutation support marks
  let rightMarks := invariantPredicateRestriction permutation (complementInvariantPredicate permutation support) marks
  let leftUnmarked := actualUnmarkedNumericProfile leftVertices leftPermutation leftMarks
  let leftMarked := actualMarkedNumericProfile leftVertices leftPermutation leftMarks
  let rightUnmarked := actualUnmarkedNumericProfile rightVertices rightPermutation rightMarks
  let rightMarked := actualMarkedNumericProfile rightVertices rightPermutation rightMarks
  let weight := fun leftInventory rightInventory : Nat → Nat =>
    numericEquivariantMarkedReachableTable leftUnmarked leftMarked leftInventory *
      numericEquivariantMarkedAcyclicTable rightUnmarked rightMarked rightInventory *
        numericMarkedReachedInventoryCoefficient leftUnmarked leftMarked rightUnmarked rightMarked
          inventory leftInventory rightInventory
  have values := congrArg List.sum (List.map_congr_left
    (l := (equivariantMarkedPartitionInventorySupportListing leftVertices leftPermutation leftMarks).elements)
    (fun leftInventory _ => congrArg List.sum (List.map_congr_left
      (l := (equivariantMarkedPartitionInventorySupportListing rightVertices rightPermutation rightMarks).elements)
      (fun rightInventory _ => by
        have leftCount := actual_equivariant_marked_reachable_table_numeric leftVertices leftPermutation leftMarks leftInventory.val
        have rightCount := actual_equivariant_marked_acyclic_table_numeric rightVertices rightPermutation rightMarks rightInventory.val
        have coefficient := equivariant_marked_reached_coefficient_numeric vertices permutation marks support inventory
          leftInventory.val rightInventory.val
        exact congr (congrArg Int.mul (congr (congrArg Int.mul leftCount) rightCount)) coefficient))))
  have rightSums := congrArg List.sum (List.map_congr_left
    (l := (equivariantMarkedPartitionInventorySupportListing leftVertices leftPermutation leftMarks).elements)
    (fun leftInventory _ => actual_numeric_marked_saturated_inventory_sum_model rightVertices rightPermutation rightMarks
      (weight leftInventory.val)))
  have leftSum := actual_numeric_marked_saturated_inventory_sum_model leftVertices leftPermutation leftMarks
    (fun leftInventory => numericMarkedSaturatedInventorySum rightUnmarked rightMarked (weight leftInventory))
  exact values.trans (rightSums.trans leftSum)

theorem actual_numeric_marked_reachable_selection_recurrence (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marks : InvariantPredicate permutation) (inventory : Nat → Nat) :
    numericEquivariantMarkedReachableTable (actualUnmarkedNumericProfile vertices permutation marks)
        (actualMarkedNumericProfile vertices permutation marks) inventory =
      numericEquivariantMarkedAcyclicTable (actualUnmarkedNumericProfile vertices permutation marks)
          (actualMarkedNumericProfile vertices permutation marks) inventory *
        numericPoolInventoryKernel (actualPermutationNumericProfile unitListing sourceRootPoolPermutation)
          (actualPermutationNumericProfile vertices permutation) inventory -
      ((invariantPredicateListing vertices permutation).elements.map (fun support =>
        numericMarkedReachedInventoryConvolution
          (actualUnmarkedNumericProfile (subtypeListing vertices support.val) (invariantSubsetPermutation permutation support)
            (invariantPredicateRestriction permutation support marks))
          (actualMarkedNumericProfile (subtypeListing vertices support.val) (invariantSubsetPermutation permutation support)
            (invariantPredicateRestriction permutation support marks))
          (actualUnmarkedNumericProfile (subtypeListing vertices (fun vertex => ¬ support.val vertex))
            (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support))
            (invariantPredicateRestriction permutation (complementInvariantPredicate permutation support) marks))
          (actualMarkedNumericProfile (subtypeListing vertices (fun vertex => ¬ support.val vertex))
            (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support))
            (invariantPredicateRestriction permutation (complementInvariantPredicate permutation support) marks)) inventory)).sum := by
  have supports := congrArg List.sum (List.map_congr_left
    (l := (invariantPredicateListing vertices permutation).elements) (fun support _ =>
      equivariant_marked_reached_inventory_convolution_numeric vertices permutation marks support inventory))
  have recurrence := equivariant_marked_reachable_inventory_convolution unitListing sourceRootPoolPermutation
    vertices permutation marks inventory
  rw [actual_equivariant_marked_reachable_table_numeric vertices permutation marks inventory,
    actual_equivariant_marked_acyclic_table_numeric vertices permutation marks inventory,
    actual_pool_inventory_kernel_numeric unitListing sourceRootPoolPermutation vertices permutation inventory,
    supports] at recurrence
  exact recurrence

end ReducibleFlow.Formal

