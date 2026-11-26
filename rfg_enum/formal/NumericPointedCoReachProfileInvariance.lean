module
public import NumericPointedCoReachedInventoryConvolution
public import NumericInvariantVectorSummation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe p
variable {V : Type} {P : Type p}

theorem numeric_pointed_coreach_table_profile_invariant
    (firstPool secondPool firstUnmarked secondUnmarked : NumericCycleProfile)
    (samePool : firstPool.multiplicity = secondPool.multiplicity)
    (sameUnmarked : firstUnmarked.multiplicity = secondUnmarked.multiplicity)
    (inventory : Nat → Nat) :
    numericPointedCoReachTable firstPool firstUnmarked inventory =
      numericPointedCoReachTable secondPool secondUnmarked inventory := by
  have poolCount := equivariant_coreach_pointed_inventory_number_pool_relabel
    (numericCycleProfileVertexListing firstPool) (numericCycleProfileVertexListing secondPool)
    (numericCycleProfileSourceLabels (numericCycleProfileVertexListing firstPool) (numericCycleProfilePermutation firstPool)
      secondPool ((numeric_cycle_profile_permutation_inventory firstPool).trans samePool))
    (numericCycleProfilePermutation firstPool) (numericCycleProfilePermutation secondPool)
    (numeric_cycle_profile_source_labels_commutes (numericCycleProfileVertexListing firstPool)
      (numericCycleProfilePermutation firstPool) secondPool
      ((numeric_cycle_profile_permutation_inventory firstPool).trans samePool))
    (optionListing (numericCycleProfileVertexListing firstUnmarked))
    (protectedOptionLabels (numericCycleProfilePermutation firstUnmarked)) none inventory
  exact poolCount.trans (numeric_pointed_coreach_option_vertex_model secondPool
    (numericCycleProfileVertexListing firstUnmarked) (numericCycleProfilePermutation firstUnmarked)
    secondUnmarked ((numeric_cycle_profile_permutation_inventory firstUnmarked).trans sameUnmarked) inventory)

theorem numeric_pointed_coreached_inventory_coefficient_profile_invariant
    (firstSelected secondSelected firstRemainder secondRemainder : NumericCycleProfile)
    (_sameSelected : firstSelected.multiplicity = secondSelected.multiplicity)
    (sameRemainder : firstRemainder.multiplicity = secondRemainder.multiplicity)
    (inventory leftInventory rightInventory : Nat → Nat) :
    numericPointedCoReachedInventoryCoefficient firstSelected firstRemainder inventory leftInventory rightInventory =
      numericPointedCoReachedInventoryCoefficient secondSelected secondRemainder inventory leftInventory rightInventory := by
  unfold numericPointedCoReachedInventoryCoefficient
  rw [numeric_cycle_profile_weight_invariant firstRemainder secondRemainder sameRemainder]

theorem numeric_pointed_coreached_inventory_convolution_profile_invariant
    (firstPool secondPool firstSelected secondSelected firstRemainder secondRemainder : NumericCycleProfile)
    (samePool : firstPool.multiplicity = secondPool.multiplicity)
    (sameSelected : firstSelected.multiplicity = secondSelected.multiplicity)
    (sameRemainder : firstRemainder.multiplicity = secondRemainder.multiplicity) (inventory : Nat → Nat) :
    numericPointedCoReachedInventoryConvolution firstPool firstSelected firstRemainder inventory =
      numericPointedCoReachedInventoryConvolution secondPool secondSelected secondRemainder inventory := by
  let firstWeight := fun leftInventory rightInventory : Nat → Nat =>
    (numericPointedCoReachTable firstPool (numericCycleProfileRemoveUnit firstSelected) leftInventory : Int) *
      (numericEquivariantReachableTable (numericCycleProfileSum firstPool firstSelected) firstRemainder rightInventory : Int) *
        numericPointedCoReachedInventoryCoefficient firstSelected firstRemainder inventory leftInventory rightInventory
  let secondWeight := fun leftInventory rightInventory : Nat → Nat =>
    (numericPointedCoReachTable secondPool (numericCycleProfileRemoveUnit secondSelected) leftInventory : Int) *
      (numericEquivariantReachableTable (numericCycleProfileSum secondPool secondSelected) secondRemainder rightInventory : Int) *
        numericPointedCoReachedInventoryCoefficient secondSelected secondRemainder inventory leftInventory rightInventory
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
      (numeric_pointed_coreach_table_profile_invariant firstPool secondPool
        (numericCycleProfileRemoveUnit firstSelected) (numericCycleProfileRemoveUnit secondSelected)
        samePool (congrArg (fun multiplicity => removeOrbitInventory multiplicity 1) sameSelected) leftInventory)
    have right := congrArg (fun count : Nat => (count : Int))
      (numeric_equivariant_reachable_table_profile_invariant
        (numericCycleProfileSum firstPool firstSelected) (numericCycleProfileSum secondPool secondSelected)
        firstRemainder secondRemainder sumPools sameRemainder rightInventory)
    have coefficient := numeric_pointed_coreached_inventory_coefficient_profile_invariant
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


end ReducibleFlow.Formal

