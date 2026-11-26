module
public import NumericCycleSelectionRealization

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem numeric_cycle_profile_weight_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) : numericCycleProfileWeight first = numericCycleProfileWeight second := by
  let labels := numericCycleProfileSourceLabels (numericCycleProfileVertexListing first) (numericCycleProfilePermutation first)
    second ((numeric_cycle_profile_permutation_inventory first).trans same)
  have sizes := bijection_listing_length (numericCycleProfileVertexListing first) (numericCycleProfileVertexListing second)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact (numeric_cycle_profile_vertex_weight first).symm.trans (sizes.trans (numeric_cycle_profile_vertex_weight second))

theorem numeric_cycle_profile_cycle_count_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) :
    numericCycleProfileCycleCount first = numericCycleProfileCycleCount second := by
  unfold numericCycleProfileCycleCount
  rw [numeric_cycle_profile_weight_invariant first second same, same]

theorem numeric_source_inventory_coefficient_profile_invariant
    (firstSelected secondSelected firstRemainder secondRemainder : NumericCycleProfile)
    (sameSelected : firstSelected.multiplicity = secondSelected.multiplicity)
    (sameRemainder : firstRemainder.multiplicity = secondRemainder.multiplicity)
    (inventory leftInventory rightInventory : Nat → Nat) :
    numericSourceInventoryCoefficient firstSelected firstRemainder inventory leftInventory rightInventory =
      numericSourceInventoryCoefficient secondSelected secondRemainder inventory leftInventory rightInventory := by
  unfold numericSourceInventoryCoefficient
  rw [numeric_cycle_profile_weight_invariant firstSelected secondSelected sameSelected,
    numeric_cycle_profile_weight_invariant firstRemainder secondRemainder sameRemainder, sameSelected]

theorem numeric_source_inventory_convolution_profile_invariant
    (firstSelected secondSelected firstRemainder secondRemainder : NumericCycleProfile)
    (sameSelected : firstSelected.multiplicity = secondSelected.multiplicity)
    (sameRemainder : firstRemainder.multiplicity = secondRemainder.multiplicity) (inventory : Nat → Nat) :
    numericSourceInventoryConvolution firstSelected firstRemainder inventory =
      numericSourceInventoryConvolution secondSelected secondRemainder inventory := by
  let firstWeight := fun leftInventory rightInventory : Nat → Nat =>
    (numericEquivariantBlockTable firstSelected leftInventory : Int) *
      (numericEquivariantAcyclicTable firstRemainder rightInventory : Int) *
        numericSourceInventoryCoefficient firstSelected firstRemainder inventory leftInventory rightInventory
  let secondWeight := fun leftInventory rightInventory : Nat → Nat =>
    (numericEquivariantBlockTable secondSelected leftInventory : Int) *
      (numericEquivariantAcyclicTable secondRemainder rightInventory : Int) *
        numericSourceInventoryCoefficient secondSelected secondRemainder inventory leftInventory rightInventory
  have terms : ∀ leftInventory rightInventory, firstWeight leftInventory rightInventory = secondWeight leftInventory rightInventory := by
    intro leftInventory rightInventory
    dsimp only [firstWeight, secondWeight]
    have left := congrArg (fun count : Nat => (count : Int))
      (numeric_equivariant_block_table_profile_invariant firstSelected secondSelected sameSelected leftInventory)
    have right := congrArg (fun count : Nat => (count : Int))
      (numeric_equivariant_acyclic_table_profile_invariant firstRemainder secondRemainder sameRemainder rightInventory)
    have coefficient := numeric_source_inventory_coefficient_profile_invariant firstSelected secondSelected firstRemainder secondRemainder
      sameSelected sameRemainder inventory leftInventory rightInventory
    exact congr (congrArg Int.mul (congr (congrArg Int.mul left) right)) coefficient
  have inner : ∀ leftInventory, numericInventorySum firstRemainder (firstWeight leftInventory) =
      numericInventorySum secondRemainder (secondWeight leftInventory) := by
    intro leftInventory
    exact (congrArg (numericInventorySum firstRemainder) (funext (terms leftInventory))).trans
      (numeric_inventory_sum_profile_invariant firstRemainder secondRemainder sameRemainder (secondWeight leftInventory))
  exact (congrArg (numericInventorySum firstSelected) (funext inner)).trans
    (numeric_inventory_sum_profile_invariant firstSelected secondSelected sameSelected
      (fun leftInventory => numericInventorySum secondRemainder (secondWeight leftInventory)))

theorem numeric_reached_inventory_coefficient_profile_invariant
    (firstSelected secondSelected firstRemainder secondRemainder : NumericCycleProfile)
    (sameSelected : firstSelected.multiplicity = secondSelected.multiplicity)
    (sameRemainder : firstRemainder.multiplicity = secondRemainder.multiplicity)
    (inventory leftInventory rightInventory : Nat → Nat) :
    numericReachedInventoryCoefficient firstSelected firstRemainder inventory leftInventory rightInventory =
      numericReachedInventoryCoefficient secondSelected secondRemainder inventory leftInventory rightInventory := by
  unfold numericReachedInventoryCoefficient
  rw [numeric_cycle_profile_weight_invariant firstSelected secondSelected sameSelected,
    numeric_cycle_profile_weight_invariant firstRemainder secondRemainder sameRemainder, sameRemainder]

theorem numeric_reached_inventory_convolution_profile_invariant
    (firstPool secondPool firstSelected secondSelected firstRemainder secondRemainder : NumericCycleProfile)
    (samePool : firstPool.multiplicity = secondPool.multiplicity)
    (sameSelected : firstSelected.multiplicity = secondSelected.multiplicity)
    (sameRemainder : firstRemainder.multiplicity = secondRemainder.multiplicity) (inventory : Nat → Nat) :
    numericReachedInventoryConvolution firstPool firstSelected firstRemainder inventory =
      numericReachedInventoryConvolution secondPool secondSelected secondRemainder inventory := by
  let firstWeight := fun leftInventory rightInventory : Nat → Nat =>
    (numericEquivariantReachableTable firstPool firstSelected leftInventory : Int) *
      (numericEquivariantAcyclicTable firstRemainder rightInventory : Int) *
        numericReachedInventoryCoefficient firstSelected firstRemainder inventory leftInventory rightInventory
  let secondWeight := fun leftInventory rightInventory : Nat → Nat =>
    (numericEquivariantReachableTable secondPool secondSelected leftInventory : Int) *
      (numericEquivariantAcyclicTable secondRemainder rightInventory : Int) *
        numericReachedInventoryCoefficient secondSelected secondRemainder inventory leftInventory rightInventory
  have terms : ∀ leftInventory rightInventory, firstWeight leftInventory rightInventory = secondWeight leftInventory rightInventory := by
    intro leftInventory rightInventory
    dsimp only [firstWeight, secondWeight]
    have left := congrArg (fun count : Nat => (count : Int))
      (numeric_equivariant_reachable_table_profile_invariant firstPool secondPool firstSelected secondSelected
        samePool sameSelected leftInventory)
    have right := congrArg (fun count : Nat => (count : Int))
      (numeric_equivariant_acyclic_table_profile_invariant firstRemainder secondRemainder sameRemainder rightInventory)
    have coefficient := numeric_reached_inventory_coefficient_profile_invariant firstSelected secondSelected firstRemainder secondRemainder
      sameSelected sameRemainder inventory leftInventory rightInventory
    exact congr (congrArg Int.mul (congr (congrArg Int.mul left) right)) coefficient
  have inner : ∀ leftInventory, numericInventorySum firstRemainder (firstWeight leftInventory) =
      numericInventorySum secondRemainder (secondWeight leftInventory) := by
    intro leftInventory
    exact (congrArg (numericInventorySum firstRemainder) (funext (terms leftInventory))).trans
      (numeric_inventory_sum_profile_invariant firstRemainder secondRemainder sameRemainder (secondWeight leftInventory))
  exact (congrArg (numericInventorySum firstSelected) (funext inner)).trans
    (numeric_inventory_sum_profile_invariant firstSelected secondSelected sameSelected
      (fun leftInventory => numericInventorySum secondRemainder (secondWeight leftInventory)))

theorem numeric_pool_inventory_kernel_profile_invariant (firstPool secondPool first second : NumericCycleProfile)
    (samePool : firstPool.multiplicity = secondPool.multiplicity) (same : first.multiplicity = second.multiplicity)
    (inventory : Nat → Nat) : numericPoolInventoryKernel firstPool first inventory = numericPoolInventoryKernel secondPool second inventory := by
  unfold numericPoolInventoryKernel
  rw [numeric_cycle_profile_weight_invariant firstPool secondPool samePool,
    numeric_cycle_profile_weight_invariant first second same, samePool]

end ReducibleFlow.Formal

