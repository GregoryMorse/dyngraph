module
public import NumericReachedInventoryConvolution

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

noncomputable def numericPoolInventoryKernel (pools vertices : NumericCycleProfile) (inventory : Nat → Nat) : Int :=
  (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight pools) (numericCycleProfileWeight vertices)
    pools.multiplicity inventory : Nat)

theorem actual_pool_inventory_kernel_numeric (pools : FiniteListing P) (poolPermutation : LabelIso P P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (inventory : Nat → Nat) :
    (2 ^ OrbitInventoryEdgeKernel pools.elements.length vertices.elements.length
      (PermutationOrbitInventory pools poolPermutation) inventory : Nat) =
        numericPoolInventoryKernel (actualPermutationNumericProfile pools poolPermutation)
          (actualPermutationNumericProfile vertices permutation) inventory := by
  unfold numericPoolInventoryKernel
  simp only [actual_permutation_numeric_profile_weight, actual_permutation_numeric_profile_inventory]

theorem nat_prefix_sum_empty_equivariant_inventory (bound : Nat) : NatPrefixSum bound emptyEquivariantInventory = 0 := by
  unfold NatPrefixSum
  exact sum_map_zero_weights (finListing bound).elements

theorem numeric_inventory_sum_zero_weights (profile : NumericCycleProfile) (weight : (Nat → Nat) → Int)
    (zero : ∀ inventory, weight inventory = 0) : numericInventorySum profile weight = 0 := by
  unfold numericInventorySum
  exact (congrArg List.sum (List.map_congr_left (fun inventory _ => zero inventory.val))).trans
    (sum_map_zero_integer (numericInventorySupportListing profile).elements)

theorem numeric_source_coefficient_zero_inventory (selected remainder : NumericCycleProfile)
    (inventory rightInventory : Nat → Nat) :
    numericSourceInventoryCoefficient selected remainder inventory emptyEquivariantInventory rightInventory = 0 := by
  unfold numericSourceInventoryCoefficient
  rw [nat_prefix_sum_empty_equivariant_inventory]
  simp [nonemptySourceSign]

theorem numeric_source_convolution_empty_selected (selected remainder : NumericCycleProfile)
    (zero : numericCycleProfileWeight selected = 0) (inventory : Nat → Nat) :
    numericSourceInventoryConvolution selected remainder inventory = 0 := by
  unfold numericSourceInventoryConvolution
  rw [numeric_inventory_sum_empty selected zero]
  apply numeric_inventory_sum_zero_weights remainder
  intro rightInventory
  rw [numeric_source_coefficient_zero_inventory, Int.mul_zero]

theorem numeric_reached_coefficient_zero_remainder (selected remainder : NumericCycleProfile)
    (zero : numericCycleProfileWeight remainder = 0) (inventory leftInventory rightInventory : Nat → Nat) :
    numericReachedInventoryCoefficient selected remainder inventory leftInventory rightInventory = 0 := by
  unfold numericReachedInventoryCoefficient
  rw [if_pos zero]

theorem numeric_reached_convolution_full_selected (pools selected remainder : NumericCycleProfile)
    (zero : numericCycleProfileWeight remainder = 0) (inventory : Nat → Nat) :
    numericReachedInventoryConvolution pools selected remainder inventory = 0 := by
  unfold numericReachedInventoryConvolution
  apply numeric_inventory_sum_zero_weights selected
  intro leftInventory
  apply numeric_inventory_sum_zero_weights remainder
  intro rightInventory
  rw [numeric_reached_coefficient_zero_remainder selected remainder zero, Int.mul_zero]

end ReducibleFlow.Formal

