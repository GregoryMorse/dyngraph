module
public import NumericInventoryFiniteSupport
public import BlockOrbitPeriodDecomposition
public import CyclePartitionModels

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def ArithmeticInventoryBound (bound : Nat) (inventory : Nat → Nat) : Prop :=
  inventory 0 = 0 ∧ (∀ length, bound < length → inventory length = 0) ∧
    ∀ length, inventory length ≤ bound

theorem nat_indicator_sum_length_bound {A : Type u} (population : List A) (tag : A → Nat) (length : Nat) :
    (population.map (fun value => if tag value = length then (1 : Nat) else 0)).sum ≤ population.length := by
  classical
  induction population with
  | nil => simp
  | cons value rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    split <;> omega

theorem permutation_orbit_inventory_multiplicity_bound (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) :
    PermutationOrbitInventory vertices permutation length ≤ vertices.elements.length :=
  Nat.le_trans (nat_indicator_sum_length_bound (permutationOrbitListing vertices permutation).elements
    (PermutationOrbitLength vertices permutation) length)
      (set_partition_block_listing_bound vertices (permutationOrbitSetoid permutation))

theorem permutation_orbit_inventory_above_carrier (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (above : vertices.elements.length < length) :
    PermutationOrbitInventory vertices permutation length = 0 := by
  classical
  unfold PermutationOrbitInventory
  have entries :
      (permutationOrbitListing vertices permutation).elements.map
        (fun orbit => if PermutationOrbitLength vertices permutation orbit = length then (1 : Nat) else 0) =
      (permutationOrbitListing vertices permutation).elements.map (fun _ => 0) :=
    List.map_congr_left (fun orbit _ => if_neg (show PermutationOrbitLength vertices permutation orbit ≠ length from by
      have bounded := finite_permutation_orbit_length_bounded vertices permutation orbit
      omega))
  exact (congrArg List.sum entries).trans (sum_map_zero_weights _)

theorem partition_block_inventory_arithmetic_bound (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    ArithmeticInventoryBound vertices.elements.length (PartitionBlockOrbitInventory vertices partition) := by
  have blockBound := set_partition_block_listing_bound vertices partition.val
  refine ⟨partition_block_orbit_inventory_zero vertices partition, ?_, ?_⟩
  · intro length above
    exact permutation_orbit_inventory_above_carrier (quotientListing vertices partition.val)
      (equivariantPartitionBlockPermutation partition) length (Nat.lt_of_le_of_lt blockBound above)
  · intro length
    exact Nat.le_trans (permutation_orbit_inventory_multiplicity_bound (quotientListing vertices partition.val)
      (equivariantPartitionBlockPermutation partition) length) blockBound

theorem numeric_inventory_support_arithmetic_bound (profile : NumericCycleProfile) (inventory : Nat → Nat)
    (member : inventory ∈ numericInventorySupport profile) :
    ArithmeticInventoryBound (numericCycleProfileWeight profile) inventory := by
  obtain ⟨partition, same⟩ := (numeric_inventory_mem_support profile inventory).mp member
  have bounded := partition_block_inventory_arithmetic_bound (numericCycleProfileVertexListing profile) partition
  rw [same, numeric_cycle_profile_vertex_weight] at bounded
  exact bounded

theorem partition_block_inventory_integer_partition_bound (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    ∃ size : Nat, size ≤ vertices.elements.length ∧
      ∃ parts : CyclePartition size, parts.val = PartitionBlockOrbitInventory vertices partition :=
  ⟨(quotientListing vertices partition.val).elements.length,
    set_partition_block_listing_bound vertices partition.val,
    actualCyclePartition (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition), rfl⟩

theorem numeric_inventory_support_integer_partition_bound (profile : NumericCycleProfile) (inventory : Nat → Nat)
    (member : inventory ∈ numericInventorySupport profile) :
    ∃ size : Nat, size ≤ numericCycleProfileWeight profile ∧
      ∃ parts : CyclePartition size, parts.val = inventory := by
  obtain ⟨partition, same⟩ := (numeric_inventory_mem_support profile inventory).mp member
  obtain ⟨size, bounded, parts, exactInventory⟩ :=
    partition_block_inventory_integer_partition_bound (numericCycleProfileVertexListing profile) partition
  rw [numeric_cycle_profile_vertex_weight] at bounded
  exact ⟨size, bounded, parts, exactInventory.trans same⟩

theorem numeric_block_table_outside_arithmetic_bound (profile : NumericCycleProfile) (inventory : Nat → Nat)
    (outside : ¬ ArithmeticInventoryBound (numericCycleProfileWeight profile) inventory) :
    numericEquivariantBlockTable profile inventory = 0 :=
  numeric_equivariant_block_table_outside_support profile inventory
    (fun member => outside (numeric_inventory_support_arithmetic_bound profile inventory member))

theorem numeric_acyclic_table_outside_arithmetic_bound (profile : NumericCycleProfile) (inventory : Nat → Nat)
    (outside : ¬ ArithmeticInventoryBound (numericCycleProfileWeight profile) inventory) :
    numericEquivariantAcyclicTable profile inventory = 0 :=
  numeric_equivariant_acyclic_table_outside_support profile inventory
    (fun member => outside (numeric_inventory_support_arithmetic_bound profile inventory member))

theorem numeric_reachable_table_outside_arithmetic_bound (pools profile : NumericCycleProfile)
    (inventory : Nat → Nat) (outside : ¬ ArithmeticInventoryBound (numericCycleProfileWeight profile) inventory) :
    numericEquivariantReachableTable pools profile inventory = 0 :=
  numeric_equivariant_reachable_table_outside_support pools profile inventory
    (fun member => outside (numeric_inventory_support_arithmetic_bound profile inventory member))

end ReducibleFlow.Formal

