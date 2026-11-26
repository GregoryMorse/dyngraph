module
public import EquivariantEmptyHeaderCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

theorem equivariant_decorated_inventory_empty_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (empty : ∀ _ : V, False) (inventory : Nat → Nat) :
    EquivariantDecoratedInventoryNumber vertices permutation inventory =
      if inventory = emptyEquivariantInventory then 1 else 0 := by
  rw [equivariant_decorated_inventory_count_sum, empty_equivariant_partition_listing vertices permutation empty]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [partition_block_orbit_inventory_empty vertices _ empty, equivariant_partition_region_empty_count vertices _ empty]
  by_cases same : inventory = emptyEquivariantInventory
  · rw [if_pos same, if_pos same.symm]
  · rw [if_neg same, if_neg (Ne.symm same)]

theorem equivariant_acyclic_inventory_empty_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (empty : ∀ _ : V, False) (inventory : Nat → Nat) :
    EquivariantAcyclicInventoryNumber vertices permutation inventory =
      if inventory = emptyEquivariantInventory then 1 else 0 := by
  rw [equivariant_acyclic_inventory_count_sum, empty_equivariant_partition_listing vertices permutation empty]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [partition_block_orbit_inventory_empty vertices _ empty, equivariant_partition_region_empty_count vertices _ empty,
    equivariant_acyclic_header_empty_count vertices
      (quotientListing vertices (emptyEquivariantPartition permutation empty).val) _ permutation _
      (empty_setoid_quotient empty (emptyEquivariantPartition permutation empty).val)]
  simp only [Nat.one_mul]
  by_cases same : inventory = emptyEquivariantInventory
  · rw [if_pos same, if_pos same.symm]
  · rw [if_neg same, if_neg (Ne.symm same)]

theorem equivariant_reachable_inventory_empty_count (pools : FiniteListing P) (poolPermutation : LabelIso P P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (empty : ∀ _ : V, False) (inventory : Nat → Nat) :
    EquivariantReachableInventoryNumber pools poolPermutation vertices permutation inventory =
      if inventory = emptyEquivariantInventory then 1 else 0 := by
  rw [equivariant_reachable_inventory_count_sum, empty_equivariant_partition_listing vertices permutation empty]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [partition_block_orbit_inventory_empty vertices _ empty, equivariant_partition_region_empty_count vertices _ empty]
  unfold EquivariantPartitionReachableCoreNumber
  rw [equivariant_reachable_pool_header_empty_count pools vertices
    (quotientListing vertices (emptyEquivariantPartition permutation empty).val) _ permutation _ poolPermutation
    (empty_setoid_quotient empty (emptyEquivariantPartition permutation empty).val)]
  simp only [Nat.one_mul]
  by_cases same : inventory = emptyEquivariantInventory
  · rw [if_pos same, if_pos same.symm]
  · rw [if_neg same, if_neg (Ne.symm same)]

end ReducibleFlow.Formal

