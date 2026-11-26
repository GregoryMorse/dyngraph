module
public import EquivariantProperReachedInventoryCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

theorem equivariant_partition_pool_full_proper_count (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    finiteCardinality ⟨equivariantPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) poolPermutation⟩ =
      EquivariantPartitionReachableCoreNumber pools poolPermutation vertices partition +
        EquivariantPartitionProperReachedCoreNumber pools poolPermutation vertices partition :=
  (equivariant_pool_header_full_proper_split pools vertices (quotientListing vertices partition.val)
    (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) poolPermutation (fun _ => rfl)).trans
    (congrArg (fun count => EquivariantPartitionReachableCoreNumber pools poolPermutation vertices partition + count)
      (equivariant_partition_proper_reached_factor_sum pools poolPermutation vertices partition).symm)

theorem equivariant_pooled_inventory_full_proper_count (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :
    EquivariantPooledInventoryNumber pools poolPermutation vertices permutation inventory =
      EquivariantReachableInventoryNumber pools poolPermutation vertices permutation inventory +
        EquivariantProperReachedInventoryNumber pools poolPermutation vertices permutation inventory := by
  rw [equivariant_pooled_inventory_count_sum, equivariant_reachable_inventory_count_sum,
    equivariant_proper_reached_inventory_count_sum]
  refine (congrArg List.sum (List.map_congr_left ?_)).trans (sum_map_add_weights _ _ _)
  intro partition _
  by_cases same : PartitionBlockOrbitInventory vertices partition = inventory
  · rw [if_pos same, if_pos same, if_pos same,
      equivariant_partition_pool_full_proper_count pools poolPermutation vertices partition, Nat.mul_add]
  · rw [if_neg same, if_neg same, if_neg same, Nat.zero_add]

/-- Actual pool-reachable decorated configuration counts satisfy the
inventory subtraction recurrence. The subtracted family is the literal
family with a proper reached block support, including the empty support. -/
theorem equivariant_reachable_inventory_subtraction (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :
    (EquivariantReachableInventoryNumber pools poolPermutation vertices permutation inventory : Int) =
      (EquivariantAcyclicInventoryNumber vertices permutation inventory : Int) *
        (2 ^ OrbitInventoryEdgeKernel pools.elements.length vertices.elements.length
          (PermutationOrbitInventory pools poolPermutation) inventory : Nat) -
        (EquivariantProperReachedInventoryNumber pools poolPermutation vertices permutation inventory : Int) := by
  have counted := equivariant_pooled_inventory_full_proper_count pools poolPermutation vertices permutation inventory
  rw [equivariant_pooled_inventory_kernel pools poolPermutation vertices permutation inventory] at counted
  have integer := congrArg (fun number : Nat => (number : Int)) counted
  rw [Int.natCast_add, Int.natCast_mul] at integer
  omega

end ReducibleFlow.Formal

