module
public import EquivariantReachableInventoryConfigurations

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

abbrev EquivariantPooledInventoryConfiguration (vertices : FiniteListing V) (permutation : LabelIso V V)
    (poolPermutation : LabelIso P P) (inventory : Nat → Nat) :=
  EquivariantHeaderInventoryConfiguration vertices permutation
    (fun partition => EquivariantPoolHeaderGraph (Quotient.mk partition.val)
      permutation (equivariantPartitionBlockPermutation partition) poolPermutation) inventory

noncomputable def equivariantPooledInventoryConfigurationListing (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :
    FiniteListing (EquivariantPooledInventoryConfiguration vertices permutation poolPermutation inventory) :=
  equivariantHeaderInventoryConfigurationListing vertices permutation _
    (fun partition => equivariantPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) poolPermutation) inventory

noncomputable def EquivariantPooledInventoryNumber (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) : Nat :=
  finiteCardinality ⟨equivariantPooledInventoryConfigurationListing pools poolPermutation vertices permutation inventory⟩

theorem equivariant_pooled_inventory_count_sum (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :
    EquivariantPooledInventoryNumber pools poolPermutation vertices permutation inventory =
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        if PartitionBlockOrbitInventory vertices partition = inventory then
          EquivariantPartitionRegionNumber vertices partition *
            finiteCardinality ⟨equivariantPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
              (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) poolPermutation⟩ else 0)).sum :=
  equivariant_header_inventory_configuration_count vertices permutation _
    (fun partition => equivariantPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) poolPermutation) inventory

/-- The pooled A-table envelope is the actual D-table count times the
independent invariant pool-feeding kernel. The factor depends only on
the pool-cycle and block-cycle inventories, not on a partition chart. -/
theorem equivariant_pooled_inventory_kernel (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :
    EquivariantPooledInventoryNumber pools poolPermutation vertices permutation inventory =
      EquivariantAcyclicInventoryNumber vertices permutation inventory *
        2 ^ OrbitInventoryEdgeKernel pools.elements.length vertices.elements.length
          (PermutationOrbitInventory pools poolPermutation) inventory := by
  let factor := 2 ^ OrbitInventoryEdgeKernel pools.elements.length vertices.elements.length
    (PermutationOrbitInventory pools poolPermutation) inventory
  have terms : ∀ partition : EquivariantSetPartition permutation,
      (if PartitionBlockOrbitInventory vertices partition = inventory then
        EquivariantPartitionRegionNumber vertices partition *
          finiteCardinality ⟨equivariantPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
            (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) poolPermutation⟩ else 0) =
      (if PartitionBlockOrbitInventory vertices partition = inventory then
        EquivariantPartitionRegionNumber vertices partition * EquivariantPartitionAcyclicCoreNumber vertices partition else 0) * factor := by
    intro partition
    by_cases same : PartitionBlockOrbitInventory vertices partition = inventory
    · rw [if_pos same, if_pos same, equivariant_partition_pool_inventory_kernel pools poolPermutation vertices partition,
        same, Nat.mul_assoc]
    · rw [if_neg same, if_neg same, Nat.zero_mul]
  have rewritten := congrArg List.sum (List.map_congr_left
    (l := (equivariantSetPartitionListing vertices permutation).elements) (fun partition _ => terms partition))
  have acyclic := equivariant_acyclic_inventory_count_sum vertices permutation inventory
  exact (equivariant_pooled_inventory_count_sum pools poolPermutation vertices permutation inventory).trans
    (rewritten.trans ((sum_map_mul_right_nat _ factor _).trans
      (congrArg (fun count => count * factor) acyclic.symm)))

end ReducibleFlow.Formal

