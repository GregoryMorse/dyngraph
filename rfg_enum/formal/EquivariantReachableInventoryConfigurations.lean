module
public import EquivariantHeaderInventoryCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

noncomputable def EquivariantPartitionReachableCoreNumber (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) : Nat :=
  finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
    (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) poolPermutation⟩

abbrev EquivariantReachableInventoryConfiguration (vertices : FiniteListing V) (permutation : LabelIso V V)
    (poolPermutation : LabelIso P P) (inventory : Nat → Nat) :=
  EquivariantHeaderInventoryConfiguration vertices permutation
    (fun partition => EquivariantReachablePoolHeaderGraph (Quotient.mk partition.val)
      permutation (equivariantPartitionBlockPermutation partition) poolPermutation) inventory

noncomputable def equivariantReachableInventoryConfigurationListing (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :
    FiniteListing (EquivariantReachableInventoryConfiguration vertices permutation poolPermutation inventory) :=
  equivariantHeaderInventoryConfigurationListing vertices permutation _
    (fun partition => equivariantReachablePoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) poolPermutation) inventory

/-- The A table counts complete invariant region decorations and literal
header graphs reached from the specified permutation-equivariant pool. -/
noncomputable def EquivariantReachableInventoryNumber (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) : Nat :=
  finiteCardinality ⟨equivariantReachableInventoryConfigurationListing pools poolPermutation vertices permutation inventory⟩

theorem equivariant_reachable_inventory_count_sum (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :
    EquivariantReachableInventoryNumber pools poolPermutation vertices permutation inventory =
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        if PartitionBlockOrbitInventory vertices partition = inventory then
          EquivariantPartitionRegionNumber vertices partition *
            EquivariantPartitionReachableCoreNumber pools poolPermutation vertices partition else 0)).sum :=
  equivariant_header_inventory_configuration_count vertices permutation _
    (fun partition => equivariantReachablePoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) poolPermutation) inventory

theorem equivariant_partition_pool_inventory_kernel (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    finiteCardinality ⟨equivariantPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) poolPermutation⟩ =
      EquivariantPartitionAcyclicCoreNumber vertices partition *
        2 ^ OrbitInventoryEdgeKernel pools.elements.length vertices.elements.length
          (PermutationOrbitInventory pools poolPermutation) (PartitionBlockOrbitInventory vertices partition) := by
  rw [equivariant_pool_header_graph_count pools vertices (quotientListing vertices partition.val)
    (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) poolPermutation]
  exact congrArg (fun number => EquivariantPartitionAcyclicCoreNumber vertices partition * number)
    (finite_invariant_cross_edge_inventory_kernel pools (quotientListing vertices partition.val)
      poolPermutation (equivariantPartitionBlockPermutation partition) pools.elements.length vertices.elements.length
      (finite_permutation_orbit_length_bounded pools poolPermutation)
      (equivariant_partition_block_orbit_length_bound vertices partition))

end ReducibleFlow.Formal

