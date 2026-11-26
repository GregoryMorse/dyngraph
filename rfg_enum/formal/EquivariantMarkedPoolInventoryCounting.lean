module
public import EquivariantSignedMarkedInventoryCounting
public import EquivariantMarkedPoolFullProperCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

abbrev EquivariantSaturatedMarkedPoolGraph {permutation : LabelIso V V}
    {selected : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) (poolPermutation : LabelIso P P) :=
  EquivariantMarkedPoolHeaderGraph (Quotient.mk partition.val.val)
    (equivariantPartitionBlockSelection partition.val selected partition.property).val
    permutation (equivariantPartitionBlockPermutation partition.val) poolPermutation

abbrev EquivariantSaturatedReachableMarkedPoolGraph {permutation : LabelIso V V}
    {selected : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) (poolPermutation : LabelIso P P) :=
  EquivariantReachableMarkedPoolHeaderGraph (Quotient.mk partition.val.val)
    (equivariantPartitionBlockSelection partition.val selected partition.property).val
    permutation (equivariantPartitionBlockPermutation partition.val) poolPermutation

abbrev EquivariantSaturatedProperMarkedPoolGraph {permutation : LabelIso V V}
    {selected : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) (poolPermutation : LabelIso P P) :=
  EquivariantProperMarkedPoolHeaderGraph (Quotient.mk partition.val.val)
    (equivariantPartitionBlockSelection partition.val selected partition.property).val
    permutation (equivariantPartitionBlockPermutation partition.val) poolPermutation

noncomputable def equivariantSaturatedMarkedPoolGraphListing (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} {selected : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) :
    FiniteListing (EquivariantSaturatedMarkedPoolGraph partition poolPermutation) :=
  equivariantMarkedPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val.val)
    (Quotient.mk partition.val.val)
    (equivariantPartitionBlockSelection partition.val selected partition.property).val
    permutation (equivariantPartitionBlockPermutation partition.val) poolPermutation

noncomputable def equivariantSaturatedReachableMarkedPoolGraphListing (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} {selected : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) :
    FiniteListing (EquivariantSaturatedReachableMarkedPoolGraph partition poolPermutation) :=
  equivariantReachableMarkedPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val.val)
    (Quotient.mk partition.val.val)
    (equivariantPartitionBlockSelection partition.val selected partition.property).val
    permutation (equivariantPartitionBlockPermutation partition.val) poolPermutation

noncomputable def equivariantSaturatedProperMarkedPoolGraphListing (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} {selected : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) :
    FiniteListing (EquivariantSaturatedProperMarkedPoolGraph partition poolPermutation) :=
  equivariantProperMarkedPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val.val)
    (Quotient.mk partition.val.val)
    (equivariantPartitionBlockSelection partition.val selected partition.property).val
    permutation (equivariantPartitionBlockPermutation partition.val) poolPermutation

noncomputable def EquivariantMarkedPooledInventoryNumber (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat) : Int :=
  EquivariantSignedMarkedInventoryNumber vertices permutation selected
    (fun partition => EquivariantSaturatedMarkedPoolGraph partition poolPermutation)
    (equivariantSaturatedMarkedPoolGraphListing pools poolPermutation vertices) inventory

noncomputable def EquivariantMarkedReachableInventoryNumber (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat) : Int :=
  EquivariantSignedMarkedInventoryNumber vertices permutation selected
    (fun partition => EquivariantSaturatedReachableMarkedPoolGraph partition poolPermutation)
    (equivariantSaturatedReachableMarkedPoolGraphListing pools poolPermutation vertices) inventory

noncomputable def EquivariantMarkedProperInventoryNumber (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat) : Int :=
  EquivariantSignedMarkedInventoryNumber vertices permutation selected
    (fun partition => EquivariantSaturatedProperMarkedPoolGraph partition poolPermutation)
    (equivariantSaturatedProperMarkedPoolGraphListing pools poolPermutation vertices) inventory

theorem equivariant_saturated_marked_pool_inventory_kernel (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} {selected : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) :
    finiteCardinality ⟨equivariantSaturatedMarkedPoolGraphListing pools poolPermutation vertices partition⟩ =
      finiteCardinality ⟨equivariantSaturatedSinkHeaderGraphListing vertices partition⟩ *
        2 ^ OrbitInventoryEdgeKernel pools.elements.length vertices.elements.length
          (PermutationOrbitInventory pools poolPermutation) (PartitionBlockOrbitInventory vertices partition.val) := by
  have counted := equivariant_marked_pool_header_count pools vertices (quotientListing vertices partition.val.val)
    (Quotient.mk partition.val.val)
    (equivariantPartitionBlockSelection partition.val selected partition.property).val
    permutation (equivariantPartitionBlockPermutation partition.val) poolPermutation
  have kernel := finite_invariant_cross_edge_inventory_kernel pools (quotientListing vertices partition.val.val)
    poolPermutation (equivariantPartitionBlockPermutation partition.val)
    pools.elements.length vertices.elements.length
    (finite_permutation_orbit_length_bounded pools poolPermutation)
    (equivariant_partition_block_orbit_length_bound vertices partition.val)
  exact counted.trans (congrArg (fun count =>
    finiteCardinality ⟨equivariantSaturatedSinkHeaderGraphListing vertices partition⟩ * count) kernel)

theorem equivariant_marked_pooled_inventory_kernel (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat) :
    EquivariantMarkedPooledInventoryNumber pools poolPermutation vertices permutation selected inventory =
      EquivariantFixedMarkedSinkInventoryNumber vertices permutation selected inventory *
        (2 ^ OrbitInventoryEdgeKernel pools.elements.length vertices.elements.length
          (PermutationOrbitInventory pools poolPermutation) inventory : Nat) := by
  rw [equivariant_fixed_marked_sink_inventory_signed_family]
  exact equivariant_signed_marked_inventory_scalar vertices permutation selected
    (fun partition => EquivariantSaturatedSinkHeaderGraph partition) (equivariantSaturatedSinkHeaderGraphListing vertices)
    (fun partition => EquivariantSaturatedMarkedPoolGraph partition poolPermutation)
    (equivariantSaturatedMarkedPoolGraphListing pools poolPermutation vertices) inventory _ (by
      intro partition same
      have kernel := equivariant_saturated_marked_pool_inventory_kernel pools poolPermutation vertices partition
      rw [same] at kernel
      exact kernel)

/-- The actual signed marked tables inherit the full/proper reached
partition, retaining the same pool, complete inventory and orbit sign. -/
theorem equivariant_marked_inventory_full_proper_count (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat) :
    EquivariantMarkedPooledInventoryNumber pools poolPermutation vertices permutation selected inventory =
      EquivariantMarkedReachableInventoryNumber pools poolPermutation vertices permutation selected inventory +
        EquivariantMarkedProperInventoryNumber pools poolPermutation vertices permutation selected inventory :=
  equivariant_signed_marked_inventory_add vertices permutation selected
    (fun partition => EquivariantSaturatedMarkedPoolGraph partition poolPermutation)
    (equivariantSaturatedMarkedPoolGraphListing pools poolPermutation vertices)
    (fun partition => EquivariantSaturatedReachableMarkedPoolGraph partition poolPermutation)
    (equivariantSaturatedReachableMarkedPoolGraphListing pools poolPermutation vertices)
    (fun partition => EquivariantSaturatedProperMarkedPoolGraph partition poolPermutation)
    (equivariantSaturatedProperMarkedPoolGraphListing pools poolPermutation vertices) inventory
    (fun partition => equivariant_marked_pool_full_proper_count pools vertices (quotientListing vertices partition.val.val)
      (Quotient.mk partition.val.val)
      (equivariantPartitionBlockSelection partition.val selected partition.property).val
      permutation (equivariantPartitionBlockPermutation partition.val) poolPermutation (fun _ => rfl))

theorem equivariant_marked_reachable_inventory_subtraction (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat) :
    EquivariantMarkedReachableInventoryNumber pools poolPermutation vertices permutation selected inventory =
      EquivariantFixedMarkedSinkInventoryNumber vertices permutation selected inventory *
        (2 ^ OrbitInventoryEdgeKernel pools.elements.length vertices.elements.length
          (PermutationOrbitInventory pools poolPermutation) inventory : Nat) -
        EquivariantMarkedProperInventoryNumber pools poolPermutation vertices permutation selected inventory := by
  have counted := equivariant_marked_inventory_full_proper_count pools poolPermutation vertices permutation selected inventory
  rw [equivariant_marked_pooled_inventory_kernel pools poolPermutation vertices permutation selected inventory] at counted
  omega

end ReducibleFlow.Formal


