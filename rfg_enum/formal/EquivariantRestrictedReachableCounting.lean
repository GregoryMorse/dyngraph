module
public import EquivariantReachableInventorySubtraction

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

theorem restricted_partition_reachable_header_count (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val) :
    EquivariantPartitionReachableCoreNumber pools poolPermutation (subtypeListing vertices selected.val)
      (equivariantPartitionRestriction partition selected) =
    finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing pools (subtypeListing vertices selected.val)
      (subtypeListing (quotientListing vertices partition.val)
        (equivariantPartitionBlockSelection partition selected saturated).val)
      (selectedHeaderOwner (Quotient.mk partition.val)
        (equivariantPartitionBlockSelection partition selected saturated).val)
      (invariantSubsetPermutation permutation selected)
      (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
        (equivariantPartitionBlockSelection partition selected saturated)) poolPermutation⟩ := by
  let tails : LabelIso {v // selected.val v} {v // selected.val v} :=
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  exact equivariant_reachable_pool_header_count_relabel pools
    (subtypeListing vertices selected.val) (subtypeListing vertices selected.val)
    (quotientListing (subtypeListing vertices selected.val) (restrictSetPartition partition.val selected.val))
    (subtypeListing (quotientListing vertices partition.val)
      (equivariantPartitionBlockSelection partition selected saturated).val)
    tails (restrictedPartitionBlockLabels partition selected saturated)
    (Quotient.mk (restrictSetPartition partition.val selected.val))
    (selectedHeaderOwner (Quotient.mk partition.val)
      (equivariantPartitionBlockSelection partition selected saturated).val)
    (fun _ => Subtype.ext rfl)
    (invariantSubsetPermutation permutation selected) (invariantSubsetPermutation permutation selected)
    (equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition selected))
    (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
      (equivariantPartitionBlockSelection partition selected saturated)) poolPermutation
    (fun _ => rfl) (restricted_partition_block_labels_commutes partition selected saturated)

noncomputable def EquivariantPartitionReachedCrossNumber (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (left : EquivariantSetPartition (invariantSubsetPermutation permutation selected)) : Nat :=
  finiteCardinality ⟨invariantPredicateListing
    (productListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (quotientListing (subtypeListing vertices selected.val) left.val))
    ((invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)).product
      (equivariantPartitionBlockPermutation left))⟩

/-- Restricting a saturated reached support yields an actual reachable
left part, an actual acyclic right part and the independent right-to-left
cross edges. The same pool acts on the reached part, unchanged. -/
theorem equivariant_partition_selected_reachable_factor (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val) :
    equivariantSelectedReachableFactor pools vertices (quotientListing vertices partition.val) (Quotient.mk partition.val)
      permutation (equivariantPartitionBlockPermutation partition) poolPermutation (fun _ => rfl)
      (equivariantPartitionBlockSelection partition selected saturated) =
    EquivariantPartitionReachableCoreNumber pools poolPermutation (subtypeListing vertices selected.val)
      (equivariantPartitionRestriction partition selected) *
    EquivariantPartitionAcyclicCoreNumber (subtypeListing vertices (fun v => ¬ selected.val v))
      (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)) *
    EquivariantPartitionReachedCrossNumber vertices permutation selected (equivariantPartitionRestriction partition selected) := by
  have left := restricted_partition_reachable_header_count pools poolPermutation vertices partition selected saturated
  have right := restricted_partition_complement_acyclic_header_count vertices partition selected saturated
  have cross := restricted_partition_cross_header_count (subtypeListing vertices (fun v => ¬ selected.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) vertices partition selected saturated
  exact congr (congrArg Nat.mul (congr (congrArg Nat.mul left.symm) right.symm)) cross.symm

theorem equivariant_partition_reached_cross_inventory_kernel (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (left : EquivariantSetPartition (invariantSubsetPermutation permutation selected)) :
    EquivariantPartitionReachedCrossNumber vertices permutation selected left =
      2 ^ OrbitInventoryEdgeKernel (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length
        (subtypeListing vertices selected.val).elements.length
        (PermutationOrbitInventory (subtypeListing vertices (fun v => ¬ selected.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))
        (PartitionBlockOrbitInventory (subtypeListing vertices selected.val) left) :=
  finite_invariant_cross_edge_inventory_kernel (subtypeListing vertices (fun v => ¬ selected.val v))
    (quotientListing (subtypeListing vertices selected.val) left.val)
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
    (equivariantPartitionBlockPermutation left)
    (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length
    (subtypeListing vertices selected.val).elements.length
    (finite_permutation_orbit_length_bounded (subtypeListing vertices (fun v => ¬ selected.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))
    (equivariant_partition_block_orbit_length_bound (subtypeListing vertices selected.val) left)

end ReducibleFlow.Formal

