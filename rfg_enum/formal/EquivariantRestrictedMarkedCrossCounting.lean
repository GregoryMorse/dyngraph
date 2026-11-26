module
public import EquivariantRestrictedMarkedHeaderCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

def equivariantMarkedUnreachedTailPredicate (permutation : LabelIso V V)
    (marked support : InvariantPredicate permutation) :
    InvariantPredicate (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support)) :=
  ⟨fun vertex => ¬ marked.val vertex.val,
    fun vertex => (complementInvariantPredicate permutation marked).property vertex.val⟩

noncomputable def EquivariantPartitionMarkedReachedCrossNumber (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marked support : InvariantPredicate permutation)
    (left : EquivariantSetPartition (invariantSubsetPermutation permutation support)) : Nat :=
  finiteCardinality ⟨invariantPredicateListing
    (productListing (subtypeListing (subtypeListing vertices (fun vertex => ¬ support.val vertex))
      (fun vertex => ¬ marked.val vertex.val))
      (quotientListing (subtypeListing vertices support.val) left.val))
    ((invariantSubsetPermutation
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support))
      (equivariantMarkedUnreachedTailPredicate permutation marked support)).product
      (equivariantPartitionBlockPermutation left))⟩

theorem restricted_partition_marked_cross_header_count (vertices : FiniteListing V)
    {permutation : LabelIso V V} {marked : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation marked)
    (support : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val.val support.val) :
    EquivariantPartitionMarkedReachedCrossNumber vertices permutation marked support
      (equivariantPartitionRestriction partition.val support) =
      finiteCardinality ⟨equivariantRestrictedSinkCrossListing
        (subtypeListing vertices (fun vertex => ¬ support.val vertex))
        (subtypeListing (quotientListing vertices partition.val.val)
          (equivariantPartitionBlockSelection partition.val support saturated).val)
        (complementHeaderOwner (Quotient.mk partition.val.val)
          (equivariantPartitionBlockSelection partition.val support saturated).val)
        (fun head => (equivariantPartitionBlockSelection partition.val marked partition.property).val head.val)
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support))
        (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition.val)
          (equivariantPartitionBlockSelection partition.val support saturated))⟩ := by
  let supportBlocks := equivariantPartitionBlockSelection partition.val support saturated
  let markedBlocks := equivariantPartitionBlockSelection partition.val marked partition.property
  let rightTail := invariantSubsetPermutation permutation (complementInvariantPredicate permutation support)
  let rightHead := invariantSubsetPermutation (equivariantPartitionBlockPermutation partition.val)
    (complementInvariantPredicate (equivariantPartitionBlockPermutation partition.val) supportBlocks)
  let leftHead := invariantSubsetPermutation (equivariantPartitionBlockPermutation partition.val) supportBlocks
  have original := equivariant_restricted_sink_cross_count
    (subtypeListing vertices (fun vertex => ¬ support.val vertex))
    (subtypeListing (quotientListing vertices partition.val.val) supportBlocks.val)
    (complementHeaderOwner (Quotient.mk partition.val.val) supportBlocks.val)
    rightTail rightHead leftHead
    (complement_header_owner_permutation_commutes (Quotient.mk partition.val.val) permutation
      (equivariantPartitionBlockPermutation partition.val) (fun _ => rfl) supportBlocks)
    (invariantPredicateRestriction (equivariantPartitionBlockPermutation partition.val)
      (complementInvariantPredicate (equivariantPartitionBlockPermutation partition.val) supportBlocks) markedBlocks)
  have converted := restricted_partition_cross_header_count
    (subtypeListing (subtypeListing vertices (fun vertex => ¬ support.val vertex)) (fun vertex => ¬ marked.val vertex.val))
    (invariantSubsetPermutation rightTail (equivariantMarkedUnreachedTailPredicate permutation marked support))
    vertices partition.val support saturated
  exact converted.trans original.symm

/-- The marked proper-support term uses the actual reached marked A
core, the actual complementary marked D core and only unmarked-tail cross edges. -/
theorem equivariant_partition_selected_marked_reachable_factor (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} {marked : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation marked)
    (support : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val.val support.val) :
    equivariantSelectedMarkedReachableFactor pools vertices (quotientListing vertices partition.val.val)
      (Quotient.mk partition.val.val) (equivariantPartitionBlockSelection partition.val marked partition.property).val
      permutation (equivariantPartitionBlockPermutation partition.val) poolPermutation (fun _ => rfl)
      (equivariantPartitionBlockSelection partition.val support saturated) =
      finiteCardinality ⟨equivariantSaturatedReachableMarkedPoolGraphListing pools poolPermutation
        (subtypeListing vertices support.val) (restrictEquivariantMarkedSinkPartition partition support)⟩ *
      finiteCardinality ⟨equivariantSaturatedSinkHeaderGraphListing
        (subtypeListing vertices (fun vertex => ¬ support.val vertex))
        (restrictEquivariantMarkedSinkPartition partition (complementInvariantPredicate permutation support))⟩ *
      EquivariantPartitionMarkedReachedCrossNumber vertices permutation marked support
        (equivariantPartitionRestriction partition.val support) := by
  have left := restricted_partition_reachable_marked_header_count pools poolPermutation vertices partition support saturated
  have right := restricted_partition_complement_marked_header_count vertices partition support saturated
  have cross := restricted_partition_marked_cross_header_count vertices partition support saturated
  exact congr (congrArg Nat.mul (congr (congrArg Nat.mul left.symm) right.symm)) cross.symm

theorem equivariant_partition_marked_reached_cross_inventory_kernel (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marked support : InvariantPredicate permutation)
    (left : EquivariantSetPartition (invariantSubsetPermutation permutation support)) :
    EquivariantPartitionMarkedReachedCrossNumber vertices permutation marked support left =
      2 ^ OrbitInventoryEdgeKernel
        (subtypeListing (subtypeListing vertices (fun vertex => ¬ support.val vertex))
          (fun vertex => ¬ marked.val vertex.val)).elements.length
        (subtypeListing vertices support.val).elements.length
        (PermutationOrbitInventory
          (subtypeListing (subtypeListing vertices (fun vertex => ¬ support.val vertex)) (fun vertex => ¬ marked.val vertex.val))
          (invariantSubsetPermutation
            (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support))
            (equivariantMarkedUnreachedTailPredicate permutation marked support)))
        (PartitionBlockOrbitInventory (subtypeListing vertices support.val) left) :=
  finite_invariant_cross_edge_inventory_kernel
    (subtypeListing (subtypeListing vertices (fun vertex => ¬ support.val vertex)) (fun vertex => ¬ marked.val vertex.val))
    (quotientListing (subtypeListing vertices support.val) left.val)
    (invariantSubsetPermutation
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support))
      (equivariantMarkedUnreachedTailPredicate permutation marked support))
    (equivariantPartitionBlockPermutation left)
    (subtypeListing (subtypeListing vertices (fun vertex => ¬ support.val vertex)) (fun vertex => ¬ marked.val vertex.val)).elements.length
    (subtypeListing vertices support.val).elements.length
    (finite_permutation_orbit_length_bounded _ _)
    (equivariant_partition_block_orbit_length_bound (subtypeListing vertices support.val) left)

end ReducibleFlow.Formal

