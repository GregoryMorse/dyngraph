module
public import EquivariantMarkedBlockOrbitSigns

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

theorem restricted_partition_reachable_marked_header_count (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} {marked : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation marked)
    (support : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val.val support.val) :
    finiteCardinality ⟨equivariantSaturatedReachableMarkedPoolGraphListing pools poolPermutation
      (subtypeListing vertices support.val) (restrictEquivariantMarkedSinkPartition partition support)⟩ =
      finiteCardinality ⟨equivariantReachableMarkedPoolHeaderGraphListing pools (subtypeListing vertices support.val)
        (subtypeListing (quotientListing vertices partition.val.val)
          (equivariantPartitionBlockSelection partition.val support saturated).val)
        (selectedHeaderOwner (Quotient.mk partition.val.val)
          (equivariantPartitionBlockSelection partition.val support saturated).val)
        (fun head => (equivariantPartitionBlockSelection partition.val marked partition.property).val head.val)
        (invariantSubsetPermutation permutation support)
        (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition.val)
          (equivariantPartitionBlockSelection partition.val support saturated)) poolPermutation⟩ := by
  let tails : LabelIso {v // support.val v} {v // support.val v} := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  let restricted := restrictEquivariantMarkedSinkPartition partition support
  let heads := restrictedPartitionBlockLabels partition.val support saturated
  exact equivariant_reachable_marked_pool_header_count_relabel pools
    (subtypeListing vertices support.val) (subtypeListing vertices support.val)
    (quotientListing (subtypeListing vertices support.val) restricted.val.val)
    (subtypeListing (quotientListing vertices partition.val.val)
      (equivariantPartitionBlockSelection partition.val support saturated).val)
    tails heads (Quotient.mk restricted.val.val)
    (selectedHeaderOwner (Quotient.mk partition.val.val)
      (equivariantPartitionBlockSelection partition.val support saturated).val)
    (fun _ => Subtype.ext rfl)
    (equivariantPartitionBlockSelection restricted.val (invariantPredicateRestriction permutation support marked) restricted.property).val
    (fun head => (equivariantPartitionBlockSelection partition.val marked partition.property).val head.val)
    (by intro block; induction block using Quotient.inductionOn with | h vertex => exact Iff.rfl)
    (invariantSubsetPermutation permutation support) (invariantSubsetPermutation permutation support)
    (equivariantPartitionBlockPermutation restricted.val)
    (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition.val)
      (equivariantPartitionBlockSelection partition.val support saturated)) poolPermutation
    (fun _ => rfl) (restricted_partition_block_labels_commutes partition.val support saturated)

/-- The unreached quotient retains the original marked-sink restriction,
transported to the quotient of the complementary vertex support. -/
theorem restricted_partition_complement_marked_header_count (vertices : FiniteListing V)
    {permutation : LabelIso V V} {marked : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation marked)
    (support : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val.val support.val) :
    finiteCardinality ⟨equivariantSaturatedSinkHeaderGraphListing
      (subtypeListing vertices (fun v => ¬ support.val v))
      (restrictEquivariantMarkedSinkPartition partition (complementInvariantPredicate permutation support))⟩ =
      finiteCardinality ⟨equivariantMarkedSinkHeaderGraphListing
        (subtypeListing vertices (fun v => ¬ support.val v))
        (subtypeListing (quotientListing vertices partition.val.val)
          (fun block => ¬ (equivariantPartitionBlockSelection partition.val support saturated).val block))
        (complementHeaderOwner (Quotient.mk partition.val.val)
          (equivariantPartitionBlockSelection partition.val support saturated).val)
        (fun head => (equivariantPartitionBlockSelection partition.val marked partition.property).val head.val)
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support))
        (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition.val)
          (complementInvariantPredicate (equivariantPartitionBlockPermutation partition.val)
            (equivariantPartitionBlockSelection partition.val support saturated)))⟩ := by
  let complement := complementInvariantPredicate permutation support
  let tails : LabelIso {v // ¬ support.val v} {v // ¬ support.val v} := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  let restricted := restrictEquivariantMarkedSinkPartition partition complement
  let heads := complementRestrictedPartitionBlockLabels partition.val support saturated
  exact equivariant_marked_sink_header_count_relabel
    (subtypeListing vertices complement.val) (subtypeListing vertices complement.val)
    (quotientListing (subtypeListing vertices complement.val) restricted.val.val)
    (subtypeListing (quotientListing vertices partition.val.val)
      (fun block => ¬ (equivariantPartitionBlockSelection partition.val support saturated).val block))
    tails heads (Quotient.mk restricted.val.val)
    (complementHeaderOwner (Quotient.mk partition.val.val)
      (equivariantPartitionBlockSelection partition.val support saturated).val)
    (fun _ => Subtype.ext rfl)
    (equivariantPartitionBlockSelection restricted.val (invariantPredicateRestriction permutation complement marked) restricted.property).val
    (fun head => (equivariantPartitionBlockSelection partition.val marked partition.property).val head.val)
    (by intro block; induction block using Quotient.inductionOn with | h vertex => exact Iff.rfl)
    (invariantSubsetPermutation permutation complement) (invariantSubsetPermutation permutation complement)
    (equivariantPartitionBlockPermutation restricted.val)
    (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition.val)
      (complementInvariantPredicate (equivariantPartitionBlockPermutation partition.val)
        (equivariantPartitionBlockSelection partition.val support saturated)))
    (fun _ => rfl) (complement_restricted_partition_block_labels_commutes partition.val support saturated)

end ReducibleFlow.Formal

