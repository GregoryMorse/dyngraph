module
public import EquivariantCoReachSinkInventorySubtraction
public import EquivariantRestrictedReachableCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

theorem restricted_partition_coreach_sink_header_count (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val) :
    EquivariantPartitionCoReachSinkCoreNumber pools pool (subtypeListing vertices selected.val)
      (equivariantPartitionRestriction partition selected) =
    finiteCardinality ⟨equivariantCoReachSinkPoolHeaderGraphListing pools (subtypeListing vertices selected.val)
      (subtypeListing (quotientListing vertices partition.val)
        (equivariantPartitionBlockSelection partition selected saturated).val)
      (selectedHeaderOwner (Quotient.mk partition.val)
        (equivariantPartitionBlockSelection partition selected saturated).val)
      (invariantSubsetPermutation permutation selected)
      (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
        (equivariantPartitionBlockSelection partition selected saturated)) pool⟩ := by
  let tails : LabelIso {v // selected.val v} {v // selected.val v} :=
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  exact equivariant_coreach_sink_pool_count_relabel pools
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
      (equivariantPartitionBlockSelection partition selected saturated)) pool
    (fun _ => rfl) (restricted_partition_block_labels_commutes partition selected saturated)

theorem restricted_partition_complement_reachable_header_count (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val) :
    EquivariantPartitionReachableCoreNumber pools pool (subtypeListing vertices (fun v => ¬ selected.val v))
      (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)) =
    finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing pools
      (subtypeListing vertices (fun v => ¬ selected.val v))
      (subtypeListing (quotientListing vertices partition.val)
        (fun block => ¬ (equivariantPartitionBlockSelection partition selected saturated).val block))
      (complementHeaderOwner (Quotient.mk partition.val)
        (equivariantPartitionBlockSelection partition selected saturated).val)
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
      (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
        (complementInvariantPredicate (equivariantPartitionBlockPermutation partition)
          (equivariantPartitionBlockSelection partition selected saturated))) pool⟩ := by
  let tails : LabelIso {v // ¬ selected.val v} {v // ¬ selected.val v} :=
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  exact equivariant_reachable_pool_header_count_relabel pools
    (subtypeListing vertices (fun v => ¬ selected.val v)) (subtypeListing vertices (fun v => ¬ selected.val v))
    (quotientListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (restrictSetPartition partition.val (fun v => ¬ selected.val v)))
    (subtypeListing (quotientListing vertices partition.val)
      (fun block => ¬ (equivariantPartitionBlockSelection partition selected saturated).val block))
    tails (complementRestrictedPartitionBlockLabels partition selected saturated)
    (Quotient.mk (restrictSetPartition partition.val (fun v => ¬ selected.val v)))
    (complementHeaderOwner (Quotient.mk partition.val)
      (equivariantPartitionBlockSelection partition selected saturated).val)
    (fun _ => Subtype.ext rfl)
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
    (equivariantPartitionBlockPermutation
      (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)))
    (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
      (complementInvariantPredicate (equivariantPartitionBlockPermutation partition)
        (equivariantPartitionBlockSelection partition selected saturated))) pool
    (fun _ => rfl) (complement_restricted_partition_block_labels_commutes partition selected saturated)

/-- The co-reaching layer is an actual restricted co-reaching part
times a reachable complement fed by the old pools and every selected
tail. No independent cross-edge factor remains. -/
theorem equivariant_partition_selected_coreach_sink_factor (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val) :
    equivariantSelectedCoReachSinkFactor pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) pool (fun _ => rfl)
      (equivariantPartitionBlockSelection partition selected saturated) =
    EquivariantPartitionCoReachSinkCoreNumber pools pool (subtypeListing vertices selected.val)
      (equivariantPartitionRestriction partition selected) *
    EquivariantPartitionReachableCoreNumber (sumListing pools (subtypeListing vertices selected.val))
      (pool.sum (invariantSubsetPermutation permutation selected))
      (subtypeListing vertices (fun v => ¬ selected.val v))
      (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)) := by
  have left := restricted_partition_coreach_sink_header_count pools pool vertices partition selected saturated
  have right := restricted_partition_complement_reachable_header_count
    (sumListing pools (subtypeListing vertices selected.val))
    (pool.sum (invariantSubsetPermutation permutation selected)) vertices partition selected saturated
  exact congr (congrArg Nat.mul left.symm) right.symm

end ReducibleFlow.Formal

