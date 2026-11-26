module
public import EquivariantCoReachPointedInventorySubtraction
public import EquivariantRestrictedCoReachSinkCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

theorem restricted_partition_coreach_pointed_header_count (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val)
    (exit : V) (inside : selected.val exit) :
    EquivariantPartitionCoReachPointedCoreNumber pools pool (subtypeListing vertices selected.val)
      (equivariantPartitionRestriction partition selected) ⟨exit, inside⟩ =
    finiteCardinality ⟨equivariantCoReachPointedPoolHeaderGraphListing pools (subtypeListing vertices selected.val)
      (subtypeListing (quotientListing vertices partition.val)
        (equivariantPartitionBlockSelection partition selected saturated).val)
      (selectedHeaderOwner (Quotient.mk partition.val)
        (equivariantPartitionBlockSelection partition selected saturated).val)
      (invariantSubsetPermutation permutation selected)
      (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
        (equivariantPartitionBlockSelection partition selected saturated)) pool
      ⟨Quotient.mk partition.val exit, inside⟩⟩ := by
  let tails : LabelIso {v // selected.val v} {v // selected.val v} :=
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  exact equivariant_coreach_pointed_pool_count_relabel pools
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
    (Quotient.mk (restrictSetPartition partition.val selected.val) ⟨exit, inside⟩)
    ⟨Quotient.mk partition.val exit, inside⟩ (Subtype.ext rfl)

theorem equivariant_partition_selected_coreach_pointed_factor (pools : FiniteListing P)
    (pool : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val)
    (exit : V) :
    equivariantSelectedCoReachPointedFactor pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) pool (fun _ => rfl)
      (Quotient.mk partition.val exit) (equivariantPartitionBlockSelection partition selected saturated) =
    if inside : selected.val exit then
      EquivariantPartitionCoReachPointedCoreNumber pools pool (subtypeListing vertices selected.val)
        (equivariantPartitionRestriction partition selected) ⟨exit, inside⟩ *
      EquivariantPartitionReachableCoreNumber (sumListing pools (subtypeListing vertices selected.val))
        (pool.sum (invariantSubsetPermutation permutation selected))
        (subtypeListing vertices (fun v => ¬ selected.val v))
        (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))
    else 0 := by
  have insideIff : (equivariantPartitionBlockSelection partition selected saturated).val
      (Quotient.mk partition.val exit) ↔ selected.val exit := Iff.rfl
  by_cases inside : selected.val exit
  · rw [dif_pos inside]
    have left := restricted_partition_coreach_pointed_header_count pools pool vertices partition selected saturated exit inside
    have right := restricted_partition_complement_reachable_header_count
      (sumListing pools (subtypeListing vertices selected.val))
      (pool.sum (invariantSubsetPermutation permutation selected)) vertices partition selected saturated
    unfold equivariantSelectedCoReachPointedFactor
    rw [dif_pos (insideIff.mpr inside)]
    exact congr (congrArg Nat.mul left.symm) right.symm
  · rw [dif_neg inside]
    unfold equivariantSelectedCoReachPointedFactor
    rw [dif_neg (fun member => inside (insideIff.mp member))]

end ReducibleFlow.Formal

