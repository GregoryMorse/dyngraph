module
public import EquivariantFixedMarkedSinkInventoryCounting
public import EquivariantReachableInventoryConvolution

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

/-- Marked sink blocks have no exits. Their only free connections
are invariant edges from complementary vertices into marked headers. -/
theorem equivariant_saturated_sink_header_factor (vertices : FiniteListing V)
    {permutation : LabelIso V V} {selected : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) :
    finiteCardinality ⟨equivariantSaturatedSinkHeaderGraphListing vertices partition⟩ =
      EquivariantPartitionAcyclicCoreNumber (subtypeListing vertices (fun v => ¬ selected.val v))
        (equivariantPartitionRestriction partition.val (complementInvariantPredicate permutation selected)) *
      EquivariantPartitionReachedCrossNumber vertices permutation selected
        (equivariantPartitionRestriction partition.val selected) := by
  have counted := equivariant_selected_sink_factor_count vertices (quotientListing vertices partition.val.val)
    (Quotient.mk partition.val.val) permutation (equivariantPartitionBlockPermutation partition.val)
    (fun _ => rfl) (equivariantPartitionBlockSelection partition.val selected partition.property)
  have core := restricted_partition_complement_acyclic_header_count vertices partition.val selected partition.property
  have cross := restricted_partition_cross_header_count (subtypeListing vertices (fun v => ¬ selected.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
    vertices partition.val selected partition.property
  exact counted.trans (congr (congrArg Nat.mul core.symm) cross.symm)

noncomputable def equivariantSplitFixedSinkPartitionWeight (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (inventory : Nat → Nat)
    (parts : EquivariantSetPartition (invariantSubsetPermutation permutation selected) ×
      EquivariantSetPartition (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) : Int :=
  if addOrbitInventories (PartitionBlockOrbitInventory (subtypeListing vertices selected.val) parts.fst)
      (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ selected.val v)) parts.snd) = inventory then
    (EquivariantPartitionRegionNumber (subtypeListing vertices selected.val) parts.fst : Int) *
      ((EquivariantPartitionRegionNumber (subtypeListing vertices (fun v => ¬ selected.val v)) parts.snd *
        EquivariantPartitionAcyclicCoreNumber (subtypeListing vertices (fun v => ¬ selected.val v)) parts.snd : Nat) : Int) *
      (AlternatingSign (equivariantPartitionBlockOrbitListing (subtypeListing vertices selected.val) parts.fst).elements.length *
        (EquivariantPartitionReachedCrossNumber vertices permutation selected parts.fst : Int))
  else 0

theorem equivariant_split_fixed_sink_partition_weight_exact (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (inventory : Nat → Nat)
    (parts : EquivariantSetPartition (invariantSubsetPermutation permutation selected) ×
      EquivariantSetPartition (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) :
    equivariantSaturatedSinkPartitionWeight vertices permutation selected inventory
      ((equivariantSaturatedPartitionRestrictionLabels permutation selected).backward parts) =
        equivariantSplitFixedSinkPartitionWeight vertices permutation selected inventory parts := by
  let joined := joinEquivariantPartitions permutation selected parts.fst parts.snd
  let saturated := joined_equivariant_partition_saturated permutation selected parts.fst parts.snd
  change equivariantSaturatedSinkPartitionWeight vertices permutation selected inventory ⟨joined, saturated⟩ = _
  have left := restrict_join_equivariant_partition_left permutation selected parts.fst parts.snd
  have right := restrict_join_equivariant_partition_right permutation selected parts.fst parts.snd
  change equivariantPartitionRestriction joined selected = parts.fst at left
  change equivariantPartitionRestriction joined (complementInvariantPredicate permutation selected) = parts.snd at right
  have sign := equivariant_saturated_sink_sign_restriction vertices (selected := selected) ⟨joined, saturated⟩
  rw [left] at sign
  have factor := equivariant_saturated_sink_header_factor vertices (selected := selected) ⟨joined, saturated⟩
  rw [left, right] at factor
  have joinedInventory := joined_partition_block_inventory_function vertices permutation selected parts.fst parts.snd
  have joinedRegions := joined_equivariant_partition_region_number vertices permutation selected parts.fst parts.snd
  change PartitionBlockOrbitInventory vertices joined = _ at joinedInventory
  change EquivariantPartitionRegionNumber vertices joined = _ at joinedRegions
  unfold equivariantSaturatedSinkPartitionWeight equivariantSplitFixedSinkPartitionWeight
  rw [sign, factor, joinedInventory, joinedRegions]
  by_cases same : addOrbitInventories
      (PartitionBlockOrbitInventory (subtypeListing vertices selected.val) parts.fst)
      (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ selected.val v)) parts.snd) = inventory
  · simp only [if_pos same, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  · simp only [if_neg same]

/-- Reindex the actual marked D fibers by the two restricted partitions;
the sign, inventory constraint and edge direction are preserved. -/
theorem equivariant_fixed_marked_sink_inventory_split_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (inventory : Nat → Nat) :
    EquivariantFixedMarkedSinkInventoryNumber vertices permutation selected inventory =
      ((productListing
        (equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
        (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))).elements.map
        (equivariantSplitFixedSinkPartitionWeight vertices permutation selected inventory)).sum := by
  let source := equivariantSaturatedMarkedSinkPartitionListing vertices permutation selected
  let target := productListing
    (equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
    (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))
  let labels := equivariantSaturatedPartitionRestrictionLabels permutation selected
  let weight := equivariantSaturatedSinkPartitionWeight vertices permutation selected inventory
  have transported := weighted_sum_relabel_integer source target labels weight
    (equivariantSplitFixedSinkPartitionWeight vertices permutation selected inventory) (by
      intro partition
      exact (congrArg weight (labels.left_inverse partition).symm).trans
        (equivariant_split_fixed_sink_partition_weight_exact vertices permutation selected inventory (labels.forward partition)))
  exact (equivariant_fixed_marked_sink_inventory_partition_sum vertices permutation selected inventory).trans transported

end ReducibleFlow.Formal


