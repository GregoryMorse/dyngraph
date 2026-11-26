module
public import EquivariantAcyclicMarkedPartitionSieve

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def EquivariantPartitionAcyclicCoreNumber (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) : Nat :=
  finiteCardinality ⟨equivariantAcyclicHeaderGraphListing vertices (quotientListing vertices partition.val)
    (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition)⟩

noncomputable def EquivariantPartitionAllowedCrossNumber (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (right : EquivariantSetPartition
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) : Nat :=
  finiteCardinality ⟨invariantPredicateListing
    (productListing (subtypeListing vertices selected.val)
      (quotientListing (subtypeListing vertices (fun v => ¬ selected.val v)) right.val))
    ((invariantSubsetPermutation permutation selected).product (equivariantPartitionBlockPermutation right))⟩

theorem equivariant_partition_source_factor_numbers (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val) :
    equivariantSelectedSourceFactor vertices (quotientListing vertices partition.val) (Quotient.mk partition.val)
      permutation (equivariantPartitionBlockPermutation partition) (fun _ => rfl)
      (equivariantPartitionBlockSelection partition selected saturated) =
    EquivariantPartitionAcyclicCoreNumber (subtypeListing vertices (fun v => ¬ selected.val v))
      (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)) *
    EquivariantPartitionAllowedCrossNumber vertices permutation selected
      (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected)) :=
  equivariant_partition_selected_source_factor vertices partition selected saturated

noncomputable def equivariantSplitPartitionSourceWeight (vertices : FiniteListing V)
    (permutation : LabelIso V V) (inventory : Nat → Nat)
    (data : EquivariantMarkedPartitionSplit permutation) : Int :=
  if addOrbitInventories (PartitionBlockOrbitInventory (subtypeListing vertices data.fst.val) data.snd.fst)
      (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd) = inventory then
    (EquivariantPartitionRegionNumber (subtypeListing vertices data.fst.val) data.snd.fst : Int) *
      (EquivariantPartitionRegionNumber (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd : Int) *
      (nonemptySourceSign (equivariantPartitionBlockOrbitListing (subtypeListing vertices data.fst.val) data.snd.fst).elements.length *
        ((EquivariantPartitionAcyclicCoreNumber (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd : Int) *
          (EquivariantPartitionAllowedCrossNumber vertices permutation data.fst data.snd.snd : Int)))
  else 0

theorem equivariant_split_partition_source_weight_exact (vertices : FiniteListing V)
    (permutation : LabelIso V V) (inventory : Nat → Nat)
    (data : EquivariantMarkedPartitionSplit permutation) :
    equivariantMarkedPartitionSourceWeight vertices permutation inventory
      ((equivariantBlockMarkedPartitionSplitLabels permutation).backward data) =
    equivariantSplitPartitionSourceWeight vertices permutation inventory data := by
  let joined := joinEquivariantPartitions permutation data.fst data.snd.fst data.snd.snd
  let saturated := joined_equivariant_partition_saturated permutation data.fst data.snd.fst data.snd.snd
  change equivariantMarkedPartitionSourceWeight vertices permutation inventory
    ⟨joined, equivariantPartitionBlockSelection joined data.fst saturated⟩ = _
  have left := restrict_join_equivariant_partition_left permutation data.fst data.snd.fst data.snd.snd
  change equivariantPartitionRestriction joined data.fst = data.snd.fst at left
  have signCount := restricted_partition_selected_orbit_count vertices joined data.fst saturated
  rw [left] at signCount
  unfold equivariantMarkedPartitionSourceWeight
  rw [signCount, equivariant_partition_source_factor_numbers vertices joined data.fst saturated]
  have right := restrict_join_equivariant_partition_right permutation data.fst data.snd.fst data.snd.snd
  change equivariantPartitionRestriction joined (complementInvariantPredicate permutation data.fst) = data.snd.snd at right
  rw [right]
  change (if PartitionBlockOrbitInventory vertices joined = inventory then
    (EquivariantPartitionRegionNumber vertices joined : Int) *
      (nonemptySourceSign _ * (_ : Int)) else 0) = _
  have joinedInventory := joined_partition_block_inventory_function vertices permutation data.fst data.snd.fst data.snd.snd
  have joinedRegions := joined_equivariant_partition_region_number vertices permutation data.fst data.snd.fst data.snd.snd
  change PartitionBlockOrbitInventory vertices joined = _ at joinedInventory
  change EquivariantPartitionRegionNumber vertices joined = _ at joinedRegions
  rw [joinedInventory, joinedRegions]
  unfold equivariantSplitPartitionSourceWeight
  by_cases same : addOrbitInventories
      (PartitionBlockOrbitInventory (subtypeListing vertices data.fst.val) data.snd.fst)
      (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd) = inventory
  · simp only [if_pos same, Int.natCast_mul]
  · simp only [if_neg same]

/-- A signed recurrence over actual invariant vertex supports and their
two actual restricted partitions, rather than assumed numeric factors. -/
theorem equivariant_acyclic_inventory_split_partition_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (inventory : Nat → Nat) (nonempty : Nonempty V) :
    (EquivariantAcyclicInventoryNumber vertices permutation inventory : Int) =
    ((equivariantMarkedPartitionSplitListing vertices permutation).elements.map
      (equivariantSplitPartitionSourceWeight vertices permutation inventory)).sum := by
  refine (equivariant_acyclic_inventory_marked_partition_sum vertices permutation inventory nonempty).trans
    ((equivariant_block_marked_split_integer_sum vertices permutation
      (equivariantMarkedPartitionSourceWeight vertices permutation inventory)).trans ?_)
  exact congrArg List.sum (List.map_congr_left (fun data _ =>
    equivariant_split_partition_source_weight_exact vertices permutation inventory data))

theorem equivariant_acyclic_inventory_support_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (inventory : Nat → Nat) (nonempty : Nonempty V) :
    (EquivariantAcyclicInventoryNumber vertices permutation inventory : Int) =
    ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
      ((productListing
        (equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
        (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))).elements.map
        (fun parts => equivariantSplitPartitionSourceWeight vertices permutation inventory ⟨selected, parts⟩)).sum)).sum :=
  (equivariant_acyclic_inventory_split_partition_sum vertices permutation inventory nonempty).trans
    (weighted_sigma_sum_integer (invariantPredicateListing vertices permutation)
      (fun selected => productListing
        (equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
        (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))))
      (equivariantSplitPartitionSourceWeight vertices permutation inventory))

end ReducibleFlow.Formal

