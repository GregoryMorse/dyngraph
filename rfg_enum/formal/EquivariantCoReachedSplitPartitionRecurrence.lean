module
public import EquivariantCoReachedPartitionMarks

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

noncomputable def equivariantSplitPartitionCoReachedWeight (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) (data : EquivariantMarkedPartitionSplit permutation) : Int :=
  if data.fst = allInvariantPredicate permutation then 0 else
    if addOrbitInventories (PartitionBlockOrbitInventory (subtypeListing vertices data.fst.val) data.snd.fst)
        (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd) = inventory then
      ((EquivariantPartitionRegionNumber (subtypeListing vertices data.fst.val) data.snd.fst *
        EquivariantPartitionCoReachSinkCoreNumber pools poolPermutation (subtypeListing vertices data.fst.val) data.snd.fst : Nat) : Int) *
      ((EquivariantPartitionRegionNumber (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd *
        EquivariantPartitionReachableCoreNumber (sumListing pools (subtypeListing vertices data.fst.val))
          (poolPermutation.sum (invariantSubsetPermutation permutation data.fst))
          (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd : Nat) : Int)
    else 0

theorem equivariant_split_partition_coreached_weight_exact (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) (data : EquivariantMarkedPartitionSplit permutation) :
    equivariantMarkedPartitionCoReachedWeight pools poolPermutation vertices permutation inventory
      ((equivariantBlockMarkedPartitionSplitLabels permutation).backward data) =
      equivariantSplitPartitionCoReachedWeight pools poolPermutation vertices permutation inventory data := by
  let joined := joinEquivariantPartitions permutation data.fst data.snd.fst data.snd.snd
  let saturated := joined_equivariant_partition_saturated permutation data.fst data.snd.fst data.snd.snd
  change equivariantMarkedPartitionCoReachedWeight pools poolPermutation vertices permutation inventory
    ⟨joined, equivariantPartitionBlockSelection joined data.fst saturated⟩ = _
  have left := restrict_join_equivariant_partition_left permutation data.fst data.snd.fst data.snd.snd
  have right := restrict_join_equivariant_partition_right permutation data.fst data.snd.fst data.snd.snd
  change equivariantPartitionRestriction joined data.fst = data.snd.fst at left
  change equivariantPartitionRestriction joined (complementInvariantPredicate permutation data.fst) = data.snd.snd at right
  have factor := equivariant_partition_selected_coreach_sink_factor pools poolPermutation vertices joined data.fst saturated
  rw [left, right] at factor
  have allIff := equivariant_partition_block_selection_all_iff joined data.fst saturated
  have joinedInventory := joined_partition_block_inventory_function vertices permutation data.fst data.snd.fst data.snd.snd
  have joinedRegions := joined_equivariant_partition_region_number vertices permutation data.fst data.snd.fst data.snd.snd
  change PartitionBlockOrbitInventory vertices joined = _ at joinedInventory
  change EquivariantPartitionRegionNumber vertices joined = _ at joinedRegions
  unfold equivariantMarkedPartitionCoReachedWeight equivariantSplitPartitionCoReachedWeight
  rw [joinedInventory, joinedRegions, factor]
  by_cases full : data.fst = allInvariantPredicate permutation
  · have blockFull := allIff.mpr full
    simp only [if_pos full, if_pos blockFull]
    by_cases same : addOrbitInventories
        (PartitionBlockOrbitInventory (subtypeListing vertices data.fst.val) data.snd.fst)
        (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd) = inventory <;>
      simp only [same, if_true, if_false]
  · have blockProper : equivariantPartitionBlockSelection joined data.fst saturated ≠
        allInvariantPredicate (equivariantPartitionBlockPermutation joined) := fun equality => full (allIff.mp equality)
    simp only [if_neg full, if_neg blockProper]
    by_cases same : addOrbitInventories
        (PartitionBlockOrbitInventory (subtypeListing vertices data.fst.val) data.snd.fst)
        (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd) = inventory
    · simp only [if_pos same, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    · simp only [if_neg same]

theorem equivariant_proper_coreached_inventory_split_partition_sum (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :
    (EquivariantProperCoReachedInventoryNumber pools poolPermutation vertices permutation inventory : Int) =
      ((equivariantMarkedPartitionSplitListing vertices permutation).elements.map
        (equivariantSplitPartitionCoReachedWeight pools poolPermutation vertices permutation inventory)).sum := by
  refine (equivariant_proper_coreached_inventory_marked_partition_sum pools poolPermutation vertices permutation inventory).trans
    ((equivariant_block_marked_split_integer_sum vertices permutation
      (equivariantMarkedPartitionCoReachedWeight pools poolPermutation vertices permutation inventory)).trans ?_)
  exact congrArg List.sum (List.map_congr_left (fun data _ =>
    equivariant_split_partition_coreached_weight_exact pools poolPermutation vertices permutation inventory data))

theorem equivariant_proper_coreached_inventory_support_sum (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :
    (EquivariantProperCoReachedInventoryNumber pools poolPermutation vertices permutation inventory : Int) =
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        ((productListing
          (equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
          (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
            (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))).elements.map
          (fun parts => equivariantSplitPartitionCoReachedWeight pools poolPermutation vertices permutation inventory ⟨selected, parts⟩)).sum)).sum :=
  (equivariant_proper_coreached_inventory_split_partition_sum pools poolPermutation vertices permutation inventory).trans
    (weighted_sigma_sum_integer (invariantPredicateListing vertices permutation)
      (fun selected => productListing
        (equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
        (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))))
      (equivariantSplitPartitionCoReachedWeight pools poolPermutation vertices permutation inventory))

end ReducibleFlow.Formal

