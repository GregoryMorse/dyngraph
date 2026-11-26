module
public import SingleBlockOrbitInventories
public import FilteredSigmaCounting
public import EquivariantDecoratedPartitionCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

abbrev EquivariantDecoratedInventory (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :=
  {data : EquivariantDecoratedPartition vertices permutation //
    PartitionBlockOrbitInventory vertices data.fst = inventory}

noncomputable def equivariantDecoratedInventoryListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) : FiniteListing (EquivariantDecoratedInventory vertices permutation inventory) :=
  subtypeListing (equivariantDecoratedPartitionListing vertices permutation) _

noncomputable def EquivariantDecoratedInventoryNumber (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) : Nat :=
  finiteCardinality ⟨equivariantDecoratedInventoryListing vertices permutation inventory⟩

theorem equivariant_decorated_inventory_count_sum (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :
    EquivariantDecoratedInventoryNumber vertices permutation inventory =
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        if PartitionBlockOrbitInventory vertices partition = inventory then EquivariantPartitionRegionNumber vertices partition
        else 0)).sum :=
  cardinality_filtered_sigma (equivariantSetPartitionListing vertices permutation)
    (equivariantPartitionRegionFamilyListing vertices)
    (fun partition => PartitionBlockOrbitInventory vertices partition = inventory)

theorem joined_equivariant_inventory_weight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation)
    (left : EquivariantSetPartition (invariantSubsetPermutation permutation selected))
    (right : EquivariantSetPartition
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))
    (inventory : Nat → Nat) :
    (if PartitionBlockOrbitInventory vertices (joinEquivariantPartitions permutation selected left right) = inventory then
      EquivariantPartitionRegionNumber vertices (joinEquivariantPartitions permutation selected left right) else 0) =
    (if addOrbitInventories (PartitionBlockOrbitInventory (subtypeListing vertices selected.val) left)
      (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ selected.val v)) right) = inventory then
      EquivariantPartitionRegionNumber (subtypeListing vertices selected.val) left *
      EquivariantPartitionRegionNumber (subtypeListing vertices (fun v => ¬ selected.val v)) right else 0) := by
  rw [joined_partition_block_inventory_function, joined_equivariant_partition_region_number]

set_option maxHeartbeats 800000 in
/-- Coefficient extraction for actual decorated configurations, retaining
the full orbit-length inventory throughout canonical anchor splitting. -/
theorem equivariant_decorated_anchor_inventory_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) (inventory : Nat → Nat) :
    EquivariantDecoratedInventoryNumber vertices permutation inventory =
      ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map
        (fun selected : AnchoredInvariantSelection permutation anchor =>
          ((productListing (selectedSingleBlockOrbitListing vertices permutation anchor selected)
            (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val.val v))
              (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)))).elements.map
            (fun parts => if addOrbitInventories
              (PartitionBlockOrbitInventory (subtypeListing vertices selected.val.val) parts.fst.val)
              (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ selected.val.val v)) parts.snd) = inventory then
              EquivariantPartitionRegionNumber (subtypeListing vertices selected.val.val) parts.fst.val *
              EquivariantPartitionRegionNumber (subtypeListing vertices (fun v => ¬ selected.val.val v)) parts.snd else 0)).sum)).sum := by
  rw [equivariant_decorated_inventory_count_sum]
  let labels := equivariantAnchorOrbitSplitLabels permutation anchor
  let weight : EquivariantSetPartition permutation → Nat := fun partition =>
    if PartitionBlockOrbitInventory vertices partition = inventory then EquivariantPartitionRegionNumber vertices partition else 0
  let splitWeight : EquivariantAnchorOrbitSplit permutation anchor → Nat := fun data =>
    if addOrbitInventories (PartitionBlockOrbitInventory (subtypeListing vertices data.fst.val.val) data.snd.fst.val)
      (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ data.fst.val.val v)) data.snd.snd) = inventory then
      EquivariantPartitionRegionNumber (subtypeListing vertices data.fst.val.val) data.snd.fst.val *
      EquivariantPartitionRegionNumber (subtypeListing vertices (fun v => ¬ data.fst.val.val v)) data.snd.snd else 0
  have split := weighted_sum_relabel (equivariantSetPartitionListing vertices permutation)
    (equivariantAnchorOrbitSplitListing vertices permutation anchor) labels weight splitWeight (fun partition =>
      (congrArg weight (join_split_equivariant_anchor_orbit permutation anchor partition)).symm.trans
        (joined_equivariant_inventory_weight vertices permutation
          (splitEquivariantAnchorOrbitPartition permutation anchor partition).fst.val
          (splitEquivariantAnchorOrbitPartition permutation anchor partition).snd.fst.val
          (splitEquivariantAnchorOrbitPartition permutation anchor partition).snd.snd inventory))
  exact split.trans (weighted_sigma_sum (anchoredInvariantSelectionListing vertices permutation anchor)
    (fun selected => productListing (selectedSingleBlockOrbitListing vertices permutation anchor selected)
      (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)))) splitWeight)

theorem exact_single_orbit_joined_inventory_iff (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (length : Nat) (anchor : {v // selected.val v})
    (left : ExactSingleBlockOrbitPartition (invariantSubsetPermutation permutation selected) length anchor)
    (right : EquivariantSetPartition
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))
    (inventory : Nat → Nat) :
    PartitionBlockOrbitInventory vertices (joinEquivariantPartitions permutation selected left.val right) = inventory ↔
      0 < inventory (length + 1) ∧
      PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ selected.val v)) right =
        removeOrbitInventory inventory (length + 1) := by
  rw [joined_partition_block_inventory_function,
    exact_single_block_orbit_inventory (subtypeListing vertices selected.val) length anchor left]
  exact singleton_orbit_inventory_add_iff inventory _ (length + 1)

/-- For a fixed exact-period anchor piece, the complementary coefficient
is precisely K with that one orbit removed, and is zero when K lacks it. -/
theorem exact_single_orbit_complement_inventory_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (length : Nat) (anchor : {v // selected.val v})
    (left : ExactSingleBlockOrbitPartition (invariantSubsetPermutation permutation selected) length anchor)
    (inventory : Nat → Nat) :
    ((equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.map
      (fun right => if PartitionBlockOrbitInventory vertices
        (joinEquivariantPartitions permutation selected left.val right) = inventory then
        EquivariantPartitionRegionNumber vertices (joinEquivariantPartitions permutation selected left.val right) else 0)).sum =
    if 0 < inventory (length + 1) then
      EquivariantPartitionRegionNumber (subtypeListing vertices selected.val) left.val *
        EquivariantDecoratedInventoryNumber (subtypeListing vertices (fun v => ¬ selected.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
          (removeOrbitInventory inventory (length + 1)) else 0 := by
  let complement := subtypeListing vertices (fun v => ¬ selected.val v)
  let complementPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)
  let parts := equivariantSetPartitionListing complement complementPermutation
  let leftWeight := EquivariantPartitionRegionNumber (subtypeListing vertices selected.val) left.val
  by_cases present : 0 < inventory (length + 1)
  · rw [if_pos present]
    have weights : ∀ right : EquivariantSetPartition complementPermutation,
        (if PartitionBlockOrbitInventory vertices (joinEquivariantPartitions permutation selected left.val right) = inventory then
          EquivariantPartitionRegionNumber vertices (joinEquivariantPartitions permutation selected left.val right) else 0) =
        leftWeight * (if PartitionBlockOrbitInventory complement right = removeOrbitInventory inventory (length + 1) then
          EquivariantPartitionRegionNumber complement right else 0) := by
      intro right
      have equivalent : PartitionBlockOrbitInventory vertices (joinEquivariantPartitions permutation selected left.val right) = inventory ↔
          PartitionBlockOrbitInventory complement right = removeOrbitInventory inventory (length + 1) :=
        ⟨fun same => ((exact_single_orbit_joined_inventory_iff vertices permutation selected length anchor left right inventory).mp same).2,
          fun same => (exact_single_orbit_joined_inventory_iff vertices permutation selected length anchor left right inventory).mpr
            ⟨present, same⟩⟩
      rw [propext equivalent, joined_equivariant_partition_region_number]
      by_cases same : PartitionBlockOrbitInventory complement right = removeOrbitInventory inventory (length + 1)
      · simp only [if_pos same]
        rfl
      · simp only [if_neg same, Nat.mul_zero]
    exact (congrArg List.sum (List.map_congr_left (fun right _ => weights right))).trans
      ((sum_map_mul_left parts.elements
        (fun right => if PartitionBlockOrbitInventory complement right = removeOrbitInventory inventory (length + 1) then
          EquivariantPartitionRegionNumber complement right else 0) leftWeight).trans
        (congrArg (fun n => leftWeight * n)
          (equivariant_decorated_inventory_count_sum complement complementPermutation
            (removeOrbitInventory inventory (length + 1))).symm))
  · rw [if_neg present]
    have weights : ∀ right : EquivariantSetPartition complementPermutation,
        (if PartitionBlockOrbitInventory vertices (joinEquivariantPartitions permutation selected left.val right) = inventory then
          EquivariantPartitionRegionNumber vertices (joinEquivariantPartitions permutation selected left.val right) else 0) = 0 := by
      intro right
      exact if_neg (fun same => present
        ((exact_single_orbit_joined_inventory_iff vertices permutation selected length anchor left right inventory).mp same).1)
    exact (congrArg List.sum (List.map_congr_left (fun right _ => weights right))).trans
      ((sum_map_constant parts.elements 0).trans (Nat.mul_zero _))

end ReducibleFlow.Formal

