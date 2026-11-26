module
public import BlockOrbitPeriodDecomposition
public import CompleteSingleBlockOrbitContribution

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def ExactSingleOrbitDecoratedNumber (vertices : FiniteListing V) (permutation : LabelIso V V)
    (length : Nat) (anchor : V) : Nat :=
  finiteCardinality ⟨exactSingleOrbitDecoratedPartitionListing vertices permutation length anchor⟩

theorem exact_single_orbit_decorated_number_sum (vertices : FiniteListing V) (permutation : LabelIso V V)
    (length : Nat) (anchor : V) :
    ExactSingleOrbitDecoratedNumber vertices permutation length anchor =
      ((exactSingleBlockOrbitListing vertices permutation length anchor).elements.map
        (fun partition => EquivariantPartitionRegionNumber vertices partition.val)).sum :=
  cardinality_sigma (exactSingleBlockOrbitListing vertices permutation length anchor)
    (fun partition => ⟨equivariantPartitionRegionFamilyListing vertices partition.val⟩)
    ⟨exactSingleOrbitDecoratedPartitionListing vertices permutation length anchor⟩

noncomputable def joinedDecoratedInventoryWeight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat)
    (left : EquivariantSetPartition (invariantSubsetPermutation permutation selected))
    (right : EquivariantSetPartition
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) : Nat :=
  if PartitionBlockOrbitInventory vertices (joinEquivariantPartitions permutation selected left right) = inventory then
    EquivariantPartitionRegionNumber vertices (joinEquivariantPartitions permutation selected left right) else 0

theorem exact_anchor_period_inventory_coefficient (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (length : Nat) (anchor : {v // selected.val v}) (inventory : Nat → Nat) :
    ((exactSingleBlockOrbitListing (subtypeListing vertices selected.val)
      (invariantSubsetPermutation permutation selected) length anchor).elements.map (fun left =>
      ((equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.map
        (fun right => joinedDecoratedInventoryWeight vertices permutation selected inventory left.val right)).sum)).sum =
    if 0 < inventory (length + 1) then
      ExactSingleOrbitDecoratedNumber (subtypeListing vertices selected.val)
        (invariantSubsetPermutation permutation selected) length anchor *
      EquivariantDecoratedInventoryNumber (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
        (removeOrbitInventory inventory (length + 1)) else 0 := by
  let leftParts := exactSingleBlockOrbitListing (subtypeListing vertices selected.val)
    (invariantSubsetPermutation permutation selected) length anchor
  let rightNumber := EquivariantDecoratedInventoryNumber (subtypeListing vertices (fun v => ¬ selected.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
    (removeOrbitInventory inventory (length + 1))
  by_cases present : 0 < inventory (length + 1)
  · rw [if_pos present]
    have rows : ∀ left : ExactSingleBlockOrbitPartition (invariantSubsetPermutation permutation selected) length anchor,
        ((equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.map
          (fun right => joinedDecoratedInventoryWeight vertices permutation selected inventory left.val right)).sum =
        EquivariantPartitionRegionNumber (subtypeListing vertices selected.val) left.val * rightNumber :=
      fun left => (exact_single_orbit_complement_inventory_count vertices permutation selected length anchor left inventory).trans
        (if_pos present)
    exact (congrArg List.sum (List.map_congr_left (fun left _ => rows left))).trans
      ((sum_map_mul_right_nat leftParts.elements rightNumber
        (fun left => EquivariantPartitionRegionNumber (subtypeListing vertices selected.val) left.val)).trans
          (congrArg (fun n => n * rightNumber)
            (exact_single_orbit_decorated_number_sum (subtypeListing vertices selected.val)
              (invariantSubsetPermutation permutation selected) length anchor).symm))
  · rw [if_neg present]
    have rows : ∀ left : ExactSingleBlockOrbitPartition (invariantSubsetPermutation permutation selected) length anchor,
        ((equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.map
          (fun right => joinedDecoratedInventoryWeight vertices permutation selected inventory left.val right)).sum = 0 :=
      fun left => (exact_single_orbit_complement_inventory_count vertices permutation selected length anchor left inventory).trans
        (if_neg present)
    exact (congrArg List.sum (List.map_congr_left (fun left _ => rows left))).trans
      ((sum_map_constant leftParts.elements 0).trans (Nat.mul_zero _))

set_option maxHeartbeats 800000 in
theorem selected_anchor_inventory_period_sum (vertices : FiniteListing V) (permutation : LabelIso V V)
    (anchor : V) (selected : AnchoredInvariantSelection permutation anchor) (inventory : Nat → Nat) :
    ((productListing (selectedSingleBlockOrbitListing vertices permutation anchor selected)
      (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)))).elements.map
      (fun parts => if addOrbitInventories
        (PartitionBlockOrbitInventory (subtypeListing vertices selected.val.val) parts.fst.val)
        (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ selected.val.val v)) parts.snd) = inventory then
        EquivariantPartitionRegionNumber (subtypeListing vertices selected.val.val) parts.fst.val *
        EquivariantPartitionRegionNumber (subtypeListing vertices (fun v => ¬ selected.val.val v)) parts.snd else 0)).sum =
    ((finListing (subtypeListing vertices selected.val.val).elements.length).elements.map (fun length =>
      if 0 < inventory (length.val + 1) then
        ExactSingleOrbitDecoratedNumber (subtypeListing vertices selected.val.val)
          (invariantSubsetPermutation permutation selected.val) length.val ⟨anchor, selected.property⟩ *
        EquivariantDecoratedInventoryNumber (subtypeListing vertices (fun v => ¬ selected.val.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))
          (removeOrbitInventory inventory (length.val + 1)) else 0)).sum := by
  let leftParts := selectedSingleBlockOrbitListing vertices permutation anchor selected
  let rightParts := equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))
  let weight := joinedDecoratedInventoryWeight vertices permutation selected.val inventory
  have terms :
      ((productListing leftParts rightParts).elements.map (fun parts => if addOrbitInventories
        (PartitionBlockOrbitInventory (subtypeListing vertices selected.val.val) parts.fst.val)
        (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ selected.val.val v)) parts.snd) = inventory then
        EquivariantPartitionRegionNumber (subtypeListing vertices selected.val.val) parts.fst.val *
        EquivariantPartitionRegionNumber (subtypeListing vertices (fun v => ¬ selected.val.val v)) parts.snd else 0)).sum =
      ((productListing leftParts rightParts).elements.map (fun parts => weight parts.fst.val parts.snd)).sum :=
    congrArg List.sum (List.map_congr_left (fun parts _ =>
      (joined_equivariant_inventory_weight vertices permutation selected.val parts.fst.val parts.snd inventory).symm))
  have grouped := weighted_product_sum leftParts rightParts (fun parts => weight parts.fst.val parts.snd)
  have periods := single_block_orbit_period_weighted_sum (subtypeListing vertices selected.val.val)
    (invariantSubsetPermutation permutation selected.val) ⟨anchor, selected.property⟩
    (fun left => (rightParts.elements.map (fun right => weight left right)).sum)
  refine terms.trans (grouped.trans (periods.trans ?_))
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  exact exact_anchor_period_inventory_coefficient vertices permutation selected.val length.val ⟨anchor, selected.property⟩ inventory

set_option maxHeartbeats 800000 in
/-- The complete inventory recurrence before grouping equal-length input
cycles. The period and selected support are finite, derived parameters. -/
theorem equivariant_block_inventory_anchor_recurrence (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) (inventory : Nat → Nat) :
    EquivariantDecoratedInventoryNumber vertices permutation inventory =
      ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map
        (fun selected : AnchoredInvariantSelection permutation anchor =>
          ((finListing (subtypeListing vertices selected.val.val).elements.length).elements.map (fun length =>
            if 0 < inventory (length.val + 1) then
              ExactSingleOrbitDecoratedNumber (subtypeListing vertices selected.val.val)
                (invariantSubsetPermutation permutation selected.val) length.val ⟨anchor, selected.property⟩ *
              EquivariantDecoratedInventoryNumber (subtypeListing vertices (fun v => ¬ selected.val.val v))
                (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))
                (removeOrbitInventory inventory (length.val + 1)) else 0)).sum)).sum :=
  (equivariant_decorated_anchor_inventory_count vertices permutation anchor inventory).trans
    (congrArg List.sum (List.map_congr_left (fun selected _ =>
      selected_anchor_inventory_period_sum vertices permutation anchor selected inventory)))

theorem exact_single_orbit_number_zero_of_nondvd (vertices : FiniteListing V) (permutation : LabelIso V V)
    (length : Nat) (anchor v : V) (returnLength : Nat)
    (returns : (permutation.power returnLength).forward v = v) (missing : ¬ length + 1 ∣ returnLength) :
    ExactSingleOrbitDecoratedNumber vertices permutation length anchor = 0 := by
  apply cardinality_empty
  intro data
  exact missing (partition_block_period_divides_occupied_return data.fst.val anchor v (length + 1) returnLength
    data.fst.property.2 (data.fst.property.1 (Quotient.mk data.fst.val.val v)) returns)

theorem exact_single_orbit_number_cycle_formula {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)) :
    ExactSingleOrbitDecoratedNumber vertices permutation length
      (atlas.labels.backward (orbitCycleOrigin length sizes 0)) =
      (length + 1) ^ slots * finiteCardinality ⟨pointedEquivariantRegionListing (returnCycleVertexListing sizes)
        (returnCyclePermutation sizes)⟩ :=
  complete_single_block_orbit_contribution vertices permutation length sizes atlas

end ReducibleFlow.Formal

