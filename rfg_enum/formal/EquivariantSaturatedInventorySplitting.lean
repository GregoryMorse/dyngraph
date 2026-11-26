module
public import EquivariantMarkedPartitionSplitting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

abbrev EquivariantSaturatedInventoryConfiguration (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat) :=
  {data : EquivariantDecoratedPartition vertices permutation //
    PartitionSaturated data.fst.val selected.val ∧ PartitionBlockOrbitInventory vertices data.fst = inventory}

noncomputable def equivariantSaturatedInventoryConfigurationListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat) :
    FiniteListing (EquivariantSaturatedInventoryConfiguration vertices permutation selected inventory) :=
  subtypeListing (equivariantDecoratedPartitionListing vertices permutation) _

noncomputable def EquivariantSaturatedInventoryNumber (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat) : Nat :=
  finiteCardinality ⟨equivariantSaturatedInventoryConfigurationListing vertices permutation selected inventory⟩

theorem equivariant_saturated_inventory_partition_sum (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat) :
    EquivariantSaturatedInventoryNumber vertices permutation selected inventory =
      ((subtypeListing (equivariantSetPartitionListing vertices permutation)
        (fun partition => PartitionSaturated partition.val selected.val)).elements.map (fun partition =>
        if PartitionBlockOrbitInventory vertices partition.val = inventory then EquivariantPartitionRegionNumber vertices partition.val else 0)).sum := by
  have filtered := cardinality_filtered_sigma (equivariantSetPartitionListing vertices permutation)
    (equivariantPartitionRegionFamilyListing vertices)
    (fun partition => PartitionSaturated partition.val selected.val ∧ PartitionBlockOrbitInventory vertices partition = inventory)
  refine filtered.trans ?_
  refine (congrArg List.sum (List.map_congr_left ?_)).trans
    (weighted_subtype_sum (equivariantSetPartitionListing vertices permutation)
      (fun partition => PartitionSaturated partition.val selected.val)
      (fun partition => if PartitionBlockOrbitInventory vertices partition = inventory then EquivariantPartitionRegionNumber vertices partition else 0)).symm
  intro partition _
  by_cases saturated : PartitionSaturated partition.val selected.val <;>
    by_cases matching : PartitionBlockOrbitInventory vertices partition = inventory <;>
    simp [saturated, matching, EquivariantPartitionRegionNumber]

/-- Saturated decoration splitting preserves the full additive block-
orbit inventory, not merely the number of blocks or selected vertices. -/
theorem equivariant_saturated_inventory_split_sum (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat) :
    EquivariantSaturatedInventoryNumber vertices permutation selected inventory =
      ((productListing
        (equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
        (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))).elements.map (fun parts =>
        if addOrbitInventories (PartitionBlockOrbitInventory (subtypeListing vertices selected.val) parts.fst)
          (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ selected.val v)) parts.snd) = inventory then
          EquivariantPartitionRegionNumber (subtypeListing vertices selected.val) parts.fst *
            EquivariantPartitionRegionNumber (subtypeListing vertices (fun v => ¬ selected.val v)) parts.snd else 0)).sum := by
  let labels := equivariantSaturatedPartitionRestrictionLabels permutation selected
  let source := subtypeListing (equivariantSetPartitionListing vertices permutation)
    (fun partition => PartitionSaturated partition.val selected.val)
  let target := productListing
    (equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
    (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))
  let weight : EquivariantSetPartition permutation → Nat := fun partition =>
    if PartitionBlockOrbitInventory vertices partition = inventory then EquivariantPartitionRegionNumber vertices partition else 0
  have transported := weighted_sum_relabel source target labels (fun partition => weight partition.val)
    (fun parts => if addOrbitInventories (PartitionBlockOrbitInventory (subtypeListing vertices selected.val) parts.fst)
        (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ selected.val v)) parts.snd) = inventory then
      EquivariantPartitionRegionNumber (subtypeListing vertices selected.val) parts.fst *
        EquivariantPartitionRegionNumber (subtypeListing vertices (fun v => ¬ selected.val v)) parts.snd else 0) (by
      intro partition
      have rejoined := join_restrict_saturated_equivariant_partition partition.val selected partition.property
      exact (congrArg weight rejoined).symm.trans
        (joined_equivariant_inventory_weight vertices permutation selected
          (equivariantPartitionRestriction partition.val selected)
          (equivariantPartitionRestriction partition.val (complementInvariantPredicate permutation selected)) inventory))
  exact (equivariant_saturated_inventory_partition_sum vertices permutation selected inventory).trans transported

end ReducibleFlow.Formal

