module
public import EquivariantSelectedSinkLayers
public import EquivariantHeaderInventoryCounting
public import FixedMarkedSinkCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

abbrev EquivariantSaturatedMarkedSinkPartition (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) :=
  {partition : EquivariantSetPartition permutation // PartitionSaturated partition.val selected.val}

noncomputable def equivariantSaturatedMarkedSinkPartitionListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) :
    FiniteListing (EquivariantSaturatedMarkedSinkPartition permutation selected) :=
  subtypeListing (equivariantSetPartitionListing vertices permutation)
    (fun partition => PartitionSaturated partition.val selected.val)

abbrev EquivariantSaturatedSinkHeaderGraph {permutation : LabelIso V V}
    {selected : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) :=
  EquivariantMarkedSinkHeaderGraph (Quotient.mk partition.val.val)
    (equivariantPartitionBlockSelection partition.val selected partition.property).val
    permutation (equivariantPartitionBlockPermutation partition.val)

noncomputable def equivariantSaturatedSinkHeaderGraphListing (vertices : FiniteListing V)
    {permutation : LabelIso V V} {selected : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) :
    FiniteListing (EquivariantSaturatedSinkHeaderGraph partition) :=
  equivariantMarkedSinkHeaderGraphListing vertices (quotientListing vertices partition.val.val)
    (Quotient.mk partition.val.val)
    (equivariantPartitionBlockSelection partition.val selected partition.property).val
    permutation (equivariantPartitionBlockPermutation partition.val)

noncomputable def equivariantSaturatedSinkPartitionSign (vertices : FiniteListing V)
    {permutation : LabelIso V V} {selected : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) : Int :=
  AlternatingSign (selectionSize (equivariantPartitionBlockOrbitListing vertices partition.val).elements
    ((invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition.val)).forward
      (equivariantPartitionBlockSelection partition.val selected partition.property)))

abbrev EquivariantFixedMarkedSinkInventoryConfiguration (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (inventory : Nat → Nat) :=
  Sigma (fun partition : {p : EquivariantSaturatedMarkedSinkPartition permutation selected //
      PartitionBlockOrbitInventory vertices p.val = inventory} =>
    EquivariantPartitionRegionFamily vertices partition.val.val ×
      EquivariantSaturatedSinkHeaderGraph partition.val)

noncomputable def equivariantFixedMarkedSinkInventoryConfigurationListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (inventory : Nat → Nat) :
    FiniteListing (EquivariantFixedMarkedSinkInventoryConfiguration vertices permutation selected inventory) :=
  sigmaListing (subtypeListing (equivariantSaturatedMarkedSinkPartitionListing vertices permutation selected)
    (fun partition => PartitionBlockOrbitInventory vertices partition.val = inventory))
    (fun partition => productListing (equivariantPartitionRegionFamilyListing vertices partition.val.val)
      (equivariantSaturatedSinkHeaderGraphListing vertices partition.val))

noncomputable def EquivariantFixedMarkedSinkInventoryNumber (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (inventory : Nat → Nat) : Int :=
  ((equivariantFixedMarkedSinkInventoryConfigurationListing vertices permutation selected inventory).elements.map
    (fun configuration => equivariantSaturatedSinkPartitionSign vertices configuration.fst.val)).sum

noncomputable def equivariantSaturatedSinkPartitionWeight (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (inventory : Nat → Nat)
    (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) : Int :=
  if PartitionBlockOrbitInventory vertices partition.val = inventory then
    equivariantSaturatedSinkPartitionSign vertices partition *
      ((EquivariantPartitionRegionNumber vertices partition.val *
        finiteCardinality ⟨equivariantSaturatedSinkHeaderGraphListing vertices partition⟩ : Nat) : Int)
  else 0

/-- The marked D table is a signed sum over literal invariant region
decorations and sink graphs, filtered by the complete block inventory. -/
theorem equivariant_fixed_marked_sink_inventory_partition_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (inventory : Nat → Nat) :
    EquivariantFixedMarkedSinkInventoryNumber vertices permutation selected inventory =
      ((equivariantSaturatedMarkedSinkPartitionListing vertices permutation selected).elements.map
        (equivariantSaturatedSinkPartitionWeight vertices permutation selected inventory)).sum := by
  let partitions := subtypeListing (equivariantSaturatedMarkedSinkPartitionListing vertices permutation selected)
    (fun partition => PartitionBlockOrbitInventory vertices partition.val = inventory)
  let fibers := fun partition : {p : EquivariantSaturatedMarkedSinkPartition permutation selected //
      PartitionBlockOrbitInventory vertices p.val = inventory} =>
    productListing (equivariantPartitionRegionFamilyListing vertices partition.val.val)
      (equivariantSaturatedSinkHeaderGraphListing vertices partition.val)
  have rows := weighted_sigma_sum_integer partitions fibers
    (fun configuration => equivariantSaturatedSinkPartitionSign vertices configuration.fst.val)
  have inner := congrArg List.sum (List.map_congr_left (l := partitions.elements) (fun partition _ =>
    (finite_listing_constant_integer (fibers partition)
      (equivariantSaturatedSinkPartitionSign vertices partition.val)).trans
        (congrArg (fun count : Nat => equivariantSaturatedSinkPartitionSign vertices partition.val * (count : Int))
          (cardinality_product ⟨equivariantPartitionRegionFamilyListing vertices partition.val.val⟩
            ⟨equivariantSaturatedSinkHeaderGraphListing vertices partition.val⟩ ⟨fibers partition⟩))))
  exact rows.trans (inner.trans (weighted_subtype_sum_integer
    (equivariantSaturatedMarkedSinkPartitionListing vertices permutation selected)
    (fun partition => PartitionBlockOrbitInventory vertices partition.val = inventory)
    (fun partition => equivariantSaturatedSinkPartitionSign vertices partition *
      ((EquivariantPartitionRegionNumber vertices partition.val *
        finiteCardinality ⟨equivariantSaturatedSinkHeaderGraphListing vertices partition⟩ : Nat) : Int))))

theorem equivariant_saturated_sink_sign_restriction (vertices : FiniteListing V)
    {permutation : LabelIso V V} {selected : InvariantPredicate permutation}
    (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) :
    equivariantSaturatedSinkPartitionSign vertices partition =
      AlternatingSign (equivariantPartitionBlockOrbitListing (subtypeListing vertices selected.val)
        (equivariantPartitionRestriction partition.val selected)).elements.length := by
  unfold equivariantSaturatedSinkPartitionSign
  rw [restricted_partition_selected_orbit_count]

end ReducibleFlow.Formal


