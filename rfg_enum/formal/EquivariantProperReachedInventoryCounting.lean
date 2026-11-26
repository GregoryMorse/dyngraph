module
public import EquivariantPooledInventoryCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

abbrev EquivariantPartitionProperReachedGraph {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (poolPermutation : LabelIso P P) :=
  Sigma (fun selected : {selected : InvariantPredicate (equivariantPartitionBlockPermutation partition) //
      selected ≠ allInvariantPredicate (equivariantPartitionBlockPermutation partition)} =>
    EquivariantExactPoolHeaderGraph (Quotient.mk partition.val) permutation
      (equivariantPartitionBlockPermutation partition) poolPermutation selected.val.val)

noncomputable def equivariantPartitionProperReachedGraphListing (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    FiniteListing (EquivariantPartitionProperReachedGraph partition poolPermutation) :=
  sigmaListing (subtypeListing (invariantPredicateListing (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition))
    (fun selected => selected ≠ allInvariantPredicate (equivariantPartitionBlockPermutation partition)))
    (fun selected => equivariantExactPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) poolPermutation selected.val.val)

noncomputable def EquivariantPartitionProperReachedCoreNumber (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) : Nat :=
  finiteCardinality ⟨equivariantPartitionProperReachedGraphListing pools poolPermutation vertices partition⟩

theorem equivariant_partition_proper_reached_factor_sum (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    EquivariantPartitionProperReachedCoreNumber pools poolPermutation vertices partition =
      equivariantProperReachedFactorSum pools vertices (quotientListing vertices partition.val)
        (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) poolPermutation (fun _ => rfl) := by
  let selections := subtypeListing (invariantPredicateListing (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition))
    (fun selected => selected ≠ allInvariantPredicate (equivariantPartitionBlockPermutation partition))
  have counted := cardinality_sigma selections
    (fun selected => ⟨equivariantExactPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) poolPermutation selected.val.val⟩)
    ⟨equivariantPartitionProperReachedGraphListing pools poolPermutation vertices partition⟩
  refine counted.trans (congrArg List.sum (List.map_congr_left ?_))
  intro selected _
  exact equivariant_selected_reachable_factor_count pools vertices (quotientListing vertices partition.val)
    (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) poolPermutation (fun _ => rfl) selected.val

abbrev EquivariantProperReachedInventoryConfiguration (vertices : FiniteListing V) (permutation : LabelIso V V)
    (poolPermutation : LabelIso P P) (inventory : Nat → Nat) :=
  EquivariantHeaderInventoryConfiguration vertices permutation
    (fun partition => EquivariantPartitionProperReachedGraph partition poolPermutation) inventory

noncomputable def equivariantProperReachedInventoryConfigurationListing (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :
    FiniteListing (EquivariantProperReachedInventoryConfiguration vertices permutation poolPermutation inventory) :=
  equivariantHeaderInventoryConfigurationListing vertices permutation _
    (equivariantPartitionProperReachedGraphListing pools poolPermutation vertices) inventory

noncomputable def EquivariantProperReachedInventoryNumber (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) : Nat :=
  finiteCardinality ⟨equivariantProperReachedInventoryConfigurationListing pools poolPermutation vertices permutation inventory⟩

theorem equivariant_proper_reached_inventory_count_sum (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :
    EquivariantProperReachedInventoryNumber pools poolPermutation vertices permutation inventory =
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        if PartitionBlockOrbitInventory vertices partition = inventory then
          EquivariantPartitionRegionNumber vertices partition *
            EquivariantPartitionProperReachedCoreNumber pools poolPermutation vertices partition else 0)).sum :=
  equivariant_header_inventory_configuration_count vertices permutation _
    (equivariantPartitionProperReachedGraphListing pools poolPermutation vertices) inventory

end ReducibleFlow.Formal

