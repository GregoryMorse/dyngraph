module
public import EquivariantAcyclicInventoryKernel

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u}

open Classical

abbrev EquivariantHeaderInventoryConfiguration (vertices : FiniteListing V) (permutation : LabelIso V V)
    (headers : EquivariantSetPartition permutation → Type w) (inventory : Nat → Nat) :=
  {data : Sigma (fun partition : EquivariantSetPartition permutation =>
    EquivariantPartitionRegionFamily vertices partition × headers partition) //
    PartitionBlockOrbitInventory vertices data.fst = inventory}

noncomputable def equivariantHeaderInventoryConfigurationListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (headers : EquivariantSetPartition permutation → Type w)
    (headerListings : ∀ partition, FiniteListing (headers partition)) (inventory : Nat → Nat) :
    FiniteListing (EquivariantHeaderInventoryConfiguration vertices permutation headers inventory) :=
  subtypeListing (sigmaListing (equivariantSetPartitionListing vertices permutation) (fun partition =>
    productListing (equivariantPartitionRegionFamilyListing vertices partition) (headerListings partition))) _

/-- Inventory extraction for literal region decorations paired with any
finite header family. In particular this applies to pooled, reachable,
and marked header graphs without replacing them by formal weights. -/
theorem equivariant_header_inventory_configuration_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (headers : EquivariantSetPartition permutation → Type w)
    (headerListings : ∀ partition, FiniteListing (headers partition)) (inventory : Nat → Nat) :
    finiteCardinality ⟨equivariantHeaderInventoryConfigurationListing vertices permutation headers headerListings inventory⟩ =
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        if PartitionBlockOrbitInventory vertices partition = inventory then
          EquivariantPartitionRegionNumber vertices partition * finiteCardinality ⟨headerListings partition⟩ else 0)).sum := by
  have filtered := cardinality_filtered_sigma (equivariantSetPartitionListing vertices permutation)
    (fun partition => productListing (equivariantPartitionRegionFamilyListing vertices partition) (headerListings partition))
    (fun partition => PartitionBlockOrbitInventory vertices partition = inventory)
  refine filtered.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  by_cases same : PartitionBlockOrbitInventory vertices partition = inventory
  · rw [if_pos same, if_pos same]
    exact cardinality_product ⟨equivariantPartitionRegionFamilyListing vertices partition⟩
      ⟨headerListings partition⟩ _
  · rw [if_neg same, if_neg same]

end ReducibleFlow.Formal

