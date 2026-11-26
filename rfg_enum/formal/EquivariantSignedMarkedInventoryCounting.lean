module
public import EquivariantFixedMarkedSinkInventoryCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z a
variable {V : Type u}

open Classical

abbrev EquivariantSignedMarkedInventoryConfiguration (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (headers : EquivariantSaturatedMarkedSinkPartition permutation selected → Type w) (inventory : Nat → Nat) :=
  Sigma (fun partition : {p : EquivariantSaturatedMarkedSinkPartition permutation selected //
      PartitionBlockOrbitInventory vertices p.val = inventory} =>
    EquivariantPartitionRegionFamily vertices partition.val.val × headers partition.val)

noncomputable def equivariantSignedMarkedInventoryConfigurationListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (headers : EquivariantSaturatedMarkedSinkPartition permutation selected → Type w)
    (headerListings : ∀ partition, FiniteListing (headers partition)) (inventory : Nat → Nat) :
    FiniteListing (EquivariantSignedMarkedInventoryConfiguration vertices permutation selected headers inventory) :=
  sigmaListing (subtypeListing (equivariantSaturatedMarkedSinkPartitionListing vertices permutation selected)
    (fun partition => PartitionBlockOrbitInventory vertices partition.val = inventory))
    (fun partition => productListing (equivariantPartitionRegionFamilyListing vertices partition.val.val)
      (headerListings partition.val))

noncomputable def EquivariantSignedMarkedInventoryNumber (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (headers : EquivariantSaturatedMarkedSinkPartition permutation selected → Type w)
    (headerListings : ∀ partition, FiniteListing (headers partition)) (inventory : Nat → Nat) : Int :=
  ((equivariantSignedMarkedInventoryConfigurationListing vertices permutation selected headers headerListings inventory).elements.map
    (fun configuration => equivariantSaturatedSinkPartitionSign vertices configuration.fst.val)).sum

noncomputable def equivariantSignedMarkedPartitionWeight (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (headers : EquivariantSaturatedMarkedSinkPartition permutation selected → Type w)
    (headerListings : ∀ partition, FiniteListing (headers partition)) (inventory : Nat → Nat)
    (partition : EquivariantSaturatedMarkedSinkPartition permutation selected) : Int :=
  if PartitionBlockOrbitInventory vertices partition.val = inventory then
    equivariantSaturatedSinkPartitionSign vertices partition *
      ((EquivariantPartitionRegionNumber vertices partition.val * finiteCardinality ⟨headerListings partition⟩ : Nat) : Int)
  else 0

theorem equivariant_signed_marked_inventory_partition_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (headers : EquivariantSaturatedMarkedSinkPartition permutation selected → Type w)
    (headerListings : ∀ partition, FiniteListing (headers partition)) (inventory : Nat → Nat) :
    EquivariantSignedMarkedInventoryNumber vertices permutation selected headers headerListings inventory =
      ((equivariantSaturatedMarkedSinkPartitionListing vertices permutation selected).elements.map
        (equivariantSignedMarkedPartitionWeight vertices permutation selected headers headerListings inventory)).sum := by
  let partitions := subtypeListing (equivariantSaturatedMarkedSinkPartitionListing vertices permutation selected)
    (fun partition => PartitionBlockOrbitInventory vertices partition.val = inventory)
  let fibers := fun partition : {p : EquivariantSaturatedMarkedSinkPartition permutation selected //
      PartitionBlockOrbitInventory vertices p.val = inventory} =>
    productListing (equivariantPartitionRegionFamilyListing vertices partition.val.val) (headerListings partition.val)
  have rows := weighted_sigma_sum_integer partitions fibers
    (fun configuration => equivariantSaturatedSinkPartitionSign vertices configuration.fst.val)
  have inner := congrArg List.sum (List.map_congr_left (l := partitions.elements) (fun partition _ =>
    (finite_listing_constant_integer (fibers partition)
      (equivariantSaturatedSinkPartitionSign vertices partition.val)).trans
        (congrArg (fun count : Nat => equivariantSaturatedSinkPartitionSign vertices partition.val * (count : Int))
          (cardinality_product ⟨equivariantPartitionRegionFamilyListing vertices partition.val.val⟩
            ⟨headerListings partition.val⟩ ⟨fibers partition⟩))))
  exact rows.trans (inner.trans (weighted_subtype_sum_integer
    (equivariantSaturatedMarkedSinkPartitionListing vertices permutation selected)
    (fun partition => PartitionBlockOrbitInventory vertices partition.val = inventory)
    (fun partition => equivariantSaturatedSinkPartitionSign vertices partition *
      ((EquivariantPartitionRegionNumber vertices partition.val * finiteCardinality ⟨headerListings partition⟩ : Nat) : Int))))

theorem equivariant_signed_marked_inventory_scalar (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (base : EquivariantSaturatedMarkedSinkPartition permutation selected → Type w)
    (baseListings : ∀ partition, FiniteListing (base partition))
    (expanded : EquivariantSaturatedMarkedSinkPartition permutation selected → Type z)
    (expandedListings : ∀ partition, FiniteListing (expanded partition))
    (inventory : Nat → Nat) (factor : Nat)
    (counts : ∀ partition, PartitionBlockOrbitInventory vertices partition.val = inventory →
      finiteCardinality ⟨expandedListings partition⟩ = finiteCardinality ⟨baseListings partition⟩ * factor) :
    EquivariantSignedMarkedInventoryNumber vertices permutation selected expanded expandedListings inventory =
      EquivariantSignedMarkedInventoryNumber vertices permutation selected base baseListings inventory * (factor : Int) := by
  have terms : ∀ partition,
      equivariantSignedMarkedPartitionWeight vertices permutation selected expanded expandedListings inventory partition =
        equivariantSignedMarkedPartitionWeight vertices permutation selected base baseListings inventory partition * (factor : Int) := by
    intro partition
    unfold equivariantSignedMarkedPartitionWeight
    by_cases same : PartitionBlockOrbitInventory vertices partition.val = inventory
    · rw [if_pos same, if_pos same, counts partition same]
      simp only [Int.natCast_mul, Int.mul_assoc]
    · rw [if_neg same, if_neg same, Int.zero_mul]
  rw [equivariant_signed_marked_inventory_partition_sum, equivariant_signed_marked_inventory_partition_sum]
  exact (congrArg List.sum (List.map_congr_left (fun partition _ => terms partition))).trans
    (sum_map_mul_right_integer _ (factor : Int) _)

theorem equivariant_signed_marked_inventory_add (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (whole : EquivariantSaturatedMarkedSinkPartition permutation selected → Type w)
    (wholeListings : ∀ partition, FiniteListing (whole partition))
    (first : EquivariantSaturatedMarkedSinkPartition permutation selected → Type z)
    (firstListings : ∀ partition, FiniteListing (first partition))
    (second : EquivariantSaturatedMarkedSinkPartition permutation selected → Type a)
    (secondListings : ∀ partition, FiniteListing (second partition))
    (inventory : Nat → Nat)
    (counts : ∀ partition, finiteCardinality ⟨wholeListings partition⟩ =
      finiteCardinality ⟨firstListings partition⟩ + finiteCardinality ⟨secondListings partition⟩) :
    EquivariantSignedMarkedInventoryNumber vertices permutation selected whole wholeListings inventory =
      EquivariantSignedMarkedInventoryNumber vertices permutation selected first firstListings inventory +
        EquivariantSignedMarkedInventoryNumber vertices permutation selected second secondListings inventory := by
  rw [equivariant_signed_marked_inventory_partition_sum,
    equivariant_signed_marked_inventory_partition_sum, equivariant_signed_marked_inventory_partition_sum]
  refine (congrArg List.sum (List.map_congr_left ?_)).trans (sum_map_add_integer _ _ _)
  intro partition _
  unfold equivariantSignedMarkedPartitionWeight
  by_cases same : PartitionBlockOrbitInventory vertices partition.val = inventory
  · simp only [if_pos same]
    rw [counts partition, Nat.mul_add, Int.natCast_add, Int.mul_add]
  · simp only [if_neg same, Int.zero_add]

theorem equivariant_fixed_marked_sink_inventory_signed_family (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (inventory : Nat → Nat) :
    EquivariantFixedMarkedSinkInventoryNumber vertices permutation selected inventory =
      EquivariantSignedMarkedInventoryNumber vertices permutation selected
        (fun partition => EquivariantSaturatedSinkHeaderGraph partition)
        (equivariantSaturatedSinkHeaderGraphListing vertices) inventory := rfl

end ReducibleFlow.Formal

