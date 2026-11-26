module
public import EquivariantReducedMarkedSupportRecurrence
public import FiniteImageWeightedGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v p
variable {X : Type u} {A : Type v} {V : Type u} {P : Type p}

open Classical

theorem finite_tag_image_fiber_integer (source : List X) (tag : X → A) (weight : X → Int)
    (image : FiniteTagImage tag) :
    (source.map (fun value => if finiteTagImageTag tag value = image then weight value else 0)).sum =
      (source.map (fun value => if tag value = image.val then weight value else 0)).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro value _
  by_cases same : tag value = image.val
  · have imageSame : finiteTagImageTag tag value = image := Subtype.ext same
    rw [if_pos same, if_pos imageSame]
  · have imageDifferent : finiteTagImageTag tag value ≠ image := fun equality => same (congrArg Subtype.val equality)
    rw [if_neg same, if_neg imageDifferent]

abbrev EquivariantMarkedPartitionInventorySupport (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marked : InvariantPredicate permutation) :=
  FiniteTagImage (fun partition : EquivariantSaturatedMarkedSinkPartition permutation marked =>
    PartitionBlockOrbitInventory vertices partition.val)

noncomputable def equivariantMarkedPartitionInventorySupportListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marked : InvariantPredicate permutation) :
    FiniteListing (EquivariantMarkedPartitionInventorySupport vertices permutation marked) :=
  finiteTagImageListing (equivariantSaturatedMarkedSinkPartitionListing vertices permutation marked)
    (fun partition => PartitionBlockOrbitInventory vertices partition.val)

noncomputable def equivariantSignedMarkedCoreWeight (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marked : InvariantPredicate permutation)
    (headers : EquivariantSaturatedMarkedSinkPartition permutation marked → Type w)
    (headerListings : ∀ partition, FiniteListing (headers partition))
    (partition : EquivariantSaturatedMarkedSinkPartition permutation marked) : Int :=
  equivariantSaturatedSinkPartitionSign vertices partition *
    ((EquivariantPartitionRegionNumber vertices partition.val * finiteCardinality ⟨headerListings partition⟩ : Nat) : Int)

/-- Grouping a signed core by its complete inventory retains each
partition's marked-block orbit sign inside the fiber. -/
theorem equivariant_signed_marked_inventory_tag_fiber (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marked : InvariantPredicate permutation)
    (headers : EquivariantSaturatedMarkedSinkPartition permutation marked → Type w)
    (headerListings : ∀ partition, FiniteListing (headers partition))
    (inventory : EquivariantMarkedPartitionInventorySupport vertices permutation marked) :
    ((equivariantSaturatedMarkedSinkPartitionListing vertices permutation marked).elements.map (fun partition =>
      if finiteTagImageTag (fun part : EquivariantSaturatedMarkedSinkPartition permutation marked =>
          PartitionBlockOrbitInventory vertices part.val) partition = inventory then
        equivariantSignedMarkedCoreWeight vertices permutation marked headers headerListings partition
      else 0)).sum =
      EquivariantSignedMarkedInventoryNumber vertices permutation marked headers headerListings inventory.val :=
  (finite_tag_image_fiber_integer (equivariantSaturatedMarkedSinkPartitionListing vertices permutation marked).elements
    (fun partition => PartitionBlockOrbitInventory vertices partition.val)
    (equivariantSignedMarkedCoreWeight vertices permutation marked headers headerListings) inventory).trans
    (equivariant_signed_marked_inventory_partition_sum vertices permutation marked headers headerListings inventory.val).symm

theorem equivariant_marked_reachable_inventory_tag_fiber (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (inventory : EquivariantMarkedPartitionInventorySupport vertices permutation marked) :
    ((equivariantSaturatedMarkedSinkPartitionListing vertices permutation marked).elements.map (fun partition =>
      if finiteTagImageTag (fun part : EquivariantSaturatedMarkedSinkPartition permutation marked =>
          PartitionBlockOrbitInventory vertices part.val) partition = inventory then
        equivariantSignedMarkedCoreWeight vertices permutation marked
          (fun part => EquivariantSaturatedReachableMarkedPoolGraph part poolPermutation)
          (equivariantSaturatedReachableMarkedPoolGraphListing pools poolPermutation vertices) partition
      else 0)).sum =
      EquivariantMarkedReachableInventoryNumber pools poolPermutation vertices permutation marked inventory.val :=
  equivariant_signed_marked_inventory_tag_fiber vertices permutation marked
    (fun part => EquivariantSaturatedReachableMarkedPoolGraph part poolPermutation)
    (equivariantSaturatedReachableMarkedPoolGraphListing pools poolPermutation vertices) inventory

theorem equivariant_marked_sink_inventory_tag_fiber (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (inventory : EquivariantMarkedPartitionInventorySupport vertices permutation marked) :
    ((equivariantSaturatedMarkedSinkPartitionListing vertices permutation marked).elements.map (fun partition =>
      if finiteTagImageTag (fun part : EquivariantSaturatedMarkedSinkPartition permutation marked =>
          PartitionBlockOrbitInventory vertices part.val) partition = inventory then
        equivariantSignedMarkedCoreWeight vertices permutation marked (fun part => EquivariantSaturatedSinkHeaderGraph part)
          (equivariantSaturatedSinkHeaderGraphListing vertices) partition
      else 0)).sum =
      EquivariantFixedMarkedSinkInventoryNumber vertices permutation marked inventory.val :=
  (equivariant_signed_marked_inventory_tag_fiber vertices permutation marked
    (fun part => EquivariantSaturatedSinkHeaderGraph part) (equivariantSaturatedSinkHeaderGraphListing vertices) inventory).trans
    (equivariant_fixed_marked_sink_inventory_signed_family vertices permutation marked inventory.val).symm

end ReducibleFlow.Formal

