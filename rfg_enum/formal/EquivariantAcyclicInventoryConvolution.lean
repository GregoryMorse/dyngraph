module
public import EquivariantAcyclicInventoryKernel
public import FiniteImageWeightedGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

abbrev EquivariantPartitionInventorySupport (vertices : FiniteListing V) (permutation : LabelIso V V) :=
  FiniteTagImage (fun partition : EquivariantSetPartition permutation => PartitionBlockOrbitInventory vertices partition)

noncomputable def equivariantPartitionInventorySupportListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (EquivariantPartitionInventorySupport vertices permutation) :=
  finiteTagImageListing (equivariantSetPartitionListing vertices permutation) (PartitionBlockOrbitInventory vertices)

theorem equivariant_decorated_inventory_tag_fiber (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : EquivariantPartitionInventorySupport vertices permutation) :
    ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
      if finiteTagImageTag (PartitionBlockOrbitInventory vertices) partition = inventory
        then (EquivariantPartitionRegionNumber vertices partition : Int) else 0)).sum =
    (EquivariantDecoratedInventoryNumber vertices permutation inventory.val : Int) :=
  (finite_tag_image_fiber_cast (equivariantSetPartitionListing vertices permutation).elements
    (PartitionBlockOrbitInventory vertices) (EquivariantPartitionRegionNumber vertices) inventory).trans
    (congrArg (fun number : Nat => (number : Int))
      (equivariant_decorated_inventory_count_sum vertices permutation inventory.val).symm)

theorem equivariant_acyclic_inventory_tag_fiber (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : EquivariantPartitionInventorySupport vertices permutation) :
    ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
      if finiteTagImageTag (PartitionBlockOrbitInventory vertices) partition = inventory then
        ((EquivariantPartitionRegionNumber vertices partition * EquivariantPartitionAcyclicCoreNumber vertices partition : Nat) : Int)
      else 0)).sum = (EquivariantAcyclicInventoryNumber vertices permutation inventory.val : Int) :=
  (finite_tag_image_fiber_cast (equivariantSetPartitionListing vertices permutation).elements
    (PartitionBlockOrbitInventory vertices)
    (fun partition => EquivariantPartitionRegionNumber vertices partition * EquivariantPartitionAcyclicCoreNumber vertices partition)
    inventory).trans (congrArg (fun number : Nat => (number : Int))
      (equivariant_acyclic_inventory_count_sum vertices permutation inventory.val).symm)

noncomputable def equivariantSourceInventoryConvolution (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat) : Int :=
  ((equivariantPartitionInventorySupportListing (subtypeListing vertices selected.val)
    (invariantSubsetPermutation permutation selected)).elements.map (fun leftInventory =>
    ((equivariantPartitionInventorySupportListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.map (fun rightInventory =>
      (EquivariantDecoratedInventoryNumber (subtypeListing vertices selected.val)
        (invariantSubsetPermutation permutation selected) leftInventory.val : Int) *
      (EquivariantAcyclicInventoryNumber (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) rightInventory.val : Int) *
      equivariantInventorySourceCoefficient vertices permutation selected inventory leftInventory.val rightInventory.val)).sum)).sum

set_option maxHeartbeats 800000 in
theorem equivariant_source_partition_inventory_convolution (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat) :
    ((productListing
      (equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
      (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))).elements.map
      (fun parts => equivariantSplitPartitionSourceWeight vertices permutation inventory ⟨selected, parts⟩)).sum =
    equivariantSourceInventoryConvolution vertices permutation selected inventory := by
  let leftVertices := subtypeListing vertices selected.val
  let rightVertices := subtypeListing vertices (fun v => ¬ selected.val v)
  let leftPermutation := invariantSubsetPermutation permutation selected
  let rightPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)
  let leftParts := equivariantSetPartitionListing leftVertices leftPermutation
  let rightParts := equivariantSetPartitionListing rightVertices rightPermutation
  have terms := congrArg List.sum (List.map_congr_left (l := (productListing leftParts rightParts).elements)
    (fun parts _ => equivariant_split_source_inventory_coefficient vertices permutation inventory ⟨selected, parts⟩))
  have grouped := weighted_product_tag_grouping_integer leftParts rightParts
    (equivariantPartitionInventorySupportListing leftVertices leftPermutation)
    (equivariantPartitionInventorySupportListing rightVertices rightPermutation)
    (finiteTagImageTag (PartitionBlockOrbitInventory leftVertices))
    (finiteTagImageTag (PartitionBlockOrbitInventory rightVertices))
    (fun partition => (EquivariantPartitionRegionNumber leftVertices partition : Int))
    (fun partition => ((EquivariantPartitionRegionNumber rightVertices partition *
      EquivariantPartitionAcyclicCoreNumber rightVertices partition : Nat) : Int))
    (fun leftInventory rightInventory => equivariantInventorySourceCoefficient vertices permutation selected inventory
      leftInventory.val rightInventory.val)
  refine terms.trans (grouped.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro leftInventory _
  apply congrArg List.sum
  apply List.map_congr_left
  intro rightInventory _
  have leftCount := equivariant_decorated_inventory_tag_fiber leftVertices leftPermutation leftInventory
  have rightCount := equivariant_acyclic_inventory_tag_fiber rightVertices rightPermutation rightInventory
  refine congrArg (fun number : Int => number *
    equivariantInventorySourceCoefficient vertices permutation selected inventory leftInventory.val rightInventory.val)
    (congr (congrArg Int.mul ?_) ?_)
  · refine (congrArg List.sum (List.map_congr_left ?_)).trans leftCount
    intro partition _
    by_cases same : finiteTagImageTag (PartitionBlockOrbitInventory leftVertices) partition = leftInventory <;>
      simp only [same, if_true, if_false]
  · refine (congrArg List.sum (List.map_congr_left ?_)).trans rightCount
    intro partition _
    by_cases same : finiteTagImageTag (PartitionBlockOrbitInventory rightVertices) partition = rightInventory <;>
      simp only [same, if_true, if_false]

/-- Actual invariant acyclic assembly counts satisfy the B/D inventory
convolution with source-orbit signs and the proven gcd edge kernel.
Only finite represented inventories are summed; no infinite listing is assumed. -/
theorem equivariant_acyclic_inventory_convolution (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) (nonempty : Nonempty V) :
    (EquivariantAcyclicInventoryNumber vertices permutation inventory : Int) =
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        equivariantSourceInventoryConvolution vertices permutation selected inventory)).sum :=
  (equivariant_acyclic_inventory_support_sum vertices permutation inventory nonempty).trans
    (congrArg List.sum (List.map_congr_left (fun selected _ =>
      equivariant_source_partition_inventory_convolution vertices permutation selected inventory)))

end ReducibleFlow.Formal

