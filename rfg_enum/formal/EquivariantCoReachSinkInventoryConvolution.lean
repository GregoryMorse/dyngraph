module
public import EquivariantCoReachedSplitPartitionRecurrence
public import EquivariantReachableInventoryConvolution

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

noncomputable def equivariantInventoryCoReachedCoefficient (_vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (inventory leftInventory rightInventory : Nat → Nat) : Int :=
  if selected = allInvariantPredicate permutation then 0 else
    if addOrbitInventories leftInventory rightInventory = inventory then
      1
    else 0

theorem equivariant_split_coreached_inventory_coefficient (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) (data : EquivariantMarkedPartitionSplit permutation) :
    equivariantSplitPartitionCoReachedWeight pools poolPermutation vertices permutation inventory data =
    ((EquivariantPartitionRegionNumber (subtypeListing vertices data.fst.val) data.snd.fst *
      EquivariantPartitionCoReachSinkCoreNumber pools poolPermutation (subtypeListing vertices data.fst.val) data.snd.fst : Nat) : Int) *
      ((EquivariantPartitionRegionNumber (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd *
        EquivariantPartitionReachableCoreNumber (sumListing pools (subtypeListing vertices data.fst.val))
          (poolPermutation.sum (invariantSubsetPermutation permutation data.fst))
          (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd : Nat) : Int) *
      equivariantInventoryCoReachedCoefficient vertices permutation data.fst inventory
        (PartitionBlockOrbitInventory (subtypeListing vertices data.fst.val) data.snd.fst)
        (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd) := by
  unfold equivariantSplitPartitionCoReachedWeight equivariantInventoryCoReachedCoefficient
  by_cases full : data.fst = allInvariantPredicate permutation
  · simp only [if_pos full, Int.mul_zero]
  · simp only [if_neg full]
    by_cases same : addOrbitInventories
        (PartitionBlockOrbitInventory (subtypeListing vertices data.fst.val) data.snd.fst)
        (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd) = inventory
    · simp only [if_pos same, Int.mul_one]
    · simp only [if_neg same, Int.mul_zero]

theorem equivariant_coreached_inventory_decorated_tag_fiber (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : EquivariantPartitionInventorySupport vertices permutation) :
    ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
      if finiteTagImageTag (PartitionBlockOrbitInventory vertices) partition = inventory then
        ((EquivariantPartitionRegionNumber vertices partition *
          EquivariantPartitionCoReachSinkCoreNumber pools poolPermutation vertices partition : Nat) : Int)
      else 0)).sum = (EquivariantCoReachSinkInventoryNumber pools poolPermutation vertices permutation inventory.val : Int) :=
  (finite_tag_image_fiber_cast (equivariantSetPartitionListing vertices permutation).elements
    (PartitionBlockOrbitInventory vertices)
    (fun partition => EquivariantPartitionRegionNumber vertices partition *
      EquivariantPartitionCoReachSinkCoreNumber pools poolPermutation vertices partition) inventory).trans
    (congrArg (fun number : Nat => (number : Int))
      (equivariant_coreach_sink_inventory_decorated_partition_sum pools poolPermutation vertices permutation inventory.val).symm)

noncomputable def equivariantCoReachedInventoryConvolution (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat) : Int :=
  ((equivariantPartitionInventorySupportListing (subtypeListing vertices selected.val)
    (invariantSubsetPermutation permutation selected)).elements.map (fun leftInventory =>
    ((equivariantPartitionInventorySupportListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.map (fun rightInventory =>
      (EquivariantCoReachSinkInventoryNumber pools poolPermutation (subtypeListing vertices selected.val)
        (invariantSubsetPermutation permutation selected) leftInventory.val : Int) *
      (EquivariantReachableInventoryNumber (sumListing pools (subtypeListing vertices selected.val))
        (poolPermutation.sum (invariantSubsetPermutation permutation selected))
        (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) rightInventory.val : Int) *
      equivariantInventoryCoReachedCoefficient vertices permutation selected inventory leftInventory.val rightInventory.val)).sum)).sum

set_option maxHeartbeats 800000 in
theorem equivariant_coreached_partition_inventory_convolution (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat) :
    ((productListing
      (equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
      (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))).elements.map
      (fun parts => equivariantSplitPartitionCoReachedWeight pools poolPermutation vertices permutation inventory ⟨selected, parts⟩)).sum =
    equivariantCoReachedInventoryConvolution pools poolPermutation vertices permutation selected inventory := by
  let leftVertices := subtypeListing vertices selected.val
  let rightVertices := subtypeListing vertices (fun v => ¬ selected.val v)
  let leftPermutation := invariantSubsetPermutation permutation selected
  let rightPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)
  let leftParts := equivariantSetPartitionListing leftVertices leftPermutation
  let rightParts := equivariantSetPartitionListing rightVertices rightPermutation
  have terms := congrArg List.sum (List.map_congr_left (l := (productListing leftParts rightParts).elements)
    (fun parts _ => equivariant_split_coreached_inventory_coefficient pools poolPermutation vertices permutation inventory ⟨selected, parts⟩))
  have grouped := weighted_product_tag_grouping_integer leftParts rightParts
    (equivariantPartitionInventorySupportListing leftVertices leftPermutation)
    (equivariantPartitionInventorySupportListing rightVertices rightPermutation)
    (finiteTagImageTag (PartitionBlockOrbitInventory leftVertices))
    (finiteTagImageTag (PartitionBlockOrbitInventory rightVertices))
    (fun partition => ((EquivariantPartitionRegionNumber leftVertices partition *
      EquivariantPartitionCoReachSinkCoreNumber pools poolPermutation leftVertices partition : Nat) : Int))
    (fun partition => ((EquivariantPartitionRegionNumber rightVertices partition *
      EquivariantPartitionReachableCoreNumber (sumListing pools leftVertices)
        (poolPermutation.sum leftPermutation) rightVertices partition : Nat) : Int))
    (fun leftInventory rightInventory => equivariantInventoryCoReachedCoefficient vertices permutation selected inventory
      leftInventory.val rightInventory.val)
  refine terms.trans (grouped.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro leftInventory _
  apply congrArg List.sum
  apply List.map_congr_left
  intro rightInventory _
  have leftCount := equivariant_coreached_inventory_decorated_tag_fiber pools poolPermutation leftVertices leftPermutation leftInventory
  have rightCount := equivariant_reachable_inventory_tag_fiber (sumListing pools leftVertices)
    (poolPermutation.sum leftPermutation) rightVertices rightPermutation rightInventory
  refine congrArg (fun number : Int => number *
    equivariantInventoryCoReachedCoefficient vertices permutation selected inventory leftInventory.val rightInventory.val)
    (congr (congrArg Int.mul ?_) ?_)
  · refine (congrArg List.sum (List.map_congr_left ?_)).trans leftCount
    intro partition _
    by_cases same : finiteTagImageTag (PartitionBlockOrbitInventory leftVertices) partition = leftInventory <;>
      simp only [same, if_true, if_false]
  · refine (congrArg List.sum (List.map_congr_left ?_)).trans rightCount
    intro partition _
    by_cases same : finiteTagImageTag (PartitionBlockOrbitInventory rightVertices) partition = rightInventory <;>
      simp only [same, if_true, if_false]

theorem equivariant_proper_coreached_inventory_convolution (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :
    (EquivariantProperCoReachedInventoryNumber pools poolPermutation vertices permutation inventory : Int) =
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        equivariantCoReachedInventoryConvolution pools poolPermutation vertices permutation selected inventory)).sum :=
  (equivariant_proper_coreached_inventory_support_sum pools poolPermutation vertices permutation inventory).trans
    (congrArg List.sum (List.map_congr_left (fun selected _ =>
      equivariant_coreached_partition_inventory_convolution pools poolPermutation vertices permutation selected inventory)))

/-- Actual co-reaching assembly coefficients, with the proper-support
population expressed as the complete E/A convolution. The pool action
on the remainder includes every selected vertex, not just its headers. -/
theorem equivariant_coreach_sink_inventory_convolution (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :
    (EquivariantCoReachSinkInventoryNumber pools poolPermutation vertices permutation inventory : Int) =
      (2 ^ (quotientListing vertices (permutationOrbitSetoid permutation)).elements.length : Nat) *
        (EquivariantReachableInventoryNumber pools poolPermutation vertices permutation inventory : Int) -
        ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
          equivariantCoReachedInventoryConvolution pools poolPermutation vertices permutation selected inventory)).sum := by
  have recurrence := equivariant_coreach_sink_inventory_subtraction pools poolPermutation vertices permutation inventory
  rw [equivariant_proper_coreached_inventory_convolution pools poolPermutation vertices permutation inventory] at recurrence
  exact recurrence

end ReducibleFlow.Formal

