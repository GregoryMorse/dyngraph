module
public import EquivariantPointedCoReachedSplitPartitionRecurrence
public import EquivariantReachableInventoryConvolution

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

noncomputable def equivariantInventoryPointedCoReachedCoefficient (_vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (inventory leftInventory rightInventory : Nat → Nat) : Int :=
  if selected = allInvariantPredicate permutation then 0 else
    if addOrbitInventories leftInventory rightInventory = inventory then
      1
    else 0

theorem equivariant_split_pointed_coreached_inventory_coefficient (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (exit : V) (inventory : Nat → Nat) (data : EquivariantMarkedPartitionSplit permutation)
    (inside : data.fst.val exit) :
    equivariantSplitPartitionPointedCoReachedWeight pools poolPermutation vertices permutation exit inventory data =
    ((EquivariantPartitionRegionNumber (subtypeListing vertices data.fst.val) data.snd.fst *
      EquivariantPartitionCoReachPointedCoreNumber pools poolPermutation (subtypeListing vertices data.fst.val)
        data.snd.fst ⟨exit, inside⟩ : Nat) : Int) *
      ((EquivariantPartitionRegionNumber (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd *
        EquivariantPartitionReachableCoreNumber (sumListing pools (subtypeListing vertices data.fst.val))
          (poolPermutation.sum (invariantSubsetPermutation permutation data.fst))
          (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd : Nat) : Int) *
      equivariantInventoryPointedCoReachedCoefficient vertices permutation data.fst inventory
        (PartitionBlockOrbitInventory (subtypeListing vertices data.fst.val) data.snd.fst)
        (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd) := by
  unfold equivariantSplitPartitionPointedCoReachedWeight equivariantInventoryPointedCoReachedCoefficient
  by_cases full : data.fst = allInvariantPredicate permutation
  · simp only [if_pos full, Int.mul_zero]
  · simp only [if_neg full, dif_pos inside]
    by_cases same : addOrbitInventories
        (PartitionBlockOrbitInventory (subtypeListing vertices data.fst.val) data.snd.fst)
        (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd) = inventory
    · simp only [if_pos same, Int.mul_one]
    · simp only [if_neg same, Int.mul_zero]

theorem equivariant_pointed_coreached_inventory_decorated_tag_fiber (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (exit : V) (inventory : EquivariantPartitionInventorySupport vertices permutation) :
    ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
      if finiteTagImageTag (PartitionBlockOrbitInventory vertices) partition = inventory then
        ((EquivariantPartitionRegionNumber vertices partition *
          EquivariantPartitionCoReachPointedCoreNumber pools poolPermutation vertices partition exit : Nat) : Int)
      else 0)).sum = (EquivariantCoReachPointedInventoryNumber pools poolPermutation vertices permutation exit inventory.val : Int) :=
  (finite_tag_image_fiber_cast (equivariantSetPartitionListing vertices permutation).elements
    (PartitionBlockOrbitInventory vertices)
    (fun partition => EquivariantPartitionRegionNumber vertices partition *
      EquivariantPartitionCoReachPointedCoreNumber pools poolPermutation vertices partition exit) inventory).trans
    (congrArg (fun number : Nat => (number : Int))
      (equivariant_coreach_pointed_inventory_decorated_partition_sum pools poolPermutation vertices permutation exit inventory.val).symm)

noncomputable def equivariantPointedCoReachedInventoryConvolution (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (exit : V) (inventory : Nat → Nat) : Int :=
  if inside : selected.val exit then
    ((equivariantPartitionInventorySupportListing (subtypeListing vertices selected.val)
    (invariantSubsetPermutation permutation selected)).elements.map (fun leftInventory =>
    ((equivariantPartitionInventorySupportListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.map (fun rightInventory =>
      (EquivariantCoReachPointedInventoryNumber pools poolPermutation (subtypeListing vertices selected.val)
        (invariantSubsetPermutation permutation selected) ⟨exit, inside⟩ leftInventory.val : Int) *
      (EquivariantReachableInventoryNumber (sumListing pools (subtypeListing vertices selected.val))
        (poolPermutation.sum (invariantSubsetPermutation permutation selected))
        (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) rightInventory.val : Int) *
      equivariantInventoryPointedCoReachedCoefficient vertices permutation selected inventory leftInventory.val rightInventory.val)).sum)).sum
  else 0

set_option maxHeartbeats 800000 in
theorem equivariant_pointed_coreached_partition_inventory_convolution (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (exit : V) (inventory : Nat → Nat) :
    ((productListing
      (equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
      (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))).elements.map
      (fun parts => equivariantSplitPartitionPointedCoReachedWeight pools poolPermutation vertices permutation exit inventory ⟨selected, parts⟩)).sum =
    equivariantPointedCoReachedInventoryConvolution pools poolPermutation vertices permutation selected exit inventory := by
  by_cases inside : selected.val exit
  · rw [equivariantPointedCoReachedInventoryConvolution, dif_pos inside]
    let leftVertices := subtypeListing vertices selected.val
    let rightVertices := subtypeListing vertices (fun v => ¬ selected.val v)
    let leftPermutation := invariantSubsetPermutation permutation selected
    let rightPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)
    let leftParts := equivariantSetPartitionListing leftVertices leftPermutation
    let rightParts := equivariantSetPartitionListing rightVertices rightPermutation
    have terms := congrArg List.sum (List.map_congr_left (l := (productListing leftParts rightParts).elements)
      (fun parts _ => equivariant_split_pointed_coreached_inventory_coefficient pools poolPermutation vertices permutation exit inventory ⟨selected, parts⟩ inside))
    have grouped := weighted_product_tag_grouping_integer leftParts rightParts
      (equivariantPartitionInventorySupportListing leftVertices leftPermutation)
      (equivariantPartitionInventorySupportListing rightVertices rightPermutation)
      (finiteTagImageTag (PartitionBlockOrbitInventory leftVertices))
      (finiteTagImageTag (PartitionBlockOrbitInventory rightVertices))
      (fun partition => ((EquivariantPartitionRegionNumber leftVertices partition *
        EquivariantPartitionCoReachPointedCoreNumber pools poolPermutation leftVertices partition ⟨exit, inside⟩ : Nat) : Int))
      (fun partition => ((EquivariantPartitionRegionNumber rightVertices partition *
        EquivariantPartitionReachableCoreNumber (sumListing pools leftVertices)
          (poolPermutation.sum leftPermutation) rightVertices partition : Nat) : Int))
      (fun leftInventory rightInventory => equivariantInventoryPointedCoReachedCoefficient vertices permutation selected inventory
        leftInventory.val rightInventory.val)
    refine terms.trans (grouped.trans ?_)
    apply congrArg List.sum
    apply List.map_congr_left
    intro leftInventory _
    apply congrArg List.sum
    apply List.map_congr_left
    intro rightInventory _
    have leftCount := equivariant_pointed_coreached_inventory_decorated_tag_fiber pools poolPermutation leftVertices leftPermutation ⟨exit, inside⟩ leftInventory
    have rightCount := equivariant_reachable_inventory_tag_fiber (sumListing pools leftVertices)
      (poolPermutation.sum leftPermutation) rightVertices rightPermutation rightInventory
    refine congrArg (fun number : Int => number *
      equivariantInventoryPointedCoReachedCoefficient vertices permutation selected inventory leftInventory.val rightInventory.val)
      (congr (congrArg Int.mul ?_) ?_)
    · refine (congrArg List.sum (List.map_congr_left ?_)).trans leftCount
      intro partition _
      by_cases same : finiteTagImageTag (PartitionBlockOrbitInventory leftVertices) partition = leftInventory <;>
        simp only [same, if_true, if_false]
    · refine (congrArg List.sum (List.map_congr_left ?_)).trans rightCount
      intro partition _
      by_cases same : finiteTagImageTag (PartitionBlockOrbitInventory rightVertices) partition = rightInventory <;>
        simp only [same, if_true, if_false]
  
  · rw [equivariantPointedCoReachedInventoryConvolution, dif_neg inside]
    refine (congrArg List.sum (List.map_congr_left ?_)).trans (sum_map_zero_integer _)
    intro parts _
    unfold equivariantSplitPartitionPointedCoReachedWeight
    by_cases full : selected = allInvariantPredicate permutation
    · simp only [if_pos full]
    · simp only [if_neg full, dif_neg inside]

theorem equivariant_proper_pointed_coreached_inventory_convolution (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (exit : V) (inventory : Nat → Nat) :
    (EquivariantProperPointedCoReachedInventoryNumber pools poolPermutation vertices permutation exit inventory : Int) =
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        equivariantPointedCoReachedInventoryConvolution pools poolPermutation vertices permutation selected exit inventory)).sum :=
  (equivariant_proper_pointed_coreached_inventory_support_sum pools poolPermutation vertices permutation exit inventory).trans
    (congrArg List.sum (List.map_congr_left (fun selected _ =>
      equivariant_pointed_coreached_partition_inventory_convolution pools poolPermutation vertices permutation selected exit inventory)))

/-- Actual pointed co-reaching assembly coefficients, with the proper-support
population expressed as the complete F/A convolution. The pool action
on the remainder includes every selected vertex, not just its headers. -/
theorem equivariant_coreach_pointed_inventory_convolution (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (exit : V) (fixed : permutation.forward exit = exit) (inventory : Nat → Nat) :
    (EquivariantCoReachPointedInventoryNumber pools poolPermutation vertices permutation exit inventory : Int) =
      (EquivariantReachableInventoryNumber pools poolPermutation vertices permutation inventory : Int) -
        ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
          equivariantPointedCoReachedInventoryConvolution pools poolPermutation vertices permutation selected exit inventory)).sum := by
  have recurrence := equivariant_coreach_pointed_inventory_subtraction pools poolPermutation vertices permutation exit fixed inventory
  rw [equivariant_proper_pointed_coreached_inventory_convolution pools poolPermutation vertices permutation exit inventory] at recurrence
  exact recurrence

end ReducibleFlow.Formal

