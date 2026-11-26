module
public import EquivariantReachedSplitPartitionRecurrence
public import EquivariantAcyclicInventoryConvolution

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

noncomputable def equivariantInventoryReachedCoefficient (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (inventory leftInventory rightInventory : Nat → Nat) : Int :=
  if selected = allInvariantPredicate permutation then 0 else
    if addOrbitInventories leftInventory rightInventory = inventory then
      (2 ^ OrbitInventoryEdgeKernel (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length
        (subtypeListing vertices selected.val).elements.length
        (PermutationOrbitInventory (subtypeListing vertices (fun v => ¬ selected.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) leftInventory : Nat)
    else 0

theorem equivariant_split_reached_inventory_coefficient (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) (data : EquivariantMarkedPartitionSplit permutation) :
    equivariantSplitPartitionReachedWeight pools poolPermutation vertices permutation inventory data =
    ((EquivariantPartitionRegionNumber (subtypeListing vertices data.fst.val) data.snd.fst *
      EquivariantPartitionReachableCoreNumber pools poolPermutation (subtypeListing vertices data.fst.val) data.snd.fst : Nat) : Int) *
      ((EquivariantPartitionRegionNumber (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd *
        EquivariantPartitionAcyclicCoreNumber (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd : Nat) : Int) *
      equivariantInventoryReachedCoefficient vertices permutation data.fst inventory
        (PartitionBlockOrbitInventory (subtypeListing vertices data.fst.val) data.snd.fst)
        (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd) := by
  unfold equivariantSplitPartitionReachedWeight equivariantInventoryReachedCoefficient
  rw [equivariant_partition_reached_cross_inventory_kernel]
  by_cases full : data.fst = allInvariantPredicate permutation
  · simp only [if_pos full, Int.mul_zero]
  · simp only [if_neg full]
    by_cases same : addOrbitInventories
        (PartitionBlockOrbitInventory (subtypeListing vertices data.fst.val) data.snd.fst)
        (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ data.fst.val v)) data.snd.snd) = inventory
    · simp only [if_pos same]
    · simp only [if_neg same, Int.mul_zero]

theorem equivariant_reachable_inventory_tag_fiber (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : EquivariantPartitionInventorySupport vertices permutation) :
    ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
      if finiteTagImageTag (PartitionBlockOrbitInventory vertices) partition = inventory then
        ((EquivariantPartitionRegionNumber vertices partition *
          EquivariantPartitionReachableCoreNumber pools poolPermutation vertices partition : Nat) : Int)
      else 0)).sum = (EquivariantReachableInventoryNumber pools poolPermutation vertices permutation inventory.val : Int) :=
  (finite_tag_image_fiber_cast (equivariantSetPartitionListing vertices permutation).elements
    (PartitionBlockOrbitInventory vertices)
    (fun partition => EquivariantPartitionRegionNumber vertices partition *
      EquivariantPartitionReachableCoreNumber pools poolPermutation vertices partition) inventory).trans
    (congrArg (fun number : Nat => (number : Int))
      (equivariant_reachable_inventory_count_sum pools poolPermutation vertices permutation inventory.val).symm)

noncomputable def equivariantReachedInventoryConvolution (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat) : Int :=
  ((equivariantPartitionInventorySupportListing (subtypeListing vertices selected.val)
    (invariantSubsetPermutation permutation selected)).elements.map (fun leftInventory =>
    ((equivariantPartitionInventorySupportListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.map (fun rightInventory =>
      (EquivariantReachableInventoryNumber pools poolPermutation (subtypeListing vertices selected.val)
        (invariantSubsetPermutation permutation selected) leftInventory.val : Int) *
      (EquivariantAcyclicInventoryNumber (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) rightInventory.val : Int) *
      equivariantInventoryReachedCoefficient vertices permutation selected inventory leftInventory.val rightInventory.val)).sum)).sum

set_option maxHeartbeats 800000 in
theorem equivariant_reached_partition_inventory_convolution (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat) :
    ((productListing
      (equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
      (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))).elements.map
      (fun parts => equivariantSplitPartitionReachedWeight pools poolPermutation vertices permutation inventory ⟨selected, parts⟩)).sum =
    equivariantReachedInventoryConvolution pools poolPermutation vertices permutation selected inventory := by
  let leftVertices := subtypeListing vertices selected.val
  let rightVertices := subtypeListing vertices (fun v => ¬ selected.val v)
  let leftPermutation := invariantSubsetPermutation permutation selected
  let rightPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)
  let leftParts := equivariantSetPartitionListing leftVertices leftPermutation
  let rightParts := equivariantSetPartitionListing rightVertices rightPermutation
  have terms := congrArg List.sum (List.map_congr_left (l := (productListing leftParts rightParts).elements)
    (fun parts _ => equivariant_split_reached_inventory_coefficient pools poolPermutation vertices permutation inventory ⟨selected, parts⟩))
  have grouped := weighted_product_tag_grouping_integer leftParts rightParts
    (equivariantPartitionInventorySupportListing leftVertices leftPermutation)
    (equivariantPartitionInventorySupportListing rightVertices rightPermutation)
    (finiteTagImageTag (PartitionBlockOrbitInventory leftVertices))
    (finiteTagImageTag (PartitionBlockOrbitInventory rightVertices))
    (fun partition => ((EquivariantPartitionRegionNumber leftVertices partition *
      EquivariantPartitionReachableCoreNumber pools poolPermutation leftVertices partition : Nat) : Int))
    (fun partition => ((EquivariantPartitionRegionNumber rightVertices partition *
      EquivariantPartitionAcyclicCoreNumber rightVertices partition : Nat) : Int))
    (fun leftInventory rightInventory => equivariantInventoryReachedCoefficient vertices permutation selected inventory
      leftInventory.val rightInventory.val)
  refine terms.trans (grouped.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro leftInventory _
  apply congrArg List.sum
  apply List.map_congr_left
  intro rightInventory _
  have leftCount := equivariant_reachable_inventory_tag_fiber pools poolPermutation leftVertices leftPermutation leftInventory
  have rightCount := equivariant_acyclic_inventory_tag_fiber rightVertices rightPermutation rightInventory
  refine congrArg (fun number : Int => number *
    equivariantInventoryReachedCoefficient vertices permutation selected inventory leftInventory.val rightInventory.val)
    (congr (congrArg Int.mul ?_) ?_)
  · refine (congrArg List.sum (List.map_congr_left ?_)).trans leftCount
    intro partition _
    by_cases same : finiteTagImageTag (PartitionBlockOrbitInventory leftVertices) partition = leftInventory <;>
      simp only [same, if_true, if_false]
  · refine (congrArg List.sum (List.map_congr_left ?_)).trans rightCount
    intro partition _
    by_cases same : finiteTagImageTag (PartitionBlockOrbitInventory rightVertices) partition = rightInventory <;>
      simp only [same, if_true, if_false]

theorem equivariant_proper_reached_inventory_convolution (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :
    (EquivariantProperReachedInventoryNumber pools poolPermutation vertices permutation inventory : Int) =
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        equivariantReachedInventoryConvolution pools poolPermutation vertices permutation selected inventory)).sum :=
  (equivariant_proper_reached_inventory_support_sum pools poolPermutation vertices permutation inventory).trans
    (congrArg List.sum (List.map_congr_left (fun selected _ =>
      equivariant_reached_partition_inventory_convolution pools poolPermutation vertices permutation selected inventory)))

/-- The actual A-table recurrence: all invariant pool feeds into the
D table, minus proper reached supports grouped into finite A/D fibers
with the exact inventory-only right-to-left gcd kernel. -/
theorem equivariant_reachable_inventory_convolution (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (inventory : Nat → Nat) :
    (EquivariantReachableInventoryNumber pools poolPermutation vertices permutation inventory : Int) =
      (EquivariantAcyclicInventoryNumber vertices permutation inventory : Int) *
        (2 ^ OrbitInventoryEdgeKernel pools.elements.length vertices.elements.length
          (PermutationOrbitInventory pools poolPermutation) inventory : Nat) -
        ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
          equivariantReachedInventoryConvolution pools poolPermutation vertices permutation selected inventory)).sum := by
  have recurrence := equivariant_reachable_inventory_subtraction pools poolPermutation vertices permutation inventory
  rw [equivariant_proper_reached_inventory_convolution pools poolPermutation vertices permutation inventory] at recurrence
  exact recurrence

end ReducibleFlow.Formal

