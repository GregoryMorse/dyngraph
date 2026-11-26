module
public import EquivariantMarkedSinkInventorySplitting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def equivariantInventoryMarkedSinkCoefficient (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (inventory markedInventory unmarkedInventory : Nat → Nat) : Int :=
  if addOrbitInventories markedInventory unmarkedInventory = inventory then
    AlternatingSign (NatPrefixSum ((subtypeListing vertices selected.val).elements.length + 1) markedInventory) *
      (2 ^ OrbitInventoryEdgeKernel (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length
        (subtypeListing vertices selected.val).elements.length
        (PermutationOrbitInventory (subtypeListing vertices (fun v => ¬ selected.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))
        markedInventory : Nat)
  else 0

theorem equivariant_split_marked_sink_inventory_coefficient (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (inventory : Nat → Nat)
    (parts : EquivariantSetPartition (invariantSubsetPermutation permutation selected) ×
      EquivariantSetPartition (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) :
    equivariantSplitFixedSinkPartitionWeight vertices permutation selected inventory parts =
      (EquivariantPartitionRegionNumber (subtypeListing vertices selected.val) parts.fst : Int) *
        ((EquivariantPartitionRegionNumber (subtypeListing vertices (fun v => ¬ selected.val v)) parts.snd *
          EquivariantPartitionAcyclicCoreNumber (subtypeListing vertices (fun v => ¬ selected.val v)) parts.snd : Nat) : Int) *
        equivariantInventoryMarkedSinkCoefficient vertices permutation selected inventory
          (PartitionBlockOrbitInventory (subtypeListing vertices selected.val) parts.fst)
          (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ selected.val v)) parts.snd) := by
  unfold equivariantSplitFixedSinkPartitionWeight equivariantInventoryMarkedSinkCoefficient
  rw [equivariant_partition_orbit_count_inventory, equivariant_partition_reached_cross_inventory_kernel]
  by_cases same : addOrbitInventories
      (PartitionBlockOrbitInventory (subtypeListing vertices selected.val) parts.fst)
      (PartitionBlockOrbitInventory (subtypeListing vertices (fun v => ¬ selected.val v)) parts.snd) = inventory
  · simp only [if_pos same]
  · simp only [if_neg same, Int.mul_zero]

noncomputable def equivariantMarkedSinkInventoryConvolution (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat) : Int :=
  ((equivariantPartitionInventorySupportListing (subtypeListing vertices selected.val)
    (invariantSubsetPermutation permutation selected)).elements.map (fun leftInventory =>
    ((equivariantPartitionInventorySupportListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.map (fun rightInventory =>
      (EquivariantDecoratedInventoryNumber (subtypeListing vertices selected.val)
        (invariantSubsetPermutation permutation selected) leftInventory.val : Int) *
      (EquivariantAcyclicInventoryNumber (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) rightInventory.val : Int) *
      equivariantInventoryMarkedSinkCoefficient vertices permutation selected inventory leftInventory.val rightInventory.val)).sum)).sum

set_option maxHeartbeats 800000 in
theorem equivariant_marked_sink_partition_inventory_convolution (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat) :
    ((productListing
      (equivariantSetPartitionListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
      (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))).elements.map
      (fun parts => equivariantSplitFixedSinkPartitionWeight vertices permutation selected inventory parts)).sum =
    equivariantMarkedSinkInventoryConvolution vertices permutation selected inventory := by
  let leftVertices := subtypeListing vertices selected.val
  let rightVertices := subtypeListing vertices (fun v => ¬ selected.val v)
  let leftPermutation := invariantSubsetPermutation permutation selected
  let rightPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)
  let leftParts := equivariantSetPartitionListing leftVertices leftPermutation
  let rightParts := equivariantSetPartitionListing rightVertices rightPermutation
  have terms := congrArg List.sum (List.map_congr_left (l := (productListing leftParts rightParts).elements)
    (fun parts _ => equivariant_split_marked_sink_inventory_coefficient vertices permutation selected inventory parts))
  have grouped := weighted_product_tag_grouping_integer leftParts rightParts
    (equivariantPartitionInventorySupportListing leftVertices leftPermutation)
    (equivariantPartitionInventorySupportListing rightVertices rightPermutation)
    (finiteTagImageTag (PartitionBlockOrbitInventory leftVertices))
    (finiteTagImageTag (PartitionBlockOrbitInventory rightVertices))
    (fun partition => (EquivariantPartitionRegionNumber leftVertices partition : Int))
    (fun partition => ((EquivariantPartitionRegionNumber rightVertices partition *
      EquivariantPartitionAcyclicCoreNumber rightVertices partition : Nat) : Int))
    (fun leftInventory rightInventory => equivariantInventoryMarkedSinkCoefficient vertices permutation selected inventory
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
    equivariantInventoryMarkedSinkCoefficient vertices permutation selected inventory leftInventory.val rightInventory.val)
    (congr (congrArg Int.mul ?_) ?_)
  · refine (congrArg List.sum (List.map_congr_left ?_)).trans leftCount
    intro partition _
    by_cases same : finiteTagImageTag (PartitionBlockOrbitInventory leftVertices) partition = leftInventory <;>
      simp only [same, if_true, if_false]
  · refine (congrArg List.sum (List.map_congr_left ?_)).trans rightCount
    intro partition _
    by_cases same : finiteTagImageTag (PartitionBlockOrbitInventory rightVertices) partition = rightInventory <;>
      simp only [same, if_true, if_false]

/-- The literal signed marked D inventory table equals the finite B/D
convolution. The sign counts marked block orbits; the gcd kernel counts
only the allowed unmarked-to-marked edge orbits. -/
theorem equivariant_fixed_marked_sink_inventory_convolution (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (inventory : Nat → Nat) :
    EquivariantFixedMarkedSinkInventoryNumber vertices permutation selected inventory =
      equivariantMarkedSinkInventoryConvolution vertices permutation selected inventory :=
  (equivariant_fixed_marked_sink_inventory_split_sum vertices permutation selected inventory).trans
    (equivariant_marked_sink_partition_inventory_convolution vertices permutation selected inventory)

end ReducibleFlow.Formal


