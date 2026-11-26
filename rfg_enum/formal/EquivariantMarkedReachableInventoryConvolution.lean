module
public import EquivariantMarkedReachedInventoryCoefficient
public import FiniteSignedFiberProductGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

noncomputable def equivariantMarkedReachedInventoryConvolution (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked support : InvariantPredicate permutation) (inventory : Nat → Nat) : Int :=
  let leftVertices := subtypeListing vertices support.val
  let rightVertices := subtypeListing vertices (fun vertex => ¬ support.val vertex)
  let leftPermutation := invariantSubsetPermutation permutation support
  let rightPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation support)
  let leftMarks := invariantPredicateRestriction permutation support marked
  let rightMarks := invariantPredicateRestriction permutation (complementInvariantPredicate permutation support) marked
  ((equivariantMarkedPartitionInventorySupportListing leftVertices leftPermutation leftMarks).elements.map (fun leftInventory =>
    ((equivariantMarkedPartitionInventorySupportListing rightVertices rightPermutation rightMarks).elements.map (fun rightInventory =>
      EquivariantMarkedReachableInventoryNumber pools poolPermutation leftVertices leftPermutation leftMarks leftInventory.val *
      EquivariantFixedMarkedSinkInventoryNumber rightVertices rightPermutation rightMarks rightInventory.val *
      equivariantInventoryMarkedReachedCoefficient vertices permutation marked support inventory leftInventory.val rightInventory.val)).sum)).sum

set_option maxHeartbeats 2000000 in
theorem equivariant_marked_reached_partition_inventory_convolution (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked support : InvariantPredicate permutation) (inventory : Nat → Nat) :
    ((equivariantSplitMarkedSinkPartitionListing vertices permutation marked support).elements.map (fun parts =>
      equivariantReducedMarkedSupportWeight pools poolPermutation vertices permutation marked inventory ⟨support, parts⟩)).sum =
      equivariantMarkedReachedInventoryConvolution pools poolPermutation vertices permutation marked support inventory := by
  let leftVertices := subtypeListing vertices support.val
  let rightVertices := subtypeListing vertices (fun vertex => ¬ support.val vertex)
  let leftPermutation := invariantSubsetPermutation permutation support
  let rightPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation support)
  let leftMarks := invariantPredicateRestriction permutation support marked
  let rightMarks := invariantPredicateRestriction permutation (complementInvariantPredicate permutation support) marked
  let leftParts := equivariantSaturatedMarkedSinkPartitionListing leftVertices leftPermutation leftMarks
  let rightParts := equivariantSaturatedMarkedSinkPartitionListing rightVertices rightPermutation rightMarks
  let leftTag := fun partition : EquivariantSaturatedMarkedSinkPartition leftPermutation leftMarks =>
    PartitionBlockOrbitInventory leftVertices partition.val
  let rightTag := fun partition : EquivariantSaturatedMarkedSinkPartition rightPermutation rightMarks =>
    PartitionBlockOrbitInventory rightVertices partition.val
  let leftWeight := equivariantSignedMarkedCoreWeight leftVertices leftPermutation leftMarks
    (fun partition => EquivariantSaturatedReachableMarkedPoolGraph partition poolPermutation)
    (equivariantSaturatedReachableMarkedPoolGraphListing pools poolPermutation leftVertices)
  let rightWeight := equivariantSignedMarkedCoreWeight rightVertices rightPermutation rightMarks
    (fun partition => EquivariantSaturatedSinkHeaderGraph partition) (equivariantSaturatedSinkHeaderGraphListing rightVertices)
  have terms := congrArg List.sum (List.map_congr_left (l := (productListing leftParts rightParts).elements)
    (fun parts _ => equivariant_reduced_marked_inventory_coefficient pools poolPermutation vertices permutation marked inventory ⟨support, parts⟩))
  have grouped := weighted_product_tag_fibers_integer leftParts rightParts
    (equivariantMarkedPartitionInventorySupportListing leftVertices leftPermutation leftMarks)
    (equivariantMarkedPartitionInventorySupportListing rightVertices rightPermutation rightMarks)
    (finiteTagImageTag leftTag) (finiteTagImageTag rightTag) leftWeight rightWeight
    (fun leftInventory rightInventory => equivariantInventoryMarkedReachedCoefficient vertices permutation marked support inventory
      leftInventory.val rightInventory.val)
    (fun leftInventory => EquivariantMarkedReachableInventoryNumber pools poolPermutation leftVertices leftPermutation leftMarks leftInventory.val)
    (fun rightInventory => EquivariantFixedMarkedSinkInventoryNumber rightVertices rightPermutation rightMarks rightInventory.val)
    (fun leftInventory =>
      (integer_mask_sum_decision_independent leftParts.elements
        (fun partition => finiteTagImageTag leftTag partition = leftInventory)
        (fun partition => Classical.propDecidable _)
        (fun partition => Subtype.instDecidableEq (finiteTagImageTag leftTag partition) leftInventory)
        leftWeight).trans
          (equivariant_marked_reachable_inventory_tag_fiber pools poolPermutation leftVertices leftPermutation leftMarks leftInventory))
    (fun rightInventory =>
      (integer_mask_sum_decision_independent rightParts.elements
        (fun partition => finiteTagImageTag rightTag partition = rightInventory)
        (fun partition => Classical.propDecidable _)
        (fun partition => Subtype.instDecidableEq (finiteTagImageTag rightTag partition) rightInventory)
        rightWeight).trans
          (equivariant_marked_sink_inventory_tag_fiber rightVertices rightPermutation rightMarks rightInventory))
  exact terms.trans grouped

theorem equivariant_marked_proper_inventory_convolution (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (inventory : Nat → Nat) :
    EquivariantMarkedProperInventoryNumber pools poolPermutation vertices permutation marked inventory =
      ((invariantPredicateListing vertices permutation).elements.map (fun support =>
        equivariantMarkedReachedInventoryConvolution pools poolPermutation vertices permutation marked support inventory)).sum :=
  (equivariant_marked_proper_inventory_reduced_support_sum pools poolPermutation vertices permutation marked inventory).trans
    (congrArg List.sum (List.map_congr_left (fun support _ =>
      equivariant_marked_reached_partition_inventory_convolution pools poolPermutation vertices permutation marked support inventory)))

/-- The literal signed marked A table equals the marked D/feed envelope
minus its finite marked A/D proper-support convolution. The kernel counts
only unmarked unreached tails; both smaller tables retain their orbit signs. -/
theorem equivariant_marked_reachable_inventory_convolution (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (inventory : Nat → Nat) :
    EquivariantMarkedReachableInventoryNumber pools poolPermutation vertices permutation marked inventory =
      EquivariantFixedMarkedSinkInventoryNumber vertices permutation marked inventory *
        (2 ^ OrbitInventoryEdgeKernel pools.elements.length vertices.elements.length
          (PermutationOrbitInventory pools poolPermutation) inventory : Nat) -
      ((invariantPredicateListing vertices permutation).elements.map (fun support =>
        equivariantMarkedReachedInventoryConvolution pools poolPermutation vertices permutation marked support inventory)).sum := by
  rw [equivariant_marked_reachable_inventory_subtraction, equivariant_marked_proper_inventory_convolution]

end ReducibleFlow.Formal

