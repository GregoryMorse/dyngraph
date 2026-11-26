module
public import EquivariantRestrictedMarkedCrossCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

noncomputable def equivariantReducedMarkedSupportWeight (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (inventory : Nat → Nat)
    (data : EquivariantFixedMarkedSplitSupport permutation marked) : Int :=
  if data.fst = allInvariantPredicate permutation then 0 else
    if addOrbitInventories (PartitionBlockOrbitInventory (subtypeListing vertices data.fst.val) data.snd.fst.val)
        (PartitionBlockOrbitInventory (subtypeListing vertices (fun vertex => ¬ data.fst.val vertex)) data.snd.snd.val) = inventory then
      (equivariantSaturatedSinkPartitionSign (subtypeListing vertices data.fst.val) data.snd.fst *
        ((EquivariantPartitionRegionNumber (subtypeListing vertices data.fst.val) data.snd.fst.val *
          finiteCardinality ⟨equivariantSaturatedReachableMarkedPoolGraphListing pools poolPermutation
            (subtypeListing vertices data.fst.val) data.snd.fst⟩ : Nat) : Int)) *
      (equivariantSaturatedSinkPartitionSign (subtypeListing vertices (fun vertex => ¬ data.fst.val vertex)) data.snd.snd *
        ((EquivariantPartitionRegionNumber (subtypeListing vertices (fun vertex => ¬ data.fst.val vertex)) data.snd.snd.val *
          finiteCardinality ⟨equivariantSaturatedSinkHeaderGraphListing
            (subtypeListing vertices (fun vertex => ¬ data.fst.val vertex)) data.snd.snd⟩ : Nat) : Int)) *
      (EquivariantPartitionMarkedReachedCrossNumber vertices permutation marked data.fst data.snd.fst.val : Int)
    else 0

theorem marked_support_product_rearrangement (s t a b c d e : Int) :
    (s * t) * (a * b) * (c * d * e) = (s * (a * c)) * (t * (b * d)) * e := by
  simp only [Int.mul_comm, Int.mul_left_comm]

set_option maxHeartbeats 800000 in
theorem equivariant_reduced_marked_support_weight_exact (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (inventory : Nat → Nat)
    (data : EquivariantFixedMarkedSplitSupport permutation marked) :
    equivariantSplitMarkedSupportReachedWeight pools poolPermutation vertices permutation marked inventory data =
      equivariantReducedMarkedSupportWeight pools poolPermutation vertices permutation marked inventory data := by
  let joined := joinEquivariantMarkedSinkPartitions permutation marked data.fst data.snd.fst data.snd.snd
  let saturated := joined_equivariant_partition_saturated permutation data.fst data.snd.fst.val data.snd.snd.val
  change equivariantMarkedSupportReachedWeight pools poolPermutation vertices permutation marked inventory
    ⟨joined, equivariantPartitionBlockSelection joined.val data.fst saturated⟩ = _
  have left : restrictEquivariantMarkedSinkPartition joined data.fst = data.snd.fst :=
    Subtype.ext (restrict_join_equivariant_partition_left permutation data.fst data.snd.fst.val data.snd.snd.val)
  have right : restrictEquivariantMarkedSinkPartition joined (complementInvariantPredicate permutation data.fst) = data.snd.snd :=
    Subtype.ext (restrict_join_equivariant_partition_right permutation data.fst data.snd.fst.val data.snd.snd.val)
  have rawLeft := restrict_join_equivariant_partition_left permutation data.fst data.snd.fst.val data.snd.snd.val
  change equivariantPartitionRestriction joined.val data.fst = data.snd.fst.val at rawLeft
  have factor := equivariant_partition_selected_marked_reachable_factor pools poolPermutation vertices joined data.fst saturated
  rw [left, right, rawLeft] at factor
  have sign := equivariant_joined_marked_sink_partition_sign vertices permutation marked data.fst data.snd.fst data.snd.snd
  have joinedInventory := joined_partition_block_inventory_function vertices permutation data.fst data.snd.fst.val data.snd.snd.val
  have joinedRegions := joined_equivariant_partition_region_number vertices permutation data.fst data.snd.fst.val data.snd.snd.val
  change PartitionBlockOrbitInventory vertices joined.val = _ at joinedInventory
  change EquivariantPartitionRegionNumber vertices joined.val = _ at joinedRegions
  have allIff := equivariant_partition_block_selection_all_iff joined.val data.fst saturated
  unfold equivariantMarkedSupportReachedWeight equivariantReducedMarkedSupportWeight
  rw [joinedInventory, joinedRegions, factor, sign]
  by_cases full : data.fst = allInvariantPredicate permutation
  · have blockFull := allIff.mpr full
    simp only [if_pos full, if_pos blockFull]
    by_cases same : addOrbitInventories (PartitionBlockOrbitInventory (subtypeListing vertices data.fst.val) data.snd.fst.val)
        (PartitionBlockOrbitInventory (subtypeListing vertices (fun vertex => ¬ data.fst.val vertex)) data.snd.snd.val) = inventory <;>
      simp only [same, if_true, if_false]
  · have blockProper : equivariantPartitionBlockSelection joined.val data.fst saturated ≠
        allInvariantPredicate (equivariantPartitionBlockPermutation joined.val) := fun equality => full (allIff.mp equality)
    simp only [if_neg full, if_neg blockProper]
    by_cases same : addOrbitInventories (PartitionBlockOrbitInventory (subtypeListing vertices data.fst.val) data.snd.fst.val)
        (PartitionBlockOrbitInventory (subtypeListing vertices (fun vertex => ¬ data.fst.val vertex)) data.snd.snd.val) = inventory
    · simp only [if_pos same, Int.natCast_mul]
      exact marked_support_product_rearrangement _ _ _ _ _ _ _
    · simp only [if_neg same]

/-- Both smaller marked cores are literal configuration counts, with
their orbit signs and the independently counted allowed cross-edge kernel. -/
theorem equivariant_marked_proper_inventory_reduced_support_sum (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (inventory : Nat → Nat) :
    EquivariantMarkedProperInventoryNumber pools poolPermutation vertices permutation marked inventory =
      ((invariantPredicateListing vertices permutation).elements.map (fun support =>
        ((equivariantSplitMarkedSinkPartitionListing vertices permutation marked support).elements.map (fun parts =>
          equivariantReducedMarkedSupportWeight pools poolPermutation vertices permutation marked inventory ⟨support, parts⟩)).sum)).sum := by
  refine (equivariant_marked_proper_inventory_support_sum pools poolPermutation vertices permutation marked inventory).trans
    (congrArg List.sum (List.map_congr_left ?_))
  intro support _
  exact congrArg List.sum (List.map_congr_left (fun parts _ =>
    equivariant_reduced_marked_support_weight_exact pools poolPermutation vertices permutation marked inventory ⟨support, parts⟩))

theorem equivariant_marked_reachable_inventory_reduced_support_recurrence (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (inventory : Nat → Nat) :
    EquivariantMarkedReachableInventoryNumber pools poolPermutation vertices permutation marked inventory =
      EquivariantFixedMarkedSinkInventoryNumber vertices permutation marked inventory *
        (2 ^ OrbitInventoryEdgeKernel pools.elements.length vertices.elements.length
          (PermutationOrbitInventory pools poolPermutation) inventory : Nat) -
      ((invariantPredicateListing vertices permutation).elements.map (fun support =>
        ((equivariantSplitMarkedSinkPartitionListing vertices permutation marked support).elements.map (fun parts =>
          equivariantReducedMarkedSupportWeight pools poolPermutation vertices permutation marked inventory ⟨support, parts⟩)).sum)).sum := by
  rw [equivariant_marked_reachable_inventory_subtraction, equivariant_marked_proper_inventory_reduced_support_sum]

end ReducibleFlow.Formal

