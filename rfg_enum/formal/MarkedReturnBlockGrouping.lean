module
public import MarkedReturnPartitionWeights
public import MarkedSinkFeederRelabeling
public import WeightedPiTagGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

theorem reachable_marked_sink_partition_total (pools : FiniteListing P) (vertices : FiniteListing V)
    (h : V) (marked : V → Prop) :
    ((saturatedPointedPartitionListing vertices h marked).elements.map (fun partition =>
      markedPartitionSign vertices partition.val marked *
        (finiteCardinality ⟨partitionReachableMarkedSinkPoolAssemblyListing pools vertices partition.val
          (fun c => marked c.val)⟩ : Int))).sum =
      IntPrefixSum vertices.elements.length (fun k => fixedReachableMarkedSinkPoolAssemblyCount pools vertices h marked k) := by
  letI : DecidableEq (Fin vertices.elements.length) := Classical.typeDecidableEq _
  let partitions := saturatedPointedPartitionListing vertices h marked
  let weight : SaturatedPointedPartition V h marked → Int := fun partition =>
    markedPartitionSign vertices partition.val marked *
      (finiteCardinality ⟨partitionReachableMarkedSinkPoolAssemblyListing pools vertices partition.val
        (fun c => marked c.val)⟩ : Int)
  let tag : SaturatedPointedPartition V h marked → Fin vertices.elements.length := fun partition =>
    ⟨partitionBlockCount vertices partition.val, by
      have bound := pointed_partition_block_bound vertices h partition.val
      have positive := finite_listing_positive vertices h
      omega⟩
  have grouped := weighted_tag_grouping_integer partitions.elements (finListing vertices.elements.length) tag weight (fun _ => 1)
  simp only [Int.mul_one] at grouped
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  have masks : (fun partition : SaturatedPointedPartition V h marked =>
      if tag partition = k then weight partition else 0) =
      fixedReachableMarkedSinkPoolPartitionWeight pools vertices marked k.val := by
    funext partition
    unfold fixedReachableMarkedSinkPoolPartitionWeight
    have equivalent : tag partition = k ↔ partitionBlockCount vertices partition.val = k.val :=
      ⟨fun same => congrArg Fin.val same, fun same => Fin.ext same⟩
    by_cases same : tag partition = k
    · rw [if_pos same, if_pos (equivalent.mp same)]
    · rw [if_neg same, if_neg (fun equal => same (equivalent.mpr equal))]
  have changed := congrArg (fun f => (partitions.elements.map f).sum) masks
  exact changed.trans (fixed_reachable_marked_sink_pool_partition_sum pools vertices h marked k.val).symm

theorem root_region_marked_vertex_return_sum (vertices : FiniteListing V) (h : V)
    (nontrivial : ∃ v, v ≠ h) :
    (StrongRootNumber vertices.elements.length : Int) =
      ((subtypeListing (predicateListing vertices.elements vertices.complete) (fun marked => ¬ marked h)).elements.map
        (fun marked => IntPrefixSum vertices.elements.length
          (fun k => fixedReachableMarkedSinkPoolAssemblyCount unitListing vertices h marked.val k) *
            (2 ^ (vertices.elements.length - 1 - selectionSize vertices.elements marked.val) : Nat))).sum := by
  rw [root_region_saturated_return_sum vertices h nontrivial]
  have rows := weighted_sigma_sum_integer
    (subtypeListing (predicateListing vertices.elements vertices.complete) (fun marked => ¬ marked h))
    (fun marked => saturatedPointedPartitionListing vertices h marked.val) (saturatedReturnWeight vertices)
  refine rows.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro marked _
  change ((saturatedPointedPartitionListing vertices h marked.val).elements.map (fun partition =>
    (markedPartitionSign vertices partition.val marked.val *
      (finiteCardinality ⟨partitionReachableMarkedSinkPoolAssemblyListing unitListing vertices partition.val
        (fun c => marked.val c.val)⟩ : Int)) *
      (2 ^ (vertices.elements.length - 1 - selectionSize vertices.elements marked.val) : Nat))).sum = _
  rw [sum_map_mul_right_integer, reachable_marked_sink_partition_total unitListing vertices h marked.val]

theorem root_region_marked_color_return_sum (vertices : FiniteListing V) (h : V)
    (nontrivial : ∃ v, v ≠ h) :
    (StrongRootNumber vertices.elements.length : Int) =
      ((subtypeListing (predicateListing vertices.elements vertices.complete) (fun marked => ¬ marked h)).elements.map
        (fun marked => IntPrefixSum vertices.elements.length (fun k =>
          MarkedReachableAssemblyNumber 1 ((splitComplementListing vertices marked.val).elements.length - 1)
            (splitSelectedListing vertices marked.val).elements.length k) *
              (2 ^ (vertices.elements.length - 1 - selectionSize vertices.elements marked.val) : Nat))).sum := by
  rw [root_region_marked_vertex_return_sum vertices h nontrivial]
  apply congrArg List.sum
  apply List.map_congr_left
  intro marked _
  apply congrArg (fun count : Int => count *
    (2 ^ (vertices.elements.length - 1 - selectionSize vertices.elements marked.val) : Nat))
  apply int_prefix_sum_congr
  intro k _
  exact fixed_reachable_one_feeder_count_by_color_sizes marked.property vertices k

end ReducibleFlow.Formal

