module
public import MarkedReachableAssemblyNumbers
public import MarkedSinkAssemblyTable

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem colored_partition_weight_block_grouping (vertices : FiniteListing V) (h : V) (marked : V → Prop)
    (weight : SaturatedPointedPartition V h marked → Int) (value : Nat → Int) :
    ((saturatedPointedPartitionListing vertices h marked).elements.map (fun partition =>
      weight partition * value (partitionBlockCount vertices partition.val))).sum =
      IntPrefixSum vertices.elements.length (fun k =>
        (((saturatedPointedPartitionListing vertices h marked).elements.map (fun partition =>
          if partitionBlockCount vertices partition.val = k then weight partition else 0)).sum) * value k) := by
  let partitions := saturatedPointedPartitionListing vertices h marked
  let tag : SaturatedPointedPartition V h marked → Fin vertices.elements.length := fun partition =>
    ⟨partitionBlockCount vertices partition.val, by
      have bound := pointed_partition_block_bound vertices h partition.val
      have positive := finite_listing_positive vertices h
      omega⟩
  letI : DecidableEq (Fin vertices.elements.length) := Classical.typeDecidableEq _
  have grouped := weighted_tag_grouping_integer partitions.elements (finListing vertices.elements.length) tag weight
    (fun k => value k.val)
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  apply congrArg (fun count : Int => count * value k.val)
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  have mask : tag partition = k ↔ partitionBlockCount vertices partition.val = k.val :=
    ⟨fun same => congrArg Fin.val same, fun same => Fin.ext same⟩
  by_cases same : tag partition = k
  · rw [if_pos same, if_pos (mask.mp same)]
  · rw [if_neg same, if_neg (fun equal => same (mask.mpr equal))]

noncomputable def signedMarkedReachPartitionWeight (a : Nat) (vertices : FiniteListing V)
    {h : V} (marked : V → Prop) (partition : SaturatedPointedPartition V h marked) : Int :=
  markedPartitionSign vertices partition.val marked *
    (finiteCardinality ⟨partitionReachableMarkedSinkPoolAssemblyListing (finListing a) vertices partition.val
      (fun root => marked root.val)⟩ : Int)

noncomputable def signedMarkedSinkPartitionWeight (vertices : FiniteListing V)
    {h : V} (marked : V → Prop) (partition : SaturatedPointedPartition V h marked) : Int :=
  markedPartitionSign vertices partition.val marked *
    (finiteCardinality ⟨partitionMarkedSinkAssemblyListing vertices partition.val (fun root => marked root.val)⟩ : Int)

theorem signed_marked_reach_partition_mask_sum {h : V} {marked : V → Prop} (outside : ¬ marked h)
    (a : Nat) (vertices : FiniteListing V) (k : Nat) :
    ((saturatedPointedPartitionListing vertices h marked).elements.map (fun partition =>
      if partitionBlockCount vertices partition.val = k then signedMarkedReachPartitionWeight a vertices marked partition
      else 0)).sum =
      MarkedReachableAssemblyNumber a ((splitComplementListing vertices marked).elements.length - 1)
        (splitSelectedListing vertices marked).elements.length k :=
  (fixed_reachable_marked_sink_pool_partition_sum (finListing a) vertices h marked k).symm.trans
    (fixed_reachable_marked_sink_pool_count_by_color_sizes outside a vertices k)

theorem signed_marked_sink_partition_mask_sum {h : V} {marked : V → Prop} (outside : ¬ marked h)
    (vertices : FiniteListing V) (k : Nat) :
    ((saturatedPointedPartitionListing vertices h marked).elements.map (fun partition =>
      if partitionBlockCount vertices partition.val = k then signedMarkedSinkPartitionWeight vertices marked partition
      else 0)).sum =
      markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber
        ((splitComplementListing vertices marked).elements.length - 1)
        (splitSelectedListing vertices marked).elements.length k :=
  (fixed_marked_sink_assembly_partition_sum vertices h marked k).symm.trans
    (fixed_marked_sink_assembly_table_exact outside vertices k)

theorem signed_marked_reach_partition_block_grouping {h : V} {marked : V → Prop} (outside : ¬ marked h)
    (a : Nat) (vertices : FiniteListing V) (value : Nat → Int) :
    ((saturatedPointedPartitionListing vertices h marked).elements.map (fun partition =>
      signedMarkedReachPartitionWeight a vertices marked partition * value (partitionBlockCount vertices partition.val))).sum =
      IntPrefixSum vertices.elements.length (fun k =>
        MarkedReachableAssemblyNumber a ((splitComplementListing vertices marked).elements.length - 1)
          (splitSelectedListing vertices marked).elements.length k * value k) := by
  rw [colored_partition_weight_block_grouping]
  apply int_prefix_sum_congr
  intro k _
  rw [signed_marked_reach_partition_mask_sum outside a vertices k]

end ReducibleFlow.Formal

