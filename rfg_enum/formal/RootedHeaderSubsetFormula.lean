module
public import RootedHeaderPoolCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem rooted_header_assembly_partition_sum (vertices : FiniteListing V) (h : V) :
    (simpleLabeledCount vertices (RootedReducible h) : Int) =
      ((rootedHeaderPartitionListing vertices h).elements.map (fun partition =>
        (finiteCardinality ⟨productListing (rootedHeaderRegionListing vertices partition)
          (rootedHeaderGraphListing vertices partition)⟩ : Int))).sum := by
  rw [rooted_header_assembly_count vertices h]
  have rows := cardinality_sigma (rootedHeaderPartitionListing vertices h)
    (fun partition => ⟨productListing (rootedHeaderRegionListing vertices partition) (rootedHeaderGraphListing vertices partition)⟩)
    ⟨rootedHeaderAssemblyDataListing vertices h⟩
  exact (congrArg Int.ofNat rows).trans (sum_map_nat_cast _ _).symm

theorem rooted_header_root_block_sum (vertices : FiniteListing V) (h : V) :
    (simpleLabeledCount vertices (RootedReducible h) : Int) =
      ((unrootedAnchorBlockListing vertices h).elements.map (fun block =>
        (StrongRootNumber (subtypeListing vertices block.val).elements.length : Int) *
          ((pointedPartitionListing (optionListing (subtypeListing vertices (fun v => ¬ block.val v))) none).elements.map
            (fun partition => (finiteCardinality ⟨partitionReachablePoolAssemblyListing
              (subtypeListing vertices block.val) (optionListing (subtypeListing vertices (fun v => ¬ block.val v))) partition⟩ : Int))).sum)).sum := by
  rw [rooted_header_assembly_partition_sum vertices h, rooted_header_partition_root_split_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro block _
  have factors :
      ((pointedPartitionListing (optionListing (subtypeListing vertices (fun v => ¬ block.val v))) none).elements.map
        (fun partition => (finiteCardinality ⟨productListing
          (rootedHeaderRegionListing vertices (joinRootedHeaderPartition ⟨block, partition⟩))
          (rootedHeaderGraphListing vertices (joinRootedHeaderPartition ⟨block, partition⟩))⟩ : Int))).sum =
      ((pointedPartitionListing (optionListing (subtypeListing vertices (fun v => ¬ block.val v))) none).elements.map
        (fun partition => (StrongRootNumber (subtypeListing vertices block.val).elements.length : Int) *
          (finiteCardinality ⟨partitionReachablePoolAssemblyListing (subtypeListing vertices block.val)
            (optionListing (subtypeListing vertices (fun v => ¬ block.val v))) partition⟩ : Int))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro partition _
    rw [rooted_split_assembly_factor_count vertices ⟨block, partition⟩, Int.natCast_mul]
  exact factors.trans (sum_map_mul_left_integer _ _ _)

theorem root_block_pool_partition_sum (vertices : FiniteListing V) (h : V) (block : UnrootedAnchorBlock V h) :
    ((pointedPartitionListing (optionListing (subtypeListing vertices (fun v => ¬ block.val v))) none).elements.map
      (fun partition => (finiteCardinality ⟨partitionReachablePoolAssemblyListing
        (subtypeListing vertices block.val) (optionListing (subtypeListing vertices (fun v => ¬ block.val v))) partition⟩ : Int))).sum =
      IntPrefixSum ((subtypeListing vertices (fun v => ¬ block.val v)).elements.length + 1)
        (fun k => (RegionReachablePoolAssemblyNumber (subtypeListing vertices block.val).elements.length
          (subtypeListing vertices (fun v => ¬ block.val v)).elements.length k : Int)) := by
  let pools := subtypeListing vertices block.val
  let outside := subtypeListing vertices (fun v => ¬ block.val v)
  have reindex := congrArg List.sum (List.map_congr_left
    (l := (pointedPartitionListing (optionListing outside) none).elements)
    (fun partition _ => congrArg Int.ofNat (partition_reachable_pool_feeder_count
      pools (finListing pools.elements.length) (listingLabelIso pools) (optionListing outside) partition)))
  have grouped := reachable_partition_block_grouping pools.elements.length (optionListing outside) none (fun _ => 1)
  simp only [Int.mul_one, option_listing_size, Nat.add_sub_cancel] at grouped
  exact reindex.trans grouped

theorem rooted_header_root_subset_table_formula (vertices : FiniteListing V) (h : V) :
    (simpleLabeledCount vertices (RootedReducible h) : Int) =
      ((unrootedAnchorBlockListing vertices h).elements.map (fun block =>
        (StrongRootNumber (subtypeListing vertices block.val).elements.length : Int) *
          IntPrefixSum ((subtypeListing vertices (fun v => ¬ block.val v)).elements.length + 1)
            (fun k => (RegionReachablePoolAssemblyNumber (subtypeListing vertices block.val).elements.length
              (subtypeListing vertices (fun v => ¬ block.val v)).elements.length k : Int)))).sum := by
  rw [rooted_header_root_block_sum vertices h]
  apply congrArg List.sum
  apply List.map_congr_left
  intro block _
  rw [root_block_pool_partition_sum vertices h block]

end ReducibleFlow.Formal

