module
public import SplitPointedPartitionFibers
public import RegionBlockCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem split_joined_left_fiber_size {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside)
    (root : PartitionRoot data.fst) :
    (partitionFiberListing vertices (joinSplitPointedPartition data) (splitJoinedLeftRoot data root)).elements.length =
      (partitionFiberListing (optionListing (splitSelectedListing vertices selected)) data.fst root).elements.length :=
  bijection_listing_length _ _ (splitJoinedLeftFiberLabels data root).forward
    (splitJoinedLeftFiberLabels data root).backward (splitJoinedLeftFiberLabels data root).left_inverse
    (splitJoinedLeftFiberLabels data root).right_inverse

theorem split_joined_right_fiber_size {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside)
    (root : PartitionRoot data.snd) :
    (partitionFiberListing vertices (joinSplitPointedPartition data) (splitJoinedRightRoot data root)).elements.length =
      (partitionFiberListing (splitComplementListing vertices selected) data.snd root).elements.length :=
  bijection_listing_length _ _ (splitJoinedRightFiberLabels data root).forward
    (splitJoinedRightFiberLabels data root).backward (splitJoinedRightFiberLabels data root).left_inverse
    (splitJoinedRightFiberLabels data root).right_inverse

theorem split_joined_block_weight (rootedCount : Nat → Nat) {h : V} {selected : V → Prop}
    {outside : ¬ selected h} (vertices : FiniteListing V)
    (data : SplitPointedPartitionData V h selected outside) :
    blockWeight rootedCount vertices (joinSplitPointedPartition data) =
      blockWeight rootedCount (optionListing (splitSelectedListing vertices selected)) data.fst *
        blockWeight rootedCount (splitComplementListing vertices selected) data.snd := by
  let leftVertices := optionListing (splitSelectedListing vertices selected)
  let rightVertices := splitComplementListing vertices selected
  let left := partitionRootListing leftVertices data.fst
  let right := partitionRootListing rightVertices data.snd
  let weight : Sum (PartitionRoot data.fst) (PartitionRoot data.snd) → Nat := fun root => match root with
    | .inl root => rootedCount (partitionFiberListing leftVertices data.fst root).elements.length
    | .inr root => rootedCount (partitionFiberListing rightVertices data.snd root).elements.length
  have products := weighted_product_relabel (sumListing left right)
    (partitionRootListing vertices (joinSplitPointedPartition data)) (splitJoinedRootLabels data) weight
    (fun root => rootedCount (partitionFiberListing vertices (joinSplitPointedPartition data) root).elements.length)
    (by
      intro root
      cases root with
      | inl root => exact congrArg rootedCount (split_joined_left_fiber_size vertices data root).symm
      | inr root => exact congrArg rootedCount (split_joined_right_fiber_size vertices data root).symm)
  change _ = blockWeight rootedCount vertices (joinSplitPointedPartition data) at products
  rw [← products]
  simp only [sumListing, List.map_append, List.map_map, List.prod_append]
  rfl

theorem split_joined_region_count {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside) :
    finiteCardinality ⟨partitionRegionListing vertices (joinSplitPointedPartition data)⟩ =
      finiteCardinality ⟨partitionRegionListing (optionListing (splitSelectedListing vertices selected)) data.fst⟩ *
        finiteCardinality ⟨partitionRegionListing (splitComplementListing vertices selected) data.snd⟩ := by
  rw [partition_region_count, partition_region_count, partition_region_count]
  exact split_joined_block_weight StrongRootNumber vertices data

end ReducibleFlow.Formal

