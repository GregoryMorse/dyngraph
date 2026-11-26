module
public import RegionCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def flatToStrongRootedGraph {h : V} (graph : ValidFlatGraph V h) : StrongRootedGraph V h :=
  ⟨graph.val, graph.property.1, graph.property.2.2.1, graph.property.2.2.2 h⟩

/-- Actual independent pointed region structures on all blocks of a
canonical pointed partition. No cross edges or flatness conditions are
imposed on the region structures. -/
def PartitionRegions {h : V} (partition : PointedPartition V h) :=
  ∀ c : PartitionRoot partition, StrongRootedGraph (PartitionFiber partition c) (partitionFiberRoot partition c)

noncomputable def partitionRegionListing {h : V} (listing : FiniteListing V)
    (partition : PointedPartition V h) : FiniteListing (PartitionRegions partition) :=
  piListing (partitionRootListing listing partition)
    (fun c => strongRootedGraphListing (partitionFiberListing listing partition c) (partitionFiberRoot partition c))
    (fun c => flatToStrongRootedGraph
      (starFlatGraph (partitionFiberListing listing partition c) (partitionFiberRoot partition c)))

def RegionBlockLayer (listing : FiniteListing V) (h : V) (k : Nat) :=
  Sigma (fun partition : {partition : PointedPartition V h // partitionBlockCount listing partition = k} =>
    PartitionRegions partition.val)

noncomputable def regionBlockLayerListing (listing : FiniteListing V) (h : V) (k : Nat) :
    FiniteListing (RegionBlockLayer listing h k) :=
  sigmaListing (selectedPartitionListing listing h k) (fun partition => partitionRegionListing listing partition.val)

theorem partition_region_count {h : V} (listing : FiniteListing V) (partition : PointedPartition V h) :
    finiteCardinality ⟨partitionRegionListing listing partition⟩ = blockWeight StrongRootNumber listing partition := by
  have independent := cardinality_pi (partitionRootListing listing partition)
    (fun c => ⟨strongRootedGraphListing (partitionFiberListing listing partition c) (partitionFiberRoot partition c)⟩)
    (fun c => flatToStrongRootedGraph
      (starFlatGraph (partitionFiberListing listing partition c) (partitionFiberRoot partition c)))
    ⟨partitionRegionListing listing partition⟩
  exact independent.trans (congrArg List.prod (List.map_congr_left
    (fun c _ => strong_rooted_graph_count_by_size (partitionFiberListing listing partition c) (partitionFiberRoot partition c))))

/-- The weighted table counts actual region-decorated partitions. -/
theorem region_block_layer_count (listing : FiniteListing V) (h : V) (k : Nat) :
    finiteCardinality ⟨regionBlockLayerListing listing h k⟩ = blockWeightNumber StrongRootNumber listing h k := by
  classical
  have independent := cardinality_sigma (selectedPartitionListing listing h k)
    (fun partition => ⟨partitionRegionListing listing partition.val⟩) ⟨regionBlockLayerListing listing h k⟩
  have weights : ((selectedPartitionListing listing h k).elements.map
      (fun partition => finiteCardinality ⟨partitionRegionListing listing partition.val⟩)).sum =
      ((selectedPartitionListing listing h k).elements.map
      (fun partition => blockWeight StrongRootNumber listing partition.val)).sum :=
    congrArg List.sum (List.map_congr_left (fun partition _ => partition_region_count listing partition.val))
  exact independent.trans (weights.trans (weighted_subtype_sum (pointedPartitionListing listing h)
    (fun partition => partitionBlockCount listing partition = k) (blockWeight StrongRootNumber listing)))

/-- B(n,k) counts pointed regions on the n non-root labels of Fin(n+1).
The external label 0 is a bookkeeping marker, not a graph vertex of any
block or a counted choice. -/
noncomputable def RegionBlockNumber (n k : Nat) : Nat :=
  finiteCardinality ⟨regionBlockLayerListing (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ k⟩

theorem region_block_ground_size (n : Nat) :
    (allowedLoopListing (finListing (n + 1)) (fun v => v = ⟨0, Nat.zero_lt_succ n⟩)).elements.length = n := by
  rw [allowed_one_length, fin_listing_length]
  omega

theorem region_block_number_weighted (n k : Nat) :
    RegionBlockNumber n k = WeightedBlockNumber StrongRootNumber n k :=
  region_block_layer_count (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ k

theorem region_block_layer_count_by_size (listing : FiniteListing V) (h : V) (k : Nat) :
    finiteCardinality ⟨regionBlockLayerListing listing h k⟩ = RegionBlockNumber (listing.elements.length - 1) k := by
  rw [region_block_layer_count, block_weight_number_by_size, region_block_number_weighted]

theorem region_block_number_empty : RegionBlockNumber 0 0 = 1 := by
  rw [region_block_number_weighted, weighted_block_number_empty]

theorem region_block_number_empty_positive (k : Nat) : RegionBlockNumber 0 (k + 1) = 0 := by
  rw [region_block_number_weighted, weighted_block_number_empty_positive]

theorem region_block_number_nonempty_zero (n : Nat) : RegionBlockNumber (n + 1) 0 = 0 := by
  rw [region_block_number_weighted, weighted_block_number_nonempty_zero]

theorem region_block_number_above_size (n k : Nat) (above : n < k) : RegionBlockNumber n k = 0 := by
  rw [region_block_number_weighted, weighted_block_number_above_size StrongRootNumber n k above]

/-- The full manuscript block-layer recurrence, with m=i+1, v=n+1,
block count k+1 and c(m)=m*W(m), on the actual region family. -/
theorem region_block_number_recurrence (n k : Nat) (bounded : k ≤ n) : RegionBlockNumber (n + 1) (k + 1) =
    ((finListing (n - k + 1)).elements.map (fun i =>
      Binomial n i.val * (i.val + 1) * StrongRootNumber (i.val + 1) * RegionBlockNumber (n - i.val) k)).sum := by
  rw [region_block_number_weighted, weighted_block_number_recurrence_truncated StrongRootNumber n k bounded]
  exact congrArg List.sum (List.map_congr_left (fun i _ =>
    congrArg (fun count => Binomial n i.val * (i.val + 1) * StrongRootNumber (i.val + 1) * count)
      (region_block_number_weighted (n - i.val) k).symm))

theorem block_table_agrees_regions (n k : Nat) :
    BlockTable (fun m => m * StrongRootNumber m) n k = RegionBlockNumber n k :=
  (block_table_agrees_weighted_partitions StrongRootNumber n k).trans (region_block_number_weighted n k).symm

end ReducibleFlow.Formal

