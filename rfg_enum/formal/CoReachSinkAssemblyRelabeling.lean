module
public import CoReachSinkPartitionReindexing

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v p
variable {V : Type u} {W : Type v} {P : Type p}

theorem partition_co_reach_sink_count_relabel {h : V} {j : W} (pools : FiniteListing P)
    (source : FiniteListing V) (target : FiniteListing W) (iso : LabelIso V W)
    (roots : iso.forward h = j) (partition : PointedPartition V h) :
    finiteCardinality ⟨partitionCoReachSinkAssemblyListing pools source partition⟩ =
      finiteCardinality ⟨partitionCoReachSinkAssemblyListing pools target (transportPointedPartition iso roots partition)⟩ := by
  rw [partition_co_reach_sink_assembly_count pools source partition,
    partition_co_reach_sink_assembly_count pools target (transportPointedPartition iso roots partition),
    block_weight_relabel StrongRootNumber source target iso roots partition]
  apply congrArg (fun count => blockWeight StrongRootNumber target (transportPointedPartition iso roots partition) * count)
  exact co_reach_sink_pool_header_graph_count_relabel pools
    (subtypeListing source (fun v => v ≠ h)) (subtypeListing target (fun v => v ≠ j))
    (partitionRootListing source partition) (partitionRootListing target (transportPointedPartition iso roots partition))
    (partitionNonrootLabels iso roots) (partitionRootLabels iso roots partition) _ _
    (partition_header_owner_relabel iso roots partition)

theorem region_co_reach_sink_partition_sum (pools : FiniteListing P)
    (vertices : FiniteListing V) (h : V) (k : Nat) :
    finiteCardinality ⟨regionCoReachSinkAssemblyListing pools vertices h k⟩ =
      ((pointedPartitionListing vertices h).elements.map (fun partition =>
        if partitionBlockCount vertices partition = k then
          finiteCardinality ⟨partitionCoReachSinkAssemblyListing pools vertices partition⟩ else 0)).sum := by
  classical
  have counted := cardinality_sigma (selectedPartitionListing vertices h k)
    (fun partition => ⟨partitionCoReachSinkAssemblyListing pools vertices partition.val⟩)
    ⟨regionCoReachSinkAssemblyListing pools vertices h k⟩
  exact counted.trans (weighted_subtype_sum (pointedPartitionListing vertices h)
    (fun partition => partitionBlockCount vertices partition = k)
    (fun partition => finiteCardinality ⟨partitionCoReachSinkAssemblyListing pools vertices partition⟩))

theorem region_co_reach_sink_count_relabel {h : V} {j : W} (pools : FiniteListing P)
    (source : FiniteListing V) (target : FiniteListing W) (iso : LabelIso V W)
    (roots : iso.forward h = j) (k : Nat) :
    finiteCardinality ⟨regionCoReachSinkAssemblyListing pools source h k⟩ =
      finiteCardinality ⟨regionCoReachSinkAssemblyListing pools target j k⟩ := by
  classical
  rw [region_co_reach_sink_partition_sum pools source h k, region_co_reach_sink_partition_sum pools target j k]
  apply weighted_sum_relabel (pointedPartitionListing source h) (pointedPartitionListing target j)
    (pointedPartitionLabels iso roots)
  intro partition
  rw [partition_block_count_relabel source target iso roots partition,
    partition_co_reach_sink_count_relabel pools source target iso roots partition]
  rfl

theorem region_co_reach_sink_count_by_size (a : Nat) (vertices : FiniteListing V) (h : V) (k : Nat) :
    finiteCardinality ⟨regionCoReachSinkAssemblyListing (finListing a) vertices h k⟩ =
      RegionCoReachSinkAssemblyNumber a (vertices.elements.length - 1) k := by
  have positive := finite_listing_positive vertices h
  let target := finListing (vertices.elements.length - 1 + 1)
  have same : vertices.elements.length = target.elements.length := by rw [fin_listing_length]; omega
  exact region_co_reach_sink_count_relabel (finListing a) vertices target
    (equalSizeRootedLabelIso vertices target same h ⟨0, Nat.zero_lt_succ _⟩)
    (equal_size_rooted_labels vertices target same) k

end ReducibleFlow.Formal

