module
public import ColoredPartitionRelabeling
public import FixedMarkedSinkPoolCounting
public import MarkedSinkPoolRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w p
variable {V : Type u} {W : Type w} {P : Type p}

theorem partition_reachable_marked_sink_pool_count_relabel {h : V} {j : W} (pools : FiniteListing P)
    (source : FiniteListing V) (target : FiniteListing W) (iso : LabelIso V W)
    (roots : iso.forward h = j) (first : V → Prop) (second : W → Prop)
    (colors : ∀ v, second (iso.forward v) ↔ first v) (partition : PointedPartition V h) :
    finiteCardinality ⟨partitionReachableMarkedSinkPoolAssemblyListing pools source partition (fun root => first root.val)⟩ =
      finiteCardinality ⟨partitionReachableMarkedSinkPoolAssemblyListing pools target
        (transportPointedPartition iso roots partition) (fun root => second root.val)⟩ := by
  rw [partition_reachable_marked_sink_pool_assembly_count pools source partition (fun root => first root.val),
    partition_reachable_marked_sink_pool_assembly_count pools target
      (transportPointedPartition iso roots partition) (fun root => second root.val),
    block_weight_relabel StrongRootNumber source target iso roots partition]
  apply congrArg (fun count => blockWeight StrongRootNumber target (transportPointedPartition iso roots partition) * count)
  exact reachable_marked_sink_pool_graph_count_relabel pools
    (subtypeListing source (fun v => v ≠ h)) (subtypeListing target (fun v => v ≠ j))
    (partitionRootListing source partition) (partitionRootListing target (transportPointedPartition iso roots partition))
    (partitionNonrootLabels iso roots) (partitionRootLabels iso roots partition) _ _
    (partition_header_owner_relabel iso roots partition) (fun root => first root.val) (fun root => second root.val)
    (fun root => colors root.val)

theorem fixed_reachable_marked_sink_pool_count_relabel {h : V} {j : W} (pools : FiniteListing P)
    (source : FiniteListing V) (target : FiniteListing W) (iso : LabelIso V W)
    (roots : iso.forward h = j) (first : V → Prop) (second : W → Prop)
    (colors : ∀ v, second (iso.forward v) ↔ first v) (k : Nat) :
    fixedReachableMarkedSinkPoolAssemblyCount pools source h first k =
      fixedReachableMarkedSinkPoolAssemblyCount pools target j second k := by
  classical
  rw [fixed_reachable_marked_sink_pool_partition_sum, fixed_reachable_marked_sink_pool_partition_sum]
  apply weighted_sum_relabel_integer (saturatedPointedPartitionListing source h first)
    (saturatedPointedPartitionListing target j second) (coloredPartitionLabels iso roots first second colors)
  intro partition
  unfold fixedReachableMarkedSinkPoolPartitionWeight
  change (if partitionBlockCount source partition.val = k then _ else 0) =
    (if partitionBlockCount target (transportPointedPartition iso roots partition.val) = k then _ else 0)
  rw [partition_block_count_relabel source target iso roots partition.val,
    marked_partition_sign_relabel source target iso roots first second colors partition.val,
    partition_reachable_marked_sink_pool_count_relabel pools source target iso roots first second colors partition.val]
  rfl

end ReducibleFlow.Formal

