module
public import MarkedSinkExactReachability
public import MarkedSinkRegionAssemblies
public import PooledRegionAssemblies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

abbrev PartitionMarkedSinkPoolAssembly (P : Type p) {h : V} (partition : PointedPartition V h)
    (marked : PartitionRoot partition → Prop) :=
  PartitionRegions partition × MarkedSinkPoolHeaderGraph P (regionAssemblyHeaderOwner partition) marked

abbrev PartitionReachableMarkedSinkPoolAssembly (P : Type p) {h : V} (partition : PointedPartition V h)
    (marked : PartitionRoot partition → Prop) :=
  PartitionRegions partition × ReachableMarkedSinkPoolHeaderGraph P (regionAssemblyHeaderOwner partition) marked

abbrev PartitionExactMarkedSinkPoolAssembly (P : Type p) {h : V} (partition : PointedPartition V h)
    (marked required : PartitionRoot partition → Prop) :=
  PartitionRegions partition × ExactMarkedSinkPoolHeaderGraph P (regionAssemblyHeaderOwner partition) marked required

noncomputable def partitionMarkedSinkPoolAssemblyListing {h : V} (pools : FiniteListing P)
    (vertices : FiniteListing V) (partition : PointedPartition V h) (marked : PartitionRoot partition → Prop) :
    FiniteListing (PartitionMarkedSinkPoolAssembly P partition marked) :=
  productListing (partitionRegionListing vertices partition)
    (markedSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) marked)

noncomputable def partitionReachableMarkedSinkPoolAssemblyListing {h : V} (pools : FiniteListing P)
    (vertices : FiniteListing V) (partition : PointedPartition V h) (marked : PartitionRoot partition → Prop) :
    FiniteListing (PartitionReachableMarkedSinkPoolAssembly P partition marked) :=
  productListing (partitionRegionListing vertices partition)
    (reachableMarkedSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) marked)

noncomputable def partitionExactMarkedSinkPoolAssemblyListing {h : V} (pools : FiniteListing P)
    (vertices : FiniteListing V) (partition : PointedPartition V h) (marked required : PartitionRoot partition → Prop) :
    FiniteListing (PartitionExactMarkedSinkPoolAssembly P partition marked required) :=
  productListing (partitionRegionListing vertices partition)
    (exactMarkedSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) marked required)

theorem partition_marked_sink_pool_assembly_count {h : V} (pools : FiniteListing P) (vertices : FiniteListing V)
    (partition : PointedPartition V h) (marked : PartitionRoot partition → Prop) :
    finiteCardinality ⟨partitionMarkedSinkPoolAssemblyListing pools vertices partition marked⟩ =
      finiteCardinality ⟨partitionMarkedSinkAssemblyListing vertices partition marked⟩ *
        2 ^ (pools.elements.length * partitionBlockCount vertices partition) := by
  rw [cardinality_product ⟨partitionRegionListing vertices partition⟩
    ⟨markedSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) marked⟩,
    marked_sink_pool_header_graph_count pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) marked,
    partition_region_count vertices partition, partition_marked_sink_assembly_count vertices partition marked]
  exact (Nat.mul_assoc _ _ _).symm

theorem partition_reachable_marked_sink_pool_assembly_count {h : V} (pools : FiniteListing P) (vertices : FiniteListing V)
    (partition : PointedPartition V h) (marked : PartitionRoot partition → Prop) :
    finiteCardinality ⟨partitionReachableMarkedSinkPoolAssemblyListing pools vertices partition marked⟩ =
      blockWeight StrongRootNumber vertices partition *
        finiteCardinality ⟨reachableMarkedSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
          (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) marked⟩ := by
  rw [cardinality_product ⟨partitionRegionListing vertices partition⟩
    ⟨reachableMarkedSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) marked⟩,
    partition_region_count vertices partition]

theorem partition_exact_marked_sink_pool_assembly_count {h : V} (pools : FiniteListing P) (vertices : FiniteListing V)
    (partition : PointedPartition V h) (marked required : PartitionRoot partition → Prop) :
    finiteCardinality ⟨partitionExactMarkedSinkPoolAssemblyListing pools vertices partition marked required⟩ =
      blockWeight StrongRootNumber vertices partition *
        finiteCardinality ⟨exactMarkedSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
          (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) marked required⟩ := by
  rw [cardinality_product ⟨partitionRegionListing vertices partition⟩
    ⟨exactMarkedSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) marked required⟩,
    partition_region_count vertices partition]

theorem partition_marked_sink_pool_exact_reached_sum {h : V} (pools : FiniteListing P) (vertices : FiniteListing V)
    (partition : PointedPartition V h) (marked : PartitionRoot partition → Prop) :
    finiteCardinality ⟨partitionMarkedSinkPoolAssemblyListing pools vertices partition marked⟩ =
      ((predicateListing (partitionRootListing vertices partition).elements (partitionRootListing vertices partition).complete).elements.map
        (fun required => finiteCardinality ⟨partitionExactMarkedSinkPoolAssemblyListing pools vertices partition marked required⟩)).sum := by
  have reached := marked_sink_pool_exact_reached_sum pools (subtypeListing vertices (fun v => v ≠ h))
    (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) marked
  have counted := cardinality_product ⟨partitionRegionListing vertices partition⟩
    ⟨markedSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) marked⟩
    ⟨partitionMarkedSinkPoolAssemblyListing pools vertices partition marked⟩
  refine counted.trans ?_
  rw [reached, ← sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro required _
  exact (cardinality_product ⟨partitionRegionListing vertices partition⟩
    ⟨exactMarkedSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) marked required⟩
    ⟨partitionExactMarkedSinkPoolAssemblyListing pools vertices partition marked required⟩).symm

end ReducibleFlow.Formal

