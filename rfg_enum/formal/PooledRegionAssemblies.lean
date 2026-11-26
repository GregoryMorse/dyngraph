module
public import ExactReachabilityMarks
public import RegionAcyclicAssemblyRelabeling
public import SourcePartitionReindexing

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

abbrev PartitionPoolAssembly (P : Type p) {h : V} (partition : PointedPartition V h) :=
  PartitionRegions partition × PoolHeaderGraph P (regionAssemblyHeaderOwner partition)

abbrev PartitionReachablePoolAssembly (P : Type p) {h : V} (partition : PointedPartition V h) :=
  PartitionRegions partition × ReachablePoolHeaderGraph P (regionAssemblyHeaderOwner partition)

abbrev PartitionExactPoolAssembly (P : Type p) {h : V} (partition : PointedPartition V h)
    (marked : PartitionRoot partition → Prop) :=
  PartitionRegions partition × ExactPoolHeaderGraph P (regionAssemblyHeaderOwner partition) marked

noncomputable def partitionPoolAssemblyListing {h : V} (pools : FiniteListing P)
    (vertices : FiniteListing V) (partition : PointedPartition V h) : FiniteListing (PartitionPoolAssembly P partition) :=
  productListing (partitionRegionListing vertices partition)
    (poolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition))

noncomputable def partitionReachablePoolAssemblyListing {h : V} (pools : FiniteListing P)
    (vertices : FiniteListing V) (partition : PointedPartition V h) :
    FiniteListing (PartitionReachablePoolAssembly P partition) :=
  productListing (partitionRegionListing vertices partition)
    (reachablePoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition))

noncomputable def partitionExactPoolAssemblyListing {h : V} (pools : FiniteListing P)
    (vertices : FiniteListing V) (partition : PointedPartition V h) (marked : PartitionRoot partition → Prop) :
    FiniteListing (PartitionExactPoolAssembly P partition marked) :=
  productListing (partitionRegionListing vertices partition)
    (exactPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) marked)

abbrev RegionPoolAssembly (P : Type p) (vertices : FiniteListing V) (h : V) (k : Nat) :=
  Sigma (fun partition : {p : PointedPartition V h // partitionBlockCount vertices p = k} => PartitionPoolAssembly P partition.val)

abbrev RegionReachablePoolAssembly (P : Type p) (vertices : FiniteListing V) (h : V) (k : Nat) :=
  Sigma (fun partition : {p : PointedPartition V h // partitionBlockCount vertices p = k} =>
    PartitionReachablePoolAssembly P partition.val)

noncomputable def regionPoolAssemblyListing (pools : FiniteListing P) (vertices : FiniteListing V) (h : V) (k : Nat) :
    FiniteListing (RegionPoolAssembly P vertices h k) :=
  sigmaListing (selectedPartitionListing vertices h k) (fun partition => partitionPoolAssemblyListing pools vertices partition.val)

noncomputable def regionReachablePoolAssemblyListing (pools : FiniteListing P) (vertices : FiniteListing V) (h : V) (k : Nat) :
    FiniteListing (RegionReachablePoolAssembly P vertices h k) :=
  sigmaListing (selectedPartitionListing vertices h k)
    (fun partition => partitionReachablePoolAssemblyListing pools vertices partition.val)

theorem partition_pool_assembly_count {h : V} (pools : FiniteListing P) (vertices : FiniteListing V)
    (partition : PointedPartition V h) :
    finiteCardinality ⟨partitionPoolAssemblyListing pools vertices partition⟩ =
      finiteCardinality ⟨partitionRegionAssemblyListing vertices partition⟩ *
        2 ^ (pools.elements.length * partitionBlockCount vertices partition) := by
  rw [cardinality_product ⟨partitionRegionListing vertices partition⟩
    ⟨poolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition)⟩,
    pool_header_graph_count pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition),
    partition_region_count vertices partition, partition_region_assembly_count vertices partition]
  exact (Nat.mul_assoc _ _ _).symm

theorem partition_reachable_pool_assembly_count {h : V} (pools : FiniteListing P) (vertices : FiniteListing V)
    (partition : PointedPartition V h) :
    finiteCardinality ⟨partitionReachablePoolAssemblyListing pools vertices partition⟩ =
      blockWeight StrongRootNumber vertices partition *
        finiteCardinality ⟨reachablePoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
          (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition)⟩ := by
  rw [cardinality_product ⟨partitionRegionListing vertices partition⟩
    ⟨reachablePoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition)⟩,
    partition_region_count vertices partition]

theorem partition_exact_pool_assembly_count {h : V} (pools : FiniteListing P) (vertices : FiniteListing V)
    (partition : PointedPartition V h) (marked : PartitionRoot partition → Prop) :
    finiteCardinality ⟨partitionExactPoolAssemblyListing pools vertices partition marked⟩ =
      blockWeight StrongRootNumber vertices partition *
        finiteCardinality ⟨exactPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
          (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) marked⟩ := by
  rw [cardinality_product ⟨partitionRegionListing vertices partition⟩
    ⟨exactPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) marked⟩,
    partition_region_count vertices partition]

theorem region_pool_assembly_count (pools : FiniteListing P) (vertices : FiniteListing V) (h : V) (k : Nat) :
    finiteCardinality ⟨regionPoolAssemblyListing pools vertices h k⟩ =
      finiteCardinality ⟨regionAcyclicAssemblyListing vertices h k⟩ * 2 ^ (pools.elements.length * k) := by
  have counted := cardinality_sigma (selectedPartitionListing vertices h k)
    (fun partition => ⟨partitionPoolAssemblyListing pools vertices partition.val⟩)
    ⟨regionPoolAssemblyListing pools vertices h k⟩
  have assemblies := cardinality_sigma (selectedPartitionListing vertices h k)
    (fun partition => ⟨partitionRegionAssemblyListing vertices partition.val⟩)
    ⟨regionAcyclicAssemblyListing vertices h k⟩
  refine counted.trans ?_
  have terms := congrArg List.sum (List.map_congr_left (l := (selectedPartitionListing vertices h k).elements)
    (fun partition _ => (partition_pool_assembly_count pools vertices partition.val).trans
      (congrArg (fun n => finiteCardinality ⟨partitionRegionAssemblyListing vertices partition.val⟩ *
        2 ^ (pools.elements.length * n)) partition.property)))
  exact terms.trans ((sum_map_mul_right_nat _ _ _).trans (congrArg (fun count => count * 2 ^ (pools.elements.length * k)) assemblies.symm))

theorem partition_pool_assembly_exact_mark_sum {h : V} (pools : FiniteListing P) (vertices : FiniteListing V)
    (partition : PointedPartition V h) :
    finiteCardinality ⟨partitionPoolAssemblyListing pools vertices partition⟩ =
      ((predicateListing (partitionRootListing vertices partition).elements (partitionRootListing vertices partition).complete).elements.map
        (fun marked => finiteCardinality ⟨partitionExactPoolAssemblyListing pools vertices partition marked⟩)).sum := by
  have marked := pool_graph_exact_reached_mark_sum pools (subtypeListing vertices (fun v => v ≠ h))
    (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition)
  have count := cardinality_product ⟨partitionRegionListing vertices partition⟩
    ⟨poolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition)⟩
    ⟨partitionPoolAssemblyListing pools vertices partition⟩
  refine count.trans ?_
  rw [marked, ← sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro marked _
  exact (cardinality_product ⟨partitionRegionListing vertices partition⟩
    ⟨exactPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) marked⟩
    ⟨partitionExactPoolAssemblyListing pools vertices partition marked⟩).symm

noncomputable def RegionReachablePoolAssemblyNumber (a n k : Nat) : Nat :=
  finiteCardinality ⟨regionReachablePoolAssemblyListing (finListing a) (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ k⟩

end ReducibleFlow.Formal

