module
public import SinkCoReachRelabeling
public import PooledAssemblyRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

abbrev PartitionReachableSinkAssembly (P : Type p) {h : V} (partition : PointedPartition V h) :=
  PartitionRegions partition × ReachableSinkPoolHeaderGraph P (regionAssemblyHeaderOwner partition)

abbrev PartitionCoReachSinkAssembly (P : Type p) {h : V} (partition : PointedPartition V h) :=
  PartitionRegions partition × CoReachSinkPoolHeaderGraph P (regionAssemblyHeaderOwner partition)

abbrev PartitionExactCoReachSinkAssembly (P : Type p) {h : V} (partition : PointedPartition V h)
    (required : PartitionRoot partition → Prop) :=
  PartitionRegions partition × ExactCoReachSinkPoolHeaderGraph P (regionAssemblyHeaderOwner partition) required

noncomputable def partitionReachableSinkAssemblyListing {h : V} (pools : FiniteListing P)
    (vertices : FiniteListing V) (partition : PointedPartition V h) :
    FiniteListing (PartitionReachableSinkAssembly P partition) :=
  productListing (partitionRegionListing vertices partition)
    (reachableSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition))

noncomputable def partitionCoReachSinkAssemblyListing {h : V} (pools : FiniteListing P)
    (vertices : FiniteListing V) (partition : PointedPartition V h) :
    FiniteListing (PartitionCoReachSinkAssembly P partition) :=
  productListing (partitionRegionListing vertices partition)
    (coReachSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition))

noncomputable def partitionExactCoReachSinkAssemblyListing {h : V} (pools : FiniteListing P)
    (vertices : FiniteListing V) (partition : PointedPartition V h) (required : PartitionRoot partition → Prop) :
    FiniteListing (PartitionExactCoReachSinkAssembly P partition required) :=
  productListing (partitionRegionListing vertices partition)
    (exactCoReachSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) required)

abbrev RegionReachableSinkAssembly (P : Type p) (vertices : FiniteListing V) (h : V) (k : Nat) :=
  Sigma (fun partition : {p : PointedPartition V h // partitionBlockCount vertices p = k} =>
    PartitionReachableSinkAssembly P partition.val)

abbrev RegionCoReachSinkAssembly (P : Type p) (vertices : FiniteListing V) (h : V) (k : Nat) :=
  Sigma (fun partition : {p : PointedPartition V h // partitionBlockCount vertices p = k} =>
    PartitionCoReachSinkAssembly P partition.val)

noncomputable def regionReachableSinkAssemblyListing (pools : FiniteListing P)
    (vertices : FiniteListing V) (h : V) (k : Nat) : FiniteListing (RegionReachableSinkAssembly P vertices h k) :=
  sigmaListing (selectedPartitionListing vertices h k)
    (fun partition => partitionReachableSinkAssemblyListing pools vertices partition.val)

noncomputable def regionCoReachSinkAssemblyListing (pools : FiniteListing P)
    (vertices : FiniteListing V) (h : V) (k : Nat) : FiniteListing (RegionCoReachSinkAssembly P vertices h k) :=
  sigmaListing (selectedPartitionListing vertices h k)
    (fun partition => partitionCoReachSinkAssemblyListing pools vertices partition.val)

theorem partition_reachable_sink_assembly_count {h : V} (pools : FiniteListing P)
    (vertices : FiniteListing V) (partition : PointedPartition V h) :
    finiteCardinality ⟨partitionReachableSinkAssemblyListing pools vertices partition⟩ =
      finiteCardinality ⟨partitionReachablePoolAssemblyListing pools vertices partition⟩ *
        2 ^ (vertices.elements.length - 1) := by
  have tails : (subtypeListing vertices (fun v => v ≠ h)).elements.length = vertices.elements.length - 1 :=
    allowed_one_length vertices h
  rw [cardinality_product ⟨partitionRegionListing vertices partition⟩
      ⟨reachableSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
        (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition)⟩,
    reachable_sink_pool_header_graph_count pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition), tails,
    cardinality_product ⟨partitionRegionListing vertices partition⟩
      ⟨reachablePoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
        (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition)⟩]
  exact (Nat.mul_assoc _ _ _).symm

theorem partition_co_reach_sink_assembly_count {h : V} (pools : FiniteListing P)
    (vertices : FiniteListing V) (partition : PointedPartition V h) :
    finiteCardinality ⟨partitionCoReachSinkAssemblyListing pools vertices partition⟩ =
      blockWeight StrongRootNumber vertices partition *
        finiteCardinality ⟨coReachSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
          (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition)⟩ := by
  rw [cardinality_product ⟨partitionRegionListing vertices partition⟩
      ⟨coReachSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
        (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition)⟩,
    partition_region_count vertices partition]

theorem partition_exact_co_reach_sink_assembly_count {h : V} (pools : FiniteListing P)
    (vertices : FiniteListing V) (partition : PointedPartition V h) (required : PartitionRoot partition → Prop) :
    finiteCardinality ⟨partitionExactCoReachSinkAssemblyListing pools vertices partition required⟩ =
      blockWeight StrongRootNumber vertices partition *
        finiteCardinality ⟨exactCoReachSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
          (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) required⟩ := by
  rw [cardinality_product ⟨partitionRegionListing vertices partition⟩
      ⟨exactCoReachSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
        (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) required⟩,
    partition_region_count vertices partition]

theorem partition_reachable_sink_exact_mark_sum {h : V} (pools : FiniteListing P)
    (vertices : FiniteListing V) (partition : PointedPartition V h) :
    finiteCardinality ⟨partitionReachableSinkAssemblyListing pools vertices partition⟩ =
      ((predicateListing (partitionRootListing vertices partition).elements (partitionRootListing vertices partition).complete).elements.map
        (fun required => finiteCardinality ⟨partitionExactCoReachSinkAssemblyListing pools vertices partition required⟩)).sum := by
  rw [cardinality_product ⟨partitionRegionListing vertices partition⟩
      ⟨reachableSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
        (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition)⟩,
    partition_region_count vertices partition,
    sink_pool_graph_exact_co_reached_mark_sum pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition),
    ← sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro required _
  exact (partition_exact_co_reach_sink_assembly_count pools vertices partition required).symm

theorem region_reachable_sink_assembly_count (pools : FiniteListing P)
    (vertices : FiniteListing V) (h : V) (k : Nat) :
    finiteCardinality ⟨regionReachableSinkAssemblyListing pools vertices h k⟩ =
      finiteCardinality ⟨regionReachablePoolAssemblyListing pools vertices h k⟩ * 2 ^ (vertices.elements.length - 1) := by
  have sinkCount := cardinality_sigma (selectedPartitionListing vertices h k)
    (fun partition => ⟨partitionReachableSinkAssemblyListing pools vertices partition.val⟩)
    ⟨regionReachableSinkAssemblyListing pools vertices h k⟩
  have baseCount := cardinality_sigma (selectedPartitionListing vertices h k)
    (fun partition => ⟨partitionReachablePoolAssemblyListing pools vertices partition.val⟩)
    ⟨regionReachablePoolAssemblyListing pools vertices h k⟩
  have terms := congrArg List.sum (List.map_congr_left (l := (selectedPartitionListing vertices h k).elements)
    (fun partition _ => partition_reachable_sink_assembly_count pools vertices partition.val))
  exact sinkCount.trans (terms.trans ((sum_map_mul_right_nat _ _ _).trans
    (congrArg (fun count => count * 2 ^ (vertices.elements.length - 1)) baseCount.symm)))

noncomputable def RegionCoReachSinkAssemblyNumber (a n k : Nat) : Nat :=
  finiteCardinality ⟨regionCoReachSinkAssemblyListing (finListing a) (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ k⟩

theorem region_reachable_sink_number_minuend (a n k : Nat) :
    finiteCardinality ⟨regionReachableSinkAssemblyListing (finListing a) (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ k⟩ =
      RegionReachablePoolAssemblyNumber a n k * 2 ^ n := by
  rw [region_reachable_sink_assembly_count (finListing a) (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ k,
    fin_listing_length]
  rfl

end ReducibleFlow.Formal

