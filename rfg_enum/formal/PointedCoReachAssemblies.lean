module
public import PointedCoReachRelabeling
public import PooledAssemblyRelabeling
public import AcyclicAssemblyTable

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

abbrev PartitionCoReachPointedAssembly (P : Type p) {h : V} (partition : PointedPartition V h)
    (exit : {v // v ≠ h}) :=
  PartitionRegions partition × CoReachPointedPoolHeaderGraph P (regionAssemblyHeaderOwner partition)
    (regionAssemblyHeaderOwner partition exit)

abbrev PartitionExactCoReachPointedAssembly (P : Type p) {h : V} (partition : PointedPartition V h)
    (exit : {v // v ≠ h}) (required : PartitionRoot partition → Prop) :=
  PartitionRegions partition × ExactCoReachPointedPoolHeaderGraph P (regionAssemblyHeaderOwner partition)
    (regionAssemblyHeaderOwner partition exit) required

noncomputable def partitionCoReachPointedAssemblyListing {h : V} (pools : FiniteListing P)
    (vertices : FiniteListing V) (partition : PointedPartition V h) (exit : {v // v ≠ h}) :
    FiniteListing (PartitionCoReachPointedAssembly P partition exit) :=
  productListing (partitionRegionListing vertices partition)
    (coReachPointedPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition)
      (regionAssemblyHeaderOwner partition exit))

noncomputable def partitionExactCoReachPointedAssemblyListing {h : V} (pools : FiniteListing P)
    (vertices : FiniteListing V) (partition : PointedPartition V h) (exit : {v // v ≠ h})
    (required : PartitionRoot partition → Prop) : FiniteListing (PartitionExactCoReachPointedAssembly P partition exit required) :=
  productListing (partitionRegionListing vertices partition)
    (exactCoReachPointedPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition)
      (regionAssemblyHeaderOwner partition exit) required)

abbrev RegionCoReachPointedAssembly (P : Type p) (vertices : FiniteListing V) (h : V)
    (exit : {v // v ≠ h}) (k : Nat) :=
  Sigma (fun partition : {p : PointedPartition V h // partitionBlockCount vertices p = k} =>
    PartitionCoReachPointedAssembly P partition.val exit)

noncomputable def regionCoReachPointedAssemblyListing (pools : FiniteListing P)
    (vertices : FiniteListing V) (h : V) (exit : {v // v ≠ h}) (k : Nat) :
    FiniteListing (RegionCoReachPointedAssembly P vertices h exit k) :=
  sigmaListing (selectedPartitionListing vertices h k)
    (fun partition => partitionCoReachPointedAssemblyListing pools vertices partition.val exit)

theorem partition_co_reach_pointed_assembly_count {h : V} (pools : FiniteListing P)
    (vertices : FiniteListing V) (partition : PointedPartition V h) (exit : {v // v ≠ h}) :
    finiteCardinality ⟨partitionCoReachPointedAssemblyListing pools vertices partition exit⟩ =
      blockWeight StrongRootNumber vertices partition *
        finiteCardinality ⟨coReachPointedPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
          (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition)
          (regionAssemblyHeaderOwner partition exit)⟩ := by
  rw [cardinality_product ⟨partitionRegionListing vertices partition⟩
    ⟨coReachPointedPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) (regionAssemblyHeaderOwner partition exit)⟩,
    partition_region_count vertices partition]

theorem partition_exact_co_reach_pointed_assembly_count {h : V} (pools : FiniteListing P)
    (vertices : FiniteListing V) (partition : PointedPartition V h) (exit : {v // v ≠ h})
    (required : PartitionRoot partition → Prop) :
    finiteCardinality ⟨partitionExactCoReachPointedAssemblyListing pools vertices partition exit required⟩ =
      blockWeight StrongRootNumber vertices partition *
        finiteCardinality ⟨exactCoReachPointedPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
          (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition)
          (regionAssemblyHeaderOwner partition exit) required⟩ := by
  rw [cardinality_product ⟨partitionRegionListing vertices partition⟩
    ⟨exactCoReachPointedPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) (regionAssemblyHeaderOwner partition exit) required⟩,
    partition_region_count vertices partition]

theorem partition_reachable_pointed_exact_mark_sum {h : V} (pools : FiniteListing P)
    (vertices : FiniteListing V) (partition : PointedPartition V h) (exit : {v // v ≠ h}) :
    finiteCardinality ⟨partitionReachablePoolAssemblyListing pools vertices partition⟩ =
      ((predicateListing (partitionRootListing vertices partition).elements (partitionRootListing vertices partition).complete).elements.map
        (fun required => finiteCardinality ⟨partitionExactCoReachPointedAssemblyListing pools vertices partition exit required⟩)).sum := by
  rw [partition_reachable_pool_assembly_count pools vertices partition,
    pointed_pool_graph_exact_co_reached_mark_sum pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) (regionAssemblyHeaderOwner partition exit),
    ← sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro required _
  exact (partition_exact_co_reach_pointed_assembly_count pools vertices partition exit required).symm

noncomputable def RegionCoReachPointedAssemblyNumber (a : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, k => finiteCardinality ⟨regionCoReachPointedAssemblyListing (finListing a)
      (finListing (n + 2)) ⟨0, by omega⟩ ⟨⟨1, by omega⟩, fun same => by
        have values := congrArg Fin.val same
        change 1 = 0 at values
        omega⟩ k⟩

theorem region_co_reach_pointed_number_empty (a k : Nat) : RegionCoReachPointedAssemblyNumber a 0 k = 0 := rfl

theorem region_co_reach_pointed_number_above_size (a n k : Nat) (above : n < k) :
    RegionCoReachPointedAssemblyNumber a n k = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    apply cardinality_empty
    intro assembly
    have bound := pointed_partition_block_bound (finListing (n + 2)) ⟨0, by omega⟩ assembly.fst.val
    rw [fin_listing_length, assembly.fst.property] at bound
    omega

theorem region_co_reach_pointed_number_zero_blocks (a n : Nat) :
    RegionCoReachPointedAssemblyNumber a n 0 = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    apply cardinality_empty
    intro assembly
    let exit : {v : Fin (n + 2) // v ≠ ⟨0, by omega⟩} := ⟨⟨1, by omega⟩, fun same => by
      have values := congrArg Fin.val same
      change 1 = 0 at values
      omega⟩
    have positive := finite_listing_positive (partitionRootListing (finListing (n + 2)) assembly.fst.val)
      (regionAssemblyHeaderOwner assembly.fst.val exit)
    change 0 < partitionBlockCount (finListing (n + 2)) assembly.fst.val at positive
    rw [assembly.fst.property] at positive
    omega

end ReducibleFlow.Formal

