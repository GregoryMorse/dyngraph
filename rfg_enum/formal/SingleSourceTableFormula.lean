module
public import SourceCorePoolBijection
public import PoolFeederRelabeling
public import ReachablePartitionBlockGrouping
public import ReachableAssemblyTable
public import BasicIdentities

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem simple_source_core_count (vertices : FiniteListing V) (h : V) :
    simpleLabeledCount vertices (RootedSource h) = finiteCardinality ⟨rootSourceCoreListing vertices h⟩ :=
  cardinality_bijection _ _
    (fun graph => ⟨graph.val, graph.property.2.1.1, graph.property.1, graph.property.2.2, graph.property.2.1.2⟩)
    (fun core => ⟨core.val, core.property.2.1, ⟨core.property.1, core.property.2.2.2⟩, core.property.2.2.1⟩)
    (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl)

theorem source_core_reachable_table_count (vertices : FiniteListing V) (h : V) :
    (finiteCardinality ⟨rootSourceCoreListing vertices h⟩ : Int) =
      IntPrefixSum vertices.elements.length (fun k =>
        (RegionReachablePoolAssemblyNumber 1 (vertices.elements.length - 1) k : Int)) := by
  have assemblyCount := congrArg Int.ofNat (source_core_pool_assembly_count vertices h)
  have rows := cardinality_sigma (pointedPartitionListing vertices h)
    (fun partition => ⟨partitionReachablePoolAssemblyListing unitListing vertices partition⟩)
    ⟨sourcePoolRegionAssemblyListing vertices h⟩
  have castRows := (congrArg Int.ofNat rows).trans (sum_map_nat_cast _ _).symm
  have weights : ((pointedPartitionListing vertices h).elements.map
      (fun partition => (finiteCardinality ⟨partitionReachablePoolAssemblyListing unitListing vertices partition⟩ : Int))).sum =
      ((pointedPartitionListing vertices h).elements.map
        (fun partition => (finiteCardinality ⟨partitionReachablePoolAssemblyListing (finListing 1) vertices partition⟩ : Int))).sum :=
    congrArg List.sum (List.map_congr_left (fun partition _ => congrArg Int.ofNat
      (partition_reachable_pool_feeder_count unitListing (finListing 1) unitFinOneLabels vertices partition)))
  have grouped := reachable_partition_block_grouping 1 vertices h (fun _ => 1)
  simp only [Int.mul_one] at grouped
  exact assemblyCount.trans (castRows.trans (weights.trans grouped))

theorem single_source_reachable_table_formula (vertices : FiniteListing V) (h : V) :
    (simpleLabeledCount vertices (RootedSource h) : Int) =
      IntPrefixSum vertices.elements.length (fun k =>
        (RegionReachablePoolAssemblyNumber 1 (vertices.elements.length - 1) k : Int)) := by
  rw [simple_source_core_count vertices h]
  exact source_core_reachable_table_count vertices h

theorem labeled_single_source_table_formula {n : Nat} (h : Fin n) :
    (simpleLabeledCount (finListing n) (RootedSource h) : Int) =
      IntPrefixSum n (fun k => (RegionReachablePoolAssemblyNumber 1 (n - 1) k : Int)) := by
  have actual := single_source_reachable_table_formula (finListing n) h
  rw [fin_listing_length] at actual
  exact actual

theorem labeled_single_source_evaluator_formula {n : Nat} (h : Fin n) :
    (simpleLabeledCount (finListing n) (RootedSource h) : Int) =
      IntPrefixSum n (fun k => reachableAssemblyTable RegionAcyclicAssemblyNumber 1 (n - 1) k) := by
  have actual := labeled_single_source_table_formula h
  simpa only [reachable_assembly_table_exact] using actual

theorem single_source_table_tail_zero {n : Nat} (h : Fin n) (k : Nat) (tail : n ≤ k) :
    RegionReachablePoolAssemblyNumber 1 (n - 1) k = 0 := by
  have positive : 0 < n := Nat.zero_lt_of_lt h.isLt
  exact region_reachable_pool_number_above_size 1 (n - 1) k (by omega)

theorem labeled_rooted_from_source_table_formula {n : Nat} (h : Fin n) :
    (simpleLabeledCount (finListing n) (RootedReducible h) : Int) =
      (2 ^ (n - 1) : Nat) * IntPrefixSum n
        (fun k => reachableAssemblyTable RegionAcyclicAssemblyNumber 1 (n - 1) k) := by
  rw [labeled_entry_edge_factor, Int.natCast_mul, labeled_single_source_evaluator_formula]

end ReducibleFlow.Formal

