module
public import MarkedSinkRegionAssemblies
public import SourcePartitionBlockGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

open Classical

noncomputable def markedSinkPartitionPairWeight (markedVertices : FiniteListing V) (h : V)
    (unmarkedVertices : FiniteListing W) (j : W) (k : Nat)
    (pair : PointedPartition V h × PointedPartition W j) : Int :=
  if partitionBlockCount markedVertices pair.fst + partitionBlockCount unmarkedVertices pair.snd = k then
    AlternatingSign (partitionBlockCount markedVertices pair.fst) *
      (finiteCardinality ⟨partitionRegionListing markedVertices pair.fst⟩ : Int) *
      (finiteCardinality ⟨partitionRegionAssemblyListing unmarkedVertices pair.snd⟩ : Int) *
      (2 ^ ((unmarkedVertices.elements.length - 1) * partitionBlockCount markedVertices pair.fst) : Nat)
  else 0

theorem marked_sink_partition_pair_unmarked_sum (markedVertices : FiniteListing V) (h : V)
    (unmarkedVertices : FiniteListing W) (j : W) (k : Nat) (marked : PointedPartition V h) :
    ((pointedPartitionListing unmarkedVertices j).elements.map (fun unmarked =>
      markedSinkPartitionPairWeight markedVertices h unmarkedVertices j k (marked, unmarked))).sum =
        (finiteCardinality ⟨partitionRegionListing markedVertices marked⟩ : Int) *
          (if partitionBlockCount markedVertices marked ≤ k then
            AlternatingSign (partitionBlockCount markedVertices marked) *
              (RegionAcyclicAssemblyNumber (unmarkedVertices.elements.length - 1)
                (k - partitionBlockCount markedVertices marked) : Int) *
              (2 ^ ((unmarkedVertices.elements.length - 1) * partitionBlockCount markedVertices marked) : Nat)
            else 0) := by
  let m := partitionBlockCount markedVertices marked
  by_cases bounded : m ≤ k
  · rw [if_pos bounded]
    have terms : ∀ unmarked : PointedPartition W j,
        markedSinkPartitionPairWeight markedVertices h unmarkedVertices j k (marked, unmarked) =
        ((finiteCardinality ⟨partitionRegionListing markedVertices marked⟩ : Int) *
          AlternatingSign m * (2 ^ ((unmarkedVertices.elements.length - 1) * m) : Nat)) *
          (if partitionBlockCount unmarkedVertices unmarked = k - m then
            (finiteCardinality ⟨partitionRegionAssemblyListing unmarkedVertices unmarked⟩ : Int) else 0) := by
      intro unmarked
      by_cases same : partitionBlockCount unmarkedVertices unmarked = k - m
      · have total : partitionBlockCount markedVertices marked + partitionBlockCount unmarkedVertices unmarked = k := by
          change m + _ = k
          omega
        unfold markedSinkPartitionPairWeight
        rw [if_pos total, if_pos same]
        ac_rfl
      · have total : ¬ partitionBlockCount markedVertices marked + partitionBlockCount unmarkedVertices unmarked = k := by
          change ¬ m + _ = k
          omega
        unfold markedSinkPartitionPairWeight
        rw [if_neg total, if_neg same, Int.mul_zero]
    rw [congrArg List.sum (List.map_congr_left (fun unmarked _ => terms unmarked)), sum_map_mul_left_integer,
      region_assembly_partition_sum_integer unmarkedVertices j (k - m)]
    ac_rfl
  · rw [if_neg bounded, Int.mul_zero]
    have terms : ∀ unmarked : PointedPartition W j,
        markedSinkPartitionPairWeight markedVertices h unmarkedVertices j k (marked, unmarked) = 0 := by
      intro unmarked
      unfold markedSinkPartitionPairWeight
      rw [if_neg (show ¬ partitionBlockCount markedVertices marked + partitionBlockCount unmarkedVertices unmarked = k by
        change ¬ m + _ = k
        omega)]
    rw [congrArg List.sum (List.map_congr_left (fun unmarked _ => terms unmarked))]
    exact sum_map_zero_integer _

theorem marked_sink_partition_pair_block_convolution (markedVertices : FiniteListing V) (h : V)
    (unmarkedVertices : FiniteListing W) (j : W) (k : Nat) :
    ((productListing (pointedPartitionListing markedVertices h) (pointedPartitionListing unmarkedVertices j)).elements.map
      (markedSinkPartitionPairWeight markedVertices h unmarkedVertices j k)).sum =
        IntPrefixSum markedVertices.elements.length (fun m =>
          (RegionBlockNumber (markedVertices.elements.length - 1) m : Int) *
            (if m ≤ k then AlternatingSign m *
              (RegionAcyclicAssemblyNumber (unmarkedVertices.elements.length - 1) (k - m) : Int) *
              (2 ^ ((unmarkedVertices.elements.length - 1) * m) : Nat) else 0)) := by
  rw [weighted_product_sum_integer]
  have terms := congrArg List.sum (List.map_congr_left (l := (pointedPartitionListing markedVertices h).elements)
    (fun marked _ => marked_sink_partition_pair_unmarked_sum markedVertices h unmarkedVertices j k marked))
  exact terms.trans (region_partition_block_grouping markedVertices h (fun m =>
    if m ≤ k then AlternatingSign m *
      (RegionAcyclicAssemblyNumber (unmarkedVertices.elements.length - 1) (k - m) : Int) *
      (2 ^ ((unmarkedVertices.elements.length - 1) * m) : Nat) else 0))

end ReducibleFlow.Formal

