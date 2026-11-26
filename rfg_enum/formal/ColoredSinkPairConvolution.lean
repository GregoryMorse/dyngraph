module
public import ColoredPartitionBlockGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

open Classical

noncomputable def coloredSinkPartitionPairWeight (a : Nat) (leftVertices : FiniteListing V) (h : V)
    (leftMarks : V → Prop) (rightVertices : FiniteListing W) (j : W) (rightMarks : W → Prop) (k : Nat)
    (pair : SaturatedPointedPartition V h leftMarks × SaturatedPointedPartition W j rightMarks) : Int :=
  if partitionBlockCount leftVertices pair.fst.val + partitionBlockCount rightVertices pair.snd.val = k then
    signedMarkedReachPartitionWeight a leftVertices leftMarks pair.fst *
      signedMarkedSinkPartitionWeight rightVertices rightMarks pair.snd *
      (2 ^ (((splitComplementListing rightVertices rightMarks).elements.length - 1) *
        partitionBlockCount leftVertices pair.fst.val) : Nat)
  else 0

theorem colored_sink_partition_pair_right_sum (a : Nat) (leftVertices : FiniteListing V) (h : V)
    (leftMarks : V → Prop) (rightVertices : FiniteListing W) (j : W) (rightMarks : W → Prop)
    (outside : ¬ rightMarks j) (k : Nat) (left : SaturatedPointedPartition V h leftMarks) :
    ((saturatedPointedPartitionListing rightVertices j rightMarks).elements.map (fun right =>
      coloredSinkPartitionPairWeight a leftVertices h leftMarks rightVertices j rightMarks k (left, right))).sum =
      signedMarkedReachPartitionWeight a leftVertices leftMarks left *
        (if partitionBlockCount leftVertices left.val ≤ k then
          markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber
            ((splitComplementListing rightVertices rightMarks).elements.length - 1)
            (splitSelectedListing rightVertices rightMarks).elements.length
            (k - partitionBlockCount leftVertices left.val) *
          (2 ^ (((splitComplementListing rightVertices rightMarks).elements.length - 1) *
            partitionBlockCount leftVertices left.val) : Nat)
        else 0) := by
  let m := partitionBlockCount leftVertices left.val
  by_cases bounded : m ≤ k
  · rw [if_pos bounded]
    have terms : ∀ right : SaturatedPointedPartition W j rightMarks,
        coloredSinkPartitionPairWeight a leftVertices h leftMarks rightVertices j rightMarks k (left, right) =
          (signedMarkedReachPartitionWeight a leftVertices leftMarks left *
            (2 ^ (((splitComplementListing rightVertices rightMarks).elements.length - 1) * m) : Nat)) *
          (if partitionBlockCount rightVertices right.val = k - m then
            signedMarkedSinkPartitionWeight rightVertices rightMarks right else 0) := by
      intro right
      unfold coloredSinkPartitionPairWeight
      by_cases same : partitionBlockCount rightVertices right.val = k - m
      · have total : partitionBlockCount leftVertices left.val + partitionBlockCount rightVertices right.val = k := by
          change m + _ = k
          omega
        rw [if_pos total, if_pos same]
        ac_rfl
      · have total : ¬ partitionBlockCount leftVertices left.val + partitionBlockCount rightVertices right.val = k := by
          change ¬ m + _ = k
          omega
        rw [if_neg total, if_neg same, Int.mul_zero]
    rw [congrArg List.sum (List.map_congr_left (fun right _ => terms right)), sum_map_mul_left_integer,
      signed_marked_sink_partition_mask_sum outside rightVertices (k - m)]
    ac_rfl
  · rw [if_neg bounded, Int.mul_zero]
    have terms : ∀ right : SaturatedPointedPartition W j rightMarks,
        coloredSinkPartitionPairWeight a leftVertices h leftMarks rightVertices j rightMarks k (left, right) = 0 := by
      intro right
      unfold coloredSinkPartitionPairWeight
      rw [if_neg (show ¬ partitionBlockCount leftVertices left.val + partitionBlockCount rightVertices right.val = k by
        change ¬ m + _ = k
        omega)]
    rw [congrArg List.sum (List.map_congr_left (fun right _ => terms right))]
    exact sum_map_zero_integer _

noncomputable def coloredSinkBlockConvolution (a leftUnmarked leftMarked rightUnmarked rightMarked k bound : Nat) : Int :=
  IntPrefixSum bound (fun m => MarkedReachableAssemblyNumber a leftUnmarked leftMarked m *
    (if m ≤ k then markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber
      rightUnmarked rightMarked (k - m) * (2 ^ (rightUnmarked * m) : Nat) else 0))

theorem colored_sink_partition_pair_block_convolution (a : Nat) (leftVertices : FiniteListing V) (h : V)
    (leftMarks : V → Prop) (leftOutside : ¬ leftMarks h) (rightVertices : FiniteListing W) (j : W)
    (rightMarks : W → Prop) (rightOutside : ¬ rightMarks j) (k : Nat) :
    ((productListing (saturatedPointedPartitionListing leftVertices h leftMarks)
      (saturatedPointedPartitionListing rightVertices j rightMarks)).elements.map
      (coloredSinkPartitionPairWeight a leftVertices h leftMarks rightVertices j rightMarks k)).sum =
      coloredSinkBlockConvolution a ((splitComplementListing leftVertices leftMarks).elements.length - 1)
        (splitSelectedListing leftVertices leftMarks).elements.length
        ((splitComplementListing rightVertices rightMarks).elements.length - 1)
        (splitSelectedListing rightVertices rightMarks).elements.length k leftVertices.elements.length := by
  rw [weighted_product_sum_integer]
  have rows := congrArg List.sum (List.map_congr_left
    (l := (saturatedPointedPartitionListing leftVertices h leftMarks).elements)
    (fun left _ => colored_sink_partition_pair_right_sum a leftVertices h leftMarks rightVertices j rightMarks
      rightOutside k left))
  exact rows.trans (signed_marked_reach_partition_block_grouping leftOutside a leftVertices (fun m =>
    if m ≤ k then markedSinkAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber
      ((splitComplementListing rightVertices rightMarks).elements.length - 1)
      (splitSelectedListing rightVertices rightMarks).elements.length (k - m) *
      (2 ^ (((splitComplementListing rightVertices rightMarks).elements.length - 1) * m) : Nat) else 0))

end ReducibleFlow.Formal

