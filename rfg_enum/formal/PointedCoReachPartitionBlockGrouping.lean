module
public import PointedCoReachAssemblyRelabeling
public import CoReachSinkPartitionBlockGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v p
variable {V : Type u} {W : Type v} {P : Type p}

open Classical

theorem co_reach_pointed_partition_sum_integer (a : Nat) (vertices : FiniteListing V)
    (h : V) (exit : {v // v ≠ h}) (k : Nat) :
    ((pointedPartitionListing vertices h).elements.map (fun partition =>
      if partitionBlockCount vertices partition = k then
        (finiteCardinality ⟨partitionCoReachPointedAssemblyListing (finListing a) vertices partition exit⟩ : Int) else 0)).sum =
      (RegionCoReachPointedAssemblyNumber a (vertices.elements.length - 1) k : Int) := by
  have counted := (region_co_reach_pointed_partition_sum (finListing a) vertices h exit k).symm.trans
    (region_co_reach_pointed_count_by_size a vertices h exit k)
  have cast := congrArg (fun count : Nat => (count : Int)) counted
  rw [← sum_map_nat_cast] at cast
  refine Eq.trans ?_ cast
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  by_cases same : partitionBlockCount vertices partition = k
  · simp only [if_pos same]
  · simp only [if_neg same, Int.natCast_zero]

theorem co_reach_pointed_partition_block_grouping (a : Nat) (vertices : FiniteListing V)
    (h : V) (exit : {v // v ≠ h}) (value : Nat → Int) :
    ((pointedPartitionListing vertices h).elements.map (fun partition =>
      (finiteCardinality ⟨partitionCoReachPointedAssemblyListing (finListing a) vertices partition exit⟩ : Int) *
        value (partitionBlockCount vertices partition))).sum =
      IntPrefixSum vertices.elements.length (fun k =>
        (RegionCoReachPointedAssemblyNumber a (vertices.elements.length - 1) k : Int) * value k) := by
  let tag : PointedPartition V h → Fin vertices.elements.length := fun partition =>
    ⟨partitionBlockCount vertices partition, by
      have bound := pointed_partition_block_bound vertices h partition
      have positive := finite_listing_positive vertices h
      omega⟩
  letI : DecidableEq (Fin vertices.elements.length) := Classical.typeDecidableEq _
  have grouped := weighted_tag_grouping_integer (pointedPartitionListing vertices h).elements
    (finListing vertices.elements.length) tag
    (fun partition => (finiteCardinality ⟨partitionCoReachPointedAssemblyListing (finListing a) vertices partition exit⟩ : Int))
    (fun k => value k.val)
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  have mask : ∀ partition : PointedPartition V h, tag partition = k ↔ partitionBlockCount vertices partition = k.val :=
    fun _ => ⟨fun same => congrArg Fin.val same, fun same => Fin.ext same⟩
  have inner : ((pointedPartitionListing vertices h).elements.map (fun partition =>
      if tag partition = k then
        (finiteCardinality ⟨partitionCoReachPointedAssemblyListing (finListing a) vertices partition exit⟩ : Int) else 0)).sum =
        (RegionCoReachPointedAssemblyNumber a (vertices.elements.length - 1) k.val : Int) := by
    have terms := congrArg List.sum (List.map_congr_left (l := (pointedPartitionListing vertices h).elements)
      (fun partition _ => show
        (if tag partition = k then
          (finiteCardinality ⟨partitionCoReachPointedAssemblyListing (finListing a) vertices partition exit⟩ : Int) else 0) =
        (if partitionBlockCount vertices partition = k.val then
          (finiteCardinality ⟨partitionCoReachPointedAssemblyListing (finListing a) vertices partition exit⟩ : Int) else 0) from by
        by_cases same : tag partition = k
        · rw [if_pos same, if_pos ((mask partition).mp same)]
        · rw [if_neg same, if_neg (fun equal => same ((mask partition).mpr equal))]))
    exact terms.trans (co_reach_pointed_partition_sum_integer a vertices h exit k.val)
  exact congrArg (fun count : Int => count * value k.val) inner

noncomputable def pointedPoolPartitionPairWeight (a : Nat) (extra : FiniteListing P)
    (leftVertices : FiniteListing V) (h : V) (exit : {v // v ≠ h})
    (rightVertices : FiniteListing W) (j : W) (k : Nat)
    (pair : PointedPartition V h × PointedPartition W j) : Int :=
  if partitionBlockCount leftVertices pair.fst + partitionBlockCount rightVertices pair.snd = k then
    (finiteCardinality ⟨partitionCoReachPointedAssemblyListing (finListing a) leftVertices pair.fst exit⟩ : Int) *
    (finiteCardinality ⟨partitionReachablePoolAssemblyListing (sumListing (finListing a) extra) rightVertices pair.snd⟩ : Int)
  else 0

theorem pointed_pool_partition_pair_right_sum (a : Nat) (extra : FiniteListing P)
    (leftVertices : FiniteListing V) (h : V) (exit : {v // v ≠ h})
    (rightVertices : FiniteListing W) (j : W) (k : Nat) (left : PointedPartition V h) :
    ((pointedPartitionListing rightVertices j).elements.map (fun right =>
      pointedPoolPartitionPairWeight a extra leftVertices h exit rightVertices j k (left, right))).sum =
      (finiteCardinality ⟨partitionCoReachPointedAssemblyListing (finListing a) leftVertices left exit⟩ : Int) *
        (if partitionBlockCount leftVertices left ≤ k then
          (RegionReachablePoolAssemblyNumber (a + extra.elements.length) (rightVertices.elements.length - 1)
            (k - partitionBlockCount leftVertices left) : Int) else 0) := by
  let m := partitionBlockCount leftVertices left
  have poolSize : (sumListing (finListing a) extra).elements.length = a + extra.elements.length := by
    simp only [sumListing, List.length_append, List.length_map, fin_listing_length]
  by_cases bounded : m ≤ k
  · rw [if_pos bounded]
    have terms : ∀ right : PointedPartition W j,
        pointedPoolPartitionPairWeight a extra leftVertices h exit rightVertices j k (left, right) =
        (finiteCardinality ⟨partitionCoReachPointedAssemblyListing (finListing a) leftVertices left exit⟩ : Int) *
          (if partitionBlockCount rightVertices right = k - m then
            (finiteCardinality ⟨partitionReachablePoolAssemblyListing (sumListing (finListing a) extra) rightVertices right⟩ : Int)
          else 0) := by
      intro right
      by_cases same : partitionBlockCount rightVertices right = k - m
      · have total : partitionBlockCount leftVertices left + partitionBlockCount rightVertices right = k := by
          change m + _ = k
          omega
        unfold pointedPoolPartitionPairWeight
        rw [if_pos total, if_pos same]
      · have total : ¬ partitionBlockCount leftVertices left + partitionBlockCount rightVertices right = k := by
          change ¬ m + _ = k
          omega
        unfold pointedPoolPartitionPairWeight
        rw [if_neg total, if_neg same, Int.mul_zero]
    rw [congrArg List.sum (List.map_congr_left (fun right _ => terms right)), sum_map_mul_left_integer,
      reachable_partition_sum_by_pool_size_integer (sumListing (finListing a) extra) rightVertices j (k - m), poolSize]
  · rw [if_neg bounded, Int.mul_zero]
    have terms : ∀ right : PointedPartition W j,
        pointedPoolPartitionPairWeight a extra leftVertices h exit rightVertices j k (left, right) = 0 := by
      intro right
      unfold pointedPoolPartitionPairWeight
      rw [if_neg (show ¬ partitionBlockCount leftVertices left + partitionBlockCount rightVertices right = k by
        change ¬ m + _ = k
        omega)]
    rw [congrArg List.sum (List.map_congr_left (fun right _ => terms right))]
    exact sum_map_zero_integer _

theorem pointed_pool_partition_pair_block_convolution (a : Nat) (extra : FiniteListing P)
    (leftVertices : FiniteListing V) (h : V) (exit : {v // v ≠ h})
    (rightVertices : FiniteListing W) (j : W) (k : Nat) :
    ((productListing (pointedPartitionListing leftVertices h) (pointedPartitionListing rightVertices j)).elements.map
      (pointedPoolPartitionPairWeight a extra leftVertices h exit rightVertices j k)).sum =
      IntPrefixSum leftVertices.elements.length (fun m =>
        (RegionCoReachPointedAssemblyNumber a (leftVertices.elements.length - 1) m : Int) *
          (if m ≤ k then (RegionReachablePoolAssemblyNumber (a + extra.elements.length)
            (rightVertices.elements.length - 1) (k - m) : Int) else 0)) := by
  rw [weighted_product_sum_integer]
  have terms := congrArg List.sum (List.map_congr_left (l := (pointedPartitionListing leftVertices h).elements)
    (fun left _ => pointed_pool_partition_pair_right_sum a extra leftVertices h exit rightVertices j k left))
  exact terms.trans (co_reach_pointed_partition_block_grouping a leftVertices h exit (fun m =>
    if m ≤ k then (RegionReachablePoolAssemblyNumber (a + extra.elements.length)
      (rightVertices.elements.length - 1) (k - m) : Int) else 0))

end ReducibleFlow.Formal

