module
public import ReachablePartitionReindexing
public import SourcePartitionBlockGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

open Classical

theorem reachable_partition_sum_integer (a : Nat) (vertices : FiniteListing V) (h : V) (k : Nat) :
    ((pointedPartitionListing vertices h).elements.map (fun partition =>
      if partitionBlockCount vertices partition = k then
        (finiteCardinality ⟨partitionReachablePoolAssemblyListing (finListing a) vertices partition⟩ : Int) else 0)).sum =
      (RegionReachablePoolAssemblyNumber a (vertices.elements.length - 1) k : Int) := by
  have counted := (region_reachable_pool_partition_sum (finListing a) vertices h k).symm.trans
    (region_reachable_pool_count_by_size a vertices h k)
  have cast := congrArg (fun count : Nat => (count : Int)) counted
  rw [← sum_map_nat_cast] at cast
  refine Eq.trans ?_ cast
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  by_cases same : partitionBlockCount vertices partition = k
  · simp only [if_pos same]
  · simp only [if_neg same, Int.natCast_zero]

theorem reachable_partition_block_grouping (a : Nat) (vertices : FiniteListing V) (h : V) (value : Nat → Int) :
    ((pointedPartitionListing vertices h).elements.map (fun partition =>
      (finiteCardinality ⟨partitionReachablePoolAssemblyListing (finListing a) vertices partition⟩ : Int) *
        value (partitionBlockCount vertices partition))).sum =
      IntPrefixSum vertices.elements.length (fun k =>
        (RegionReachablePoolAssemblyNumber a (vertices.elements.length - 1) k : Int) * value k) := by
  let tag : PointedPartition V h → Fin vertices.elements.length := fun partition =>
    ⟨partitionBlockCount vertices partition, by
      have bound := pointed_partition_block_bound vertices h partition
      have positive := finite_listing_positive vertices h
      omega⟩
  letI : DecidableEq (Fin vertices.elements.length) := Classical.typeDecidableEq _
  have grouped := weighted_tag_grouping_integer (pointedPartitionListing vertices h).elements
    (finListing vertices.elements.length) tag
    (fun partition => (finiteCardinality ⟨partitionReachablePoolAssemblyListing (finListing a) vertices partition⟩ : Int))
    (fun k => value k.val)
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  have mask : ∀ partition : PointedPartition V h, tag partition = k ↔ partitionBlockCount vertices partition = k.val :=
    fun _ => ⟨fun same => congrArg Fin.val same, fun same => Fin.ext same⟩
  have inner : ((pointedPartitionListing vertices h).elements.map (fun partition =>
      if tag partition = k then
        (finiteCardinality ⟨partitionReachablePoolAssemblyListing (finListing a) vertices partition⟩ : Int) else 0)).sum =
        (RegionReachablePoolAssemblyNumber a (vertices.elements.length - 1) k.val : Int) := by
    have terms := congrArg List.sum (List.map_congr_left (l := (pointedPartitionListing vertices h).elements)
      (fun partition _ => show
        (if tag partition = k then
          (finiteCardinality ⟨partitionReachablePoolAssemblyListing (finListing a) vertices partition⟩ : Int) else 0) =
        (if partitionBlockCount vertices partition = k.val then
          (finiteCardinality ⟨partitionReachablePoolAssemblyListing (finListing a) vertices partition⟩ : Int) else 0) from by
        by_cases same : tag partition = k
        · rw [if_pos same, if_pos ((mask partition).mp same)]
        · rw [if_neg same, if_neg (fun equal => same ((mask partition).mpr equal))]))
    exact terms.trans (reachable_partition_sum_integer a vertices h k.val)
  exact congrArg (fun count : Int => count * value k.val) inner

noncomputable def poolPartitionPairWeight (a : Nat) (leftVertices : FiniteListing V) (h : V)
    (rightVertices : FiniteListing W) (j : W) (k : Nat)
    (pair : PointedPartition V h × PointedPartition W j) : Int :=
  if partitionBlockCount leftVertices pair.fst + partitionBlockCount rightVertices pair.snd = k then
    (finiteCardinality ⟨partitionReachablePoolAssemblyListing (finListing a) leftVertices pair.fst⟩ : Int) *
    (finiteCardinality ⟨partitionRegionAssemblyListing rightVertices pair.snd⟩ : Int) *
    (2 ^ ((rightVertices.elements.length - 1) * partitionBlockCount leftVertices pair.fst) : Nat)
  else 0

theorem pool_partition_pair_right_sum (a : Nat) (leftVertices : FiniteListing V) (h : V)
    (rightVertices : FiniteListing W) (j : W) (k : Nat) (left : PointedPartition V h) :
    ((pointedPartitionListing rightVertices j).elements.map (fun right =>
      poolPartitionPairWeight a leftVertices h rightVertices j k (left, right))).sum =
        (finiteCardinality ⟨partitionReachablePoolAssemblyListing (finListing a) leftVertices left⟩ : Int) *
          (if partitionBlockCount leftVertices left ≤ k then
            (RegionAcyclicAssemblyNumber (rightVertices.elements.length - 1) (k - partitionBlockCount leftVertices left) : Int) *
              (2 ^ ((rightVertices.elements.length - 1) * partitionBlockCount leftVertices left) : Nat)
            else 0) := by
  let m := partitionBlockCount leftVertices left
  by_cases bounded : m ≤ k
  · rw [if_pos bounded]
    have terms : ∀ right : PointedPartition W j,
        poolPartitionPairWeight a leftVertices h rightVertices j k (left, right) =
        ((finiteCardinality ⟨partitionReachablePoolAssemblyListing (finListing a) leftVertices left⟩ : Int) *
          (2 ^ ((rightVertices.elements.length - 1) * m) : Nat)) *
          (if partitionBlockCount rightVertices right = k - m then
            (finiteCardinality ⟨partitionRegionAssemblyListing rightVertices right⟩ : Int) else 0) := by
      intro right
      by_cases same : partitionBlockCount rightVertices right = k - m
      · have total : partitionBlockCount leftVertices left + partitionBlockCount rightVertices right = k := by
          change m + _ = k
          omega
        unfold poolPartitionPairWeight
        rw [if_pos total, if_pos same]
        ac_rfl
      · have total : ¬ partitionBlockCount leftVertices left + partitionBlockCount rightVertices right = k := by
          change ¬ m + _ = k
          omega
        unfold poolPartitionPairWeight
        rw [if_neg total, if_neg same, Int.mul_zero]
    rw [congrArg List.sum (List.map_congr_left (fun right _ => terms right)), sum_map_mul_left_integer,
      region_assembly_partition_sum_integer rightVertices j (k - m)]
    ac_rfl
  · rw [if_neg bounded, Int.mul_zero]
    have terms : ∀ right : PointedPartition W j,
        poolPartitionPairWeight a leftVertices h rightVertices j k (left, right) = 0 := by
      intro right
      unfold poolPartitionPairWeight
      rw [if_neg (show ¬ partitionBlockCount leftVertices left + partitionBlockCount rightVertices right = k by
        change ¬ m + _ = k
        omega)]
    rw [congrArg List.sum (List.map_congr_left (fun right _ => terms right))]
    exact sum_map_zero_integer _

theorem pool_partition_pair_block_convolution (a : Nat) (leftVertices : FiniteListing V) (h : V)
    (rightVertices : FiniteListing W) (j : W) (k : Nat) :
    ((productListing (pointedPartitionListing leftVertices h) (pointedPartitionListing rightVertices j)).elements.map
      (poolPartitionPairWeight a leftVertices h rightVertices j k)).sum =
        IntPrefixSum leftVertices.elements.length (fun m =>
          (RegionReachablePoolAssemblyNumber a (leftVertices.elements.length - 1) m : Int) *
            (if m ≤ k then (RegionAcyclicAssemblyNumber (rightVertices.elements.length - 1) (k - m) : Int) *
              (2 ^ ((rightVertices.elements.length - 1) * m) : Nat) else 0)) := by
  rw [weighted_product_sum_integer]
  have terms := congrArg List.sum (List.map_congr_left (l := (pointedPartitionListing leftVertices h).elements)
    (fun left _ => pool_partition_pair_right_sum a leftVertices h rightVertices j k left))
  exact terms.trans (reachable_partition_block_grouping a leftVertices h (fun m =>
    if m ≤ k then (RegionAcyclicAssemblyNumber (rightVertices.elements.length - 1) (k - m) : Int) *
      (2 ^ ((rightVertices.elements.length - 1) * m) : Nat) else 0))

end ReducibleFlow.Formal

