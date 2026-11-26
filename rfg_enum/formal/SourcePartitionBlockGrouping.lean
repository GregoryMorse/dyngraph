module
public import SourcePartitionReindexing
public import RegionAcyclicAssemblyRelabeling
public import WeightedPiTagGrouping
public import AnchorMassVectorAssembly

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

open Classical

theorem pointed_partition_block_bound (vertices : FiniteListing V) (h : V) (partition : PointedPartition V h) :
    partitionBlockCount vertices partition ≤ vertices.elements.length - 1 :=
  cone_layer_roots_bounded vertices
    ⟨partition, fun root => starRootedCone (partitionFiberRoot partition root)⟩

theorem region_block_partition_sum (vertices : FiniteListing V) (h : V) (k : Nat) :
    ((pointedPartitionListing vertices h).elements.map (fun partition =>
      if partitionBlockCount vertices partition = k then
        finiteCardinality ⟨partitionRegionListing vertices partition⟩ else 0)).sum =
      RegionBlockNumber (vertices.elements.length - 1) k := by
  have counted := region_block_layer_count_by_size vertices h k
  rw [region_block_layer_count] at counted
  refine Eq.trans ?_ counted
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  rw [partition_region_count vertices partition]

theorem region_block_partition_sum_integer (vertices : FiniteListing V) (h : V) (k : Nat) :
    ((pointedPartitionListing vertices h).elements.map (fun partition =>
      if partitionBlockCount vertices partition = k then
        (finiteCardinality ⟨partitionRegionListing vertices partition⟩ : Int) else 0)).sum =
      (RegionBlockNumber (vertices.elements.length - 1) k : Int) := by
  have cast := congrArg (fun n : Nat => (n : Int)) (region_block_partition_sum vertices h k)
  rw [← sum_map_nat_cast] at cast
  refine Eq.trans ?_ cast
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  by_cases same : partitionBlockCount vertices partition = k
  · simp only [if_pos same]
  · simp only [if_neg same, Int.natCast_zero]

theorem region_partition_block_grouping (vertices : FiniteListing V) (h : V) (value : Nat → Int) :
    ((pointedPartitionListing vertices h).elements.map (fun partition =>
      (finiteCardinality ⟨partitionRegionListing vertices partition⟩ : Int) *
        value (partitionBlockCount vertices partition))).sum =
      IntPrefixSum vertices.elements.length (fun k =>
        (RegionBlockNumber (vertices.elements.length - 1) k : Int) * value k) := by
  let tag : PointedPartition V h → Fin vertices.elements.length := fun partition =>
    ⟨partitionBlockCount vertices partition, by
      have bound := pointed_partition_block_bound vertices h partition
      have positive := finite_listing_positive vertices h
      omega⟩
  letI : DecidableEq (Fin vertices.elements.length) := Classical.typeDecidableEq _
  have grouped := weighted_tag_grouping_integer (pointedPartitionListing vertices h).elements
    (finListing vertices.elements.length) tag
    (fun partition => (finiteCardinality ⟨partitionRegionListing vertices partition⟩ : Int))
    (fun k => value k.val)
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  have mask : ∀ partition : PointedPartition V h, tag partition = k ↔ partitionBlockCount vertices partition = k.val :=
    fun _ => ⟨fun same => congrArg Fin.val same, fun same => Fin.ext same⟩
  have inner : ((pointedPartitionListing vertices h).elements.map (fun partition =>
      if tag partition = k then (finiteCardinality ⟨partitionRegionListing vertices partition⟩ : Int) else 0)).sum =
        (RegionBlockNumber (vertices.elements.length - 1) k.val : Int) := by
    have terms := congrArg List.sum (List.map_congr_left (l := (pointedPartitionListing vertices h).elements)
      (fun partition _ => show
        (if tag partition = k then (finiteCardinality ⟨partitionRegionListing vertices partition⟩ : Int) else 0) =
        (if partitionBlockCount vertices partition = k.val then
          (finiteCardinality ⟨partitionRegionListing vertices partition⟩ : Int) else 0) from by
        by_cases same : tag partition = k
        · rw [if_pos same, if_pos ((mask partition).mp same)]
        · rw [if_neg same, if_neg (fun equal => same ((mask partition).mpr equal))]))
    exact terms.trans (region_block_partition_sum_integer vertices h k.val)
  exact congrArg (fun count : Int => count * value k.val) inner

theorem region_assembly_partition_sum_integer (vertices : FiniteListing V) (h : V) (k : Nat) :
    ((pointedPartitionListing vertices h).elements.map (fun partition =>
      if partitionBlockCount vertices partition = k then
        (finiteCardinality ⟨partitionRegionAssemblyListing vertices partition⟩ : Int) else 0)).sum =
      (RegionAcyclicAssemblyNumber (vertices.elements.length - 1) k : Int) := by
  have counted := (region_acyclic_assembly_partition_sum vertices h k).symm.trans
    (region_acyclic_assembly_count_by_size vertices h k)
  have cast := congrArg (fun n : Nat => (n : Int)) counted
  rw [← sum_map_nat_cast] at cast
  refine Eq.trans ?_ cast
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  by_cases same : partitionBlockCount vertices partition = k
  · simp only [if_pos same]
  · simp only [if_neg same, Int.natCast_zero]

noncomputable def sourcePartitionPairWeight (leftVertices : FiniteListing V) (h : V)
    (rightVertices : FiniteListing W) (j : W) (s k : Nat)
    (pair : PointedPartition V h × PointedPartition W j) : Int :=
  if partitionBlockCount leftVertices pair.fst + partitionBlockCount rightVertices pair.snd = k then
    nonemptySourceSign (partitionBlockCount leftVertices pair.fst) *
      (finiteCardinality ⟨partitionRegionListing leftVertices pair.fst⟩ : Int) *
      (finiteCardinality ⟨partitionRegionAssemblyListing rightVertices pair.snd⟩ : Int) *
      (2 ^ (s * partitionBlockCount rightVertices pair.snd) : Nat)
  else 0

theorem source_partition_pair_right_sum (leftVertices : FiniteListing V) (h : V)
    (rightVertices : FiniteListing W) (j : W) (s k : Nat) (left : PointedPartition V h) :
    ((pointedPartitionListing rightVertices j).elements.map (fun right =>
      sourcePartitionPairWeight leftVertices h rightVertices j s k (left, right))).sum =
        (finiteCardinality ⟨partitionRegionListing leftVertices left⟩ : Int) *
          (if partitionBlockCount leftVertices left ≤ k then
            nonemptySourceSign (partitionBlockCount leftVertices left) *
              (RegionAcyclicAssemblyNumber (rightVertices.elements.length - 1)
                (k - partitionBlockCount leftVertices left) : Int) *
              (2 ^ (s * (k - partitionBlockCount leftVertices left)) : Nat)
            else 0) := by
  let m := partitionBlockCount leftVertices left
  by_cases bounded : m ≤ k
  · rw [if_pos bounded]
    have terms : ∀ right : PointedPartition W j,
        sourcePartitionPairWeight leftVertices h rightVertices j s k (left, right) =
        ((finiteCardinality ⟨partitionRegionListing leftVertices left⟩ : Int) *
          nonemptySourceSign m * (2 ^ (s * (k - m)) : Nat)) *
          (if partitionBlockCount rightVertices right = k - m then
            (finiteCardinality ⟨partitionRegionAssemblyListing rightVertices right⟩ : Int) else 0) := by
      intro right
      by_cases same : partitionBlockCount rightVertices right = k - m
      · have total : partitionBlockCount leftVertices left + partitionBlockCount rightVertices right = k := by
          change m + _ = k
          omega
        unfold sourcePartitionPairWeight
        rw [if_pos total, if_pos same, same]
        change nonemptySourceSign m * _ * _ * _ = _
        ac_rfl
      · have total : ¬ partitionBlockCount leftVertices left + partitionBlockCount rightVertices right = k := by
          change ¬ m + _ = k
          omega
        unfold sourcePartitionPairWeight
        rw [if_neg total, if_neg same, Int.mul_zero]
    rw [congrArg List.sum (List.map_congr_left (fun right _ => terms right)), sum_map_mul_left_integer,
      region_assembly_partition_sum_integer rightVertices j (k - m)]
    ac_rfl
  · rw [if_neg bounded, Int.mul_zero]
    have terms : ∀ right : PointedPartition W j,
        sourcePartitionPairWeight leftVertices h rightVertices j s k (left, right) = 0 := by
      intro right
      unfold sourcePartitionPairWeight
      rw [if_neg (show ¬ partitionBlockCount leftVertices left + partitionBlockCount rightVertices right = k by
        change ¬ m + _ = k
        omega)]
    rw [congrArg List.sum (List.map_congr_left (fun right _ => terms right))]
    exact sum_map_zero_integer _

theorem source_partition_pair_block_convolution (leftVertices : FiniteListing V) (h : V)
    (rightVertices : FiniteListing W) (j : W) (s k : Nat) :
    ((productListing (pointedPartitionListing leftVertices h) (pointedPartitionListing rightVertices j)).elements.map
      (sourcePartitionPairWeight leftVertices h rightVertices j s k)).sum =
        IntPrefixSum leftVertices.elements.length (fun m =>
          (RegionBlockNumber (leftVertices.elements.length - 1) m : Int) *
            (if m ≤ k then nonemptySourceSign m *
              (RegionAcyclicAssemblyNumber (rightVertices.elements.length - 1) (k - m) : Int) *
              (2 ^ (s * (k - m)) : Nat) else 0)) := by
  rw [weighted_product_sum_integer]
  have terms := congrArg List.sum (List.map_congr_left
    (l := (pointedPartitionListing leftVertices h).elements)
    (fun left _ => source_partition_pair_right_sum leftVertices h rightVertices j s k left))
  exact terms.trans (region_partition_block_grouping leftVertices h (fun m =>
    if m ≤ k then nonemptySourceSign m *
      (RegionAcyclicAssemblyNumber (rightVertices.elements.length - 1) (k - m) : Int) *
      (2 ^ (s * (k - m)) : Nat) else 0))

end ReducibleFlow.Formal

