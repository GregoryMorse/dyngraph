module
public import SesePartitionWeightCoordinates
public import ActualFlatSeries
public import LevelAssemblyFinitePlainKeys

@[expose] public section

/-! Full labeled SESE composition: group every actual pointed partition,
use its selected headers exactly once, and identify all Bell coefficients.
The block/Phi recursion is still needed to supply efficient block contents. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem sese_original_weighted_block_convolution (vertices : FiniteListing V) (h : V) :
    RootSubsetNumber vertices (fun _ => True) =
      ((finListing vertices.elements.length).elements.map (fun b =>
        FlatNumber b.val * WeightedBlockNumber SeseFixedHeaderNumber (vertices.elements.length - 1) b.val)).sum := by
  classical
  let tag : PointedPartition V h → Fin vertices.elements.length := fun partition =>
    ⟨partitionBlockCount vertices partition, by
      have bound := cone_layer_roots_bounded vertices
        ⟨partition, fun root => starRootedCone (partitionFiberRoot partition root)⟩
      have positive := finite_listing_positive vertices h
      change partitionBlockCount vertices partition ≤ vertices.elements.length - 1 at bound
      omega⟩
  rw [sese_normalized_original_partition_product_sum vertices h]
  have coordinates := congrArg List.sum (List.map_congr_left
    (l := (pointedPartitionListing vertices h).elements)
    (fun partition _ => (sese_partition_product_weight_coordinates vertices partition).trans
      (Nat.mul_comm _ _)))
  refine coordinates.trans ((weighted_tag_grouping_nat (pointedPartitionListing vertices h).elements
    (finListing vertices.elements.length) tag (blockWeight SeseFixedHeaderNumber vertices)
    (fun b => FlatNumber b.val)).trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  have masks : (fun partition : PointedPartition V h =>
      if tag partition = b then blockWeight SeseFixedHeaderNumber vertices partition else 0) =
      (fun partition => if partitionBlockCount vertices partition = b.val then
        blockWeight SeseFixedHeaderNumber vertices partition else 0) := by
    funext partition
    have same : tag partition = b ↔ partitionBlockCount vertices partition = b.val :=
      ⟨fun equal => congrArg Fin.val equal, fun equal => Fin.ext equal⟩
    by_cases selected : tag partition = b
    · rw [ite_eq_left selected, ite_eq_left (same.mp selected)]
    · rw [ite_eq_right selected, ite_eq_right (fun equal => selected (same.mpr equal))]
  rw [masks]
  change blockWeightNumber SeseFixedHeaderNumber vertices h b.val * FlatNumber b.val = _
  rw [block_weight_number_by_size]
  exact Nat.mul_comm _ _

theorem sese_weighted_block_table_model (n b : Nat) :
    BlockTable SeseBlockNumber n b = WeightedBlockNumber SeseFixedHeaderNumber n b := by
  have content : SeseBlockNumber = (fun k => k * SeseFixedHeaderNumber k) :=
    funext sese_block_number_header_factor
  rw [content]
  exact block_table_agrees_weighted_partitions SeseFixedHeaderNumber n b

theorem sese_numeric_original_block_convolution (n : Nat) :
    EverywhereStrongNumber (n + 1) =
      ((List.finRange (n + 1)).map (fun b => FlatNumber b.val * BlockTable SeseBlockNumber n b.val)).sum := by
  have counted := sese_original_weighted_block_convolution (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩
  rw [fin_listing_length, Nat.add_sub_cancel] at counted
  refine counted.trans ?_
  apply congrArg List.sum
  exact List.map_congr_left (fun b _ => congrArg (fun value => FlatNumber b.val * value)
    (sese_weighted_block_table_model n b.val).symm)

noncomputable def seseBlockSeries : IntegerSeries := fun k => (SeseBlockNumber k : Int)

/-- Coefficient n is the original Vall(n+1), so the root is differentiated
off exactly as in the manuscript's x^(m-1)/(m-1)! convention. -/
noncomputable def everywhereRootedSeries : IntegerSeries := fun n => (EverywhereStrongNumber (n + 1) : Int)

theorem sese_integer_bell_block_model (n b : Nat) :
    integerBellTable seseBlockSeries n b = (WeightedBlockNumber SeseFixedHeaderNumber n b : Int) :=
  (integer_bell_nat_content SeseBlockNumber n b).trans
    (congrArg Int.ofNat (sese_weighted_block_table_model n b))

theorem sese_original_series_composition (n : Nat) :
    everywhereRootedSeries n = exponentialSeriesCompose flatGraphSeries seseBlockSeries n := by
  unfold everywhereRootedSeries exponentialSeriesCompose flatGraphSeries seseBlockSeries
  rw [sese_numeric_original_block_convolution, ← sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  rw [integer_bell_nat_content, Int.natCast_mul, Int.mul_comm]

theorem sese_original_series_composition_all :
    everywhereRootedSeries = exponentialSeriesCompose flatGraphSeries seseBlockSeries :=
  funext sese_original_series_composition

theorem sese_original_native_flat_composition :
    everywhereRootedSeries = exponentialSeriesCompose flatSeriesCount seseBlockSeries :=
  sese_original_series_composition_all.trans
    (congrArg (fun outer => exponentialSeriesCompose outer seseBlockSeries) actual_flat_series_unique.2)

theorem sese_block_series_zero : seseBlockSeries 0 = 0 := by
  unfold seseBlockSeries
  rw [sese_block_number_header_factor, Nat.zero_mul, Int.natCast_zero]

theorem sese_everywhere_rooted_series_zero : everywhereRootedSeries 0 = 1 := by
  rw [sese_original_series_composition, exponential_compose_zero]
  exact congrArg Int.ofNat flat_number_zero

end ReducibleFlow.Formal

