module
public import SeseBlockPhiCounts
public import SeseLabeledCompositionCounts

@[expose] public section

/-! Complete labeled block/Phi convolution and the original C=x Phi(C)
identity. The root factor is counted before passing to EGF coefficients. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem sese_partition_phi_weight_coordinates (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) :
    sesePartitionPhiWeight vertices partition =
      ReturnLeafNumber (partitionBlockCount vertices partition) *
        blockWeight SeseFixedHeaderNumber vertices partition := by
  unfold sesePartitionPhiWeight
  rw [sese_partition_atom_count]
  apply congrArg (fun value => ReturnLeafNumber (partitionBlockCount vertices partition) * value)
  exact weighted_product_relabel (seseProperPartitionAtomListing vertices partition)
    (partitionRootListing vertices partition) (seseProperPartitionRootLabels partition)
    (fun q => SeseFixedHeaderNumber (sesePartitionFiberListing vertices partition q.val).elements.length)
    (fun root => SeseFixedHeaderNumber (partitionFiberListing vertices partition root).elements.length)
    (fun q => congrArg SeseFixedHeaderNumber (sese_partition_root_fiber_size vertices partition q))

theorem sese_block_phi_original_weighted_convolution (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨seseFixedHeaderBlockListing vertices h⟩ =
      ((finListing vertices.elements.length).elements.map (fun b =>
        ReturnLeafNumber b.val *
          WeightedBlockNumber SeseFixedHeaderNumber (vertices.elements.length - 1) b.val)).sum := by
  classical
  let tag : PointedPartition V h → Fin vertices.elements.length := fun partition =>
    ⟨partitionBlockCount vertices partition, by
      have bound := cone_layer_roots_bounded vertices
        ⟨partition, fun root => starRootedCone (partitionFiberRoot partition root)⟩
      have positive := finite_listing_positive vertices h
      change partitionBlockCount vertices partition ≤ vertices.elements.length - 1 at bound
      omega⟩
  rw [sese_block_phi_original_partition_product_sum]
  have coordinates := congrArg List.sum (List.map_congr_left
    (l := (pointedPartitionListing vertices h).elements)
    (fun partition _ => (sese_partition_phi_weight_coordinates vertices partition).trans (Nat.mul_comm _ _)))
  refine coordinates.trans ((weighted_tag_grouping_nat (pointedPartitionListing vertices h).elements
    (finListing vertices.elements.length) tag (blockWeight SeseFixedHeaderNumber vertices)
    (fun b => ReturnLeafNumber b.val)).trans ?_)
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
  change blockWeightNumber SeseFixedHeaderNumber vertices h b.val * ReturnLeafNumber b.val = _
  rw [block_weight_number_by_size]
  exact Nat.mul_comm _ _

theorem sese_block_phi_fixed_header_convolution (n : Nat) :
    SeseFixedHeaderNumber (n + 1) =
      ((List.finRange (n + 1)).map (fun b =>
        ReturnLeafNumber b.val * BlockTable SeseBlockNumber n b.val)).sum := by
  have counted := sese_block_phi_original_weighted_convolution
    (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩
  rw [fin_listing_length, Nat.add_sub_cancel] at counted
  refine counted.trans ?_
  apply congrArg List.sum
  exact List.map_congr_left (fun b _ => congrArg (fun value => ReturnLeafNumber b.val * value)
    (sese_weighted_block_table_model n b.val).symm)

theorem sese_block_phi_header_convolution (n : Nat) :
    SeseBlockNumber (n + 1) = (n + 1) *
      ((List.finRange (n + 1)).map (fun b =>
        ReturnLeafNumber b.val * BlockTable SeseBlockNumber n b.val)).sum := by
  rw [sese_block_number_header_factor, sese_block_phi_fixed_header_convolution]

theorem sese_block_phi_series_coefficient (n : Nat) :
    seseBlockSeries (n + 1) = (n + 1 : Nat) *
      exponentialSeriesCompose actualReturnLeafSeries seseBlockSeries n := by
  unfold seseBlockSeries actualReturnLeafSeries exponentialSeriesCompose
  rw [sese_block_phi_header_convolution, Int.natCast_mul, ← sum_map_nat_cast]
  apply congrArg (fun value => (n + 1 : Int) * value)
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  rw [integer_bell_nat_content, Int.natCast_mul, Int.mul_comm]

theorem sese_block_phi_original_series_identity :
    seseBlockSeries = seriesShift (exponentialSeriesCompose actualReturnLeafSeries seseBlockSeries) := by
  funext n
  cases n with
  | zero => exact sese_block_series_zero
  | succ n => exact sese_block_phi_series_coefficient n

theorem sese_block_phi_native_outer_identity :
    seseBlockSeries = seriesShift (exponentialSeriesCompose returnCoefficientCount seseBlockSeries) := by
  have outer : actualReturnLeafSeries = returnCoefficientCount :=
    funext actual_return_number_coefficient_solution
  rw [← outer]
  exact sese_block_phi_original_series_identity

end ReducibleFlow.Formal

