module
public import MarkedBlockWeights
public import FormalConeComposition
public import PartitionRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem up_cone_layer_weighted_count (vertices : FiniteListing V) (h : V) :
    upConeLayerWeight vertices h =
      ((coneLayerListing vertices h).elements.map (fun layer =>
        FocusUpRootNumber (coneLayerRootCount vertices layer))).sum := by
  have rows := weighted_sigma_sum (pointedPartitionListing vertices h) (partitionConesListing vertices)
    (fun layer : ConeLayerData V h => FocusUpRootNumber (coneLayerRootCount vertices layer))
  refine (congrArg List.sum (List.map_congr_left
    (l := (pointedPartitionListing vertices h).elements) (fun partition _ => ?_))).trans rows.symm
  change partitionLayerWeight vertices partition * FocusUpRootNumber (partitionBlockCount vertices partition) =
    ((partitionConesListing vertices partition).elements.map
      (fun _ => FocusUpRootNumber (partitionBlockCount vertices partition))).sum
  rw [sum_map_constant]
  exact congrArg (fun count => count * FocusUpRootNumber (partitionBlockCount vertices partition))
    ((partition_layer_count vertices partition).symm.trans
      (cardinality_from_listing _ (partitionConesListing vertices partition)))

theorem up_cone_layer_block_convolution (vertices : FiniteListing V) (h : V) :
    upConeLayerWeight vertices h =
      ((finListing (vertices.elements.length - 1 + 1)).elements.map (fun k =>
        finiteCardinality ⟨coneLayerBlockListing vertices h k.val⟩ * FocusUpRootNumber k.val)).sum := by
  classical
  rw [up_cone_layer_weighted_count]
  have grouped := finite_weighted_grouping (coneLayerListing vertices h).elements
    (finListing (vertices.elements.length - 1 + 1)) (coneLayerTag vertices)
    (fun k => FocusUpRootNumber k.val)
  exact grouped.trans (congrArg List.sum (List.map_congr_left (fun k _ =>
    congrArg (fun count => count * FocusUpRootNumber k.val) (cone_layer_tag_filter_count vertices k))))

noncomputable def UpConeLayerNumber (n : Nat) : Nat :=
  ((finListing (n + 1)).elements.map (fun k => ConeBlockNumber n k.val * FocusUpRootNumber k.val)).sum

theorem up_cone_layer_weight_by_size (vertices : FiniteListing V) (h : V) :
    upConeLayerWeight vertices h = UpConeLayerNumber (vertices.elements.length - 1) := by
  rw [up_cone_layer_block_convolution]
  exact congrArg List.sum (List.map_congr_left (fun k _ =>
    congrArg (fun count => count * FocusUpRootNumber k.val) (cone_layer_block_count_by_size vertices h k.val)))

theorem up_cone_layer_series_composition (n : Nat) :
    (UpConeLayerNumber n : Int) = exponentialSeriesCompose focusUpRootKernel pointedConeSeries n := by
  unfold UpConeLayerNumber exponentialSeriesCompose pointedConeSeries
  rw [← sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  rw [integer_bell_cone_blocks, Int.natCast_mul, focus_up_root_number_cast]

end ReducibleFlow.Formal

