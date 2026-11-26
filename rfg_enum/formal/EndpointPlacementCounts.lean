module
public import EndpointPlacementCoordinates

@[expose] public section

/-! ENTIRE four-placement counts and weighted regrouping. The isolated pair
is ordered and DISTINCT, giving exactly c*(c-1), including c=0 and c=1. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def endpointRegionFixedCount (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) : Nat :=
  PermutationOrbitInventory (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected) 1

theorem endpoint_region_fixed_point_whole_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) :
    finiteCardinality ⟨endpointRegionFixedPointListing vertices permutation selected⟩ =
      endpointRegionFixedCount vertices permutation selected := by
  let labels := endpointRegionFixedPointLabels permutation selected
  have moved := cardinality_bijection ⟨endpointRegionFixedPointListing vertices permutation selected⟩
    ⟨permutationFixedPointListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact moved.trans ((cardinality_from_listing _ _).trans
    (permutation_fixed_point_inventory (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected)))

noncomputable def endpointFrameMarkMultiplicity (vertices : FiniteListing V) (permutation : LabelIso V V)
    (frame : EndpointUnmarkedFrame permutation) : Nat :=
  let a := endpointRegionFixedCount vertices permutation frame.sourceOnly
  let b := endpointRegionFixedCount vertices permutation frame.sinkOnly
  let c := endpointRegionFixedCount vertices permutation frame.isolated
  a * b + (a * c + (c * b + c * (c - 1)))

theorem endpoint_region_marks_whole_four_placement_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (frame : EndpointUnmarkedFrame permutation) :
    finiteCardinality ⟨endpointRegionMarksListing vertices permutation frame⟩ =
      endpointFrameMarkMultiplicity vertices permutation frame := by
  let labels := endpointPlacementLabels permutation frame
  have moved := cardinality_bijection ⟨endpointRegionMarksListing vertices permutation frame⟩
    ⟨endpointPlacementDataListing vertices permutation frame⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  let a := endpointRegionFixedPointListing vertices permutation frame.sourceOnly
  let b := endpointRegionFixedPointListing vertices permutation frame.sinkOnly
  let c := endpointRegionFixedPointListing vertices permutation frame.isolated
  let cc := distinctPermutationFixedPairListing (subtypeListing vertices frame.isolated.val)
    (invariantSubsetPermutation permutation frame.isolated)
  have aSize : a.elements.length = endpointRegionFixedCount vertices permutation frame.sourceOnly :=
    (cardinality_from_listing ⟨a⟩ a).symm.trans (endpoint_region_fixed_point_whole_count vertices permutation frame.sourceOnly)
  have bSize : b.elements.length = endpointRegionFixedCount vertices permutation frame.sinkOnly :=
    (cardinality_from_listing ⟨b⟩ b).symm.trans (endpoint_region_fixed_point_whole_count vertices permutation frame.sinkOnly)
  have cSize : c.elements.length = endpointRegionFixedCount vertices permutation frame.isolated :=
    (cardinality_from_listing ⟨c⟩ c).symm.trans (endpoint_region_fixed_point_whole_count vertices permutation frame.isolated)
  have ccSize : cc.elements.length = endpointRegionFixedCount vertices permutation frame.isolated *
      (endpointRegionFixedCount vertices permutation frame.isolated - 1) :=
    (cardinality_from_listing ⟨cc⟩ cc).symm.trans
      (distinct_permutation_fixed_pair_whole_count (subtypeListing vertices frame.isolated.val)
        (invariantSubsetPermutation permutation frame.isolated))
  refine moved.trans ((cardinality_from_listing _ (endpointPlacementDataListing vertices permutation frame)).trans ?_)
  change ((sumListing (productListing a b) (sumListing (productListing a c) (sumListing (productListing c b) cc))).elements.length) = _
  simp only [sumListing, List.length_append, List.length_map, productListing, listProduct_length]
  rw [aSize, bSize, cSize, ccSize]
  rfl

theorem endpoint_entire_four_placement_weighted_reindex (vertices : FiniteListing V) (permutation : LabelIso V V)
    (frame : EndpointUnmarkedFrame permutation) (weight : EndpointPlacementData frame → Int) :
    ((endpointRegionMarksListing vertices permutation frame).elements.map (fun marks => weight (endpointMarksSplit marks))).sum =
      ((productListing (endpointRegionFixedPointListing vertices permutation frame.sourceOnly)
        (endpointRegionFixedPointListing vertices permutation frame.sinkOnly)).elements.map (fun data => weight (.inl data))).sum +
      (((productListing (endpointRegionFixedPointListing vertices permutation frame.sourceOnly)
        (endpointRegionFixedPointListing vertices permutation frame.isolated)).elements.map (fun data => weight (.inr (.inl data)))).sum +
      (((productListing (endpointRegionFixedPointListing vertices permutation frame.isolated)
        (endpointRegionFixedPointListing vertices permutation frame.sinkOnly)).elements.map (fun data => weight (.inr (.inr (.inl data))))).sum +
      ((distinctPermutationFixedPairListing (subtypeListing vertices frame.isolated.val)
        (invariantSubsetPermutation permutation frame.isolated)).elements.map (fun data => weight (.inr (.inr (.inr data))))).sum)) := by
  have moved := weighted_sum_relabel_integer (endpointRegionMarksListing vertices permutation frame)
    (endpointPlacementDataListing vertices permutation frame) (endpointPlacementLabels permutation frame)
    (fun marks => weight (endpointMarksSplit marks)) weight (fun _ => rfl)
  exact moved.trans (by simp only [endpointPlacementDataListing, sumListing, List.map_append, List.sum_append, List.map_map]; rfl)

theorem endpoint_whole_distinct_pair_four_placement_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) :
    (finiteCardinality ⟨doublePointedEndpointFixedGraphListing vertices permutation loops⟩ : Int) =
      ((endpointUnmarkedFrameListing vertices permutation).elements.map (fun frame =>
        endpointUnmarkedFrameIndependentCount vertices permutation loops frame *
          (endpointFrameMarkMultiplicity vertices permutation frame : Int))).sum := by
  have whole := endpoint_whole_distinct_pair_unmarked_frame_count vertices permutation loops
  exact whole.trans (congrArg List.sum (List.map_congr_left
    (l := (endpointUnmarkedFrameListing vertices permutation).elements) (fun frame _ =>
      congrArg (fun n : Nat => endpointUnmarkedFrameIndependentCount vertices permutation loops frame * (n : Int))
        (endpoint_region_marks_whole_four_placement_count vertices permutation frame))))

end ReducibleFlow.Formal

