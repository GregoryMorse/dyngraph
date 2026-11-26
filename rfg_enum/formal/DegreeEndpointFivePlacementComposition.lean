module
public import DegreeEndpointCycleProfileCounts

@[expose] public section

/-! Whole original degree-zero endpoint count in its genuine FIVE
CI/GGF placements. Fixed-root content removes one unit; ordered distinct
content removes two, while coincidence retains exactly ONE physical atom. -/
namespace ReducibleFlow.Formal

noncomputable def fixedTwoRootShiftedContent (value : NumericCycleProfile → Int)
    (profile : NumericCycleProfile) : Int :=
  (profile.multiplicity 1 * (profile.multiplicity 1 - 1) : Nat) *
    value (numericCycleProfileRemoveUnit (numericCycleProfileRemoveUnit profile))

theorem degree_endpoint_five_profile_weight_expansion (loops : Bool) (i a b m : NumericCycleProfile) :
    degreeEndpointFourProfileWeight loops i a b m =
      endpointFourPlacementProductWeight (endpointPositiveSetContent loops)
        (fixedRootShiftedContent (endpointSignedSetContent loops)) (fixedRootShiftedContent (endpointSignedSetContent loops))
        (endpointGraphContent loops) i a b m +
      (-endpointFourPlacementProductWeight (fixedRootShiftedContent (endpointPositiveSetContent loops))
        (fixedRootShiftedContent (endpointSignedSetContent loops)) (endpointSignedSetContent loops) (endpointGraphContent loops) i a b m +
      (-endpointFourPlacementProductWeight (fixedRootShiftedContent (endpointPositiveSetContent loops))
        (endpointSignedSetContent loops) (fixedRootShiftedContent (endpointSignedSetContent loops)) (endpointGraphContent loops) i a b m +
      (endpointFourPlacementProductWeight (fixedRootShiftedContent (endpointPositiveSetContent loops))
        (endpointSignedSetContent loops) (endpointSignedSetContent loops) (endpointGraphContent loops) i a b m +
      endpointFourPlacementProductWeight (fixedTwoRootShiftedContent (endpointPositiveSetContent loops))
        (endpointSignedSetContent loops) (endpointSignedSetContent loops) (endpointGraphContent loops) i a b m))) := by
  unfold degreeEndpointFourProfileWeight degreeEndpointProfileFreeFactor endpointFourPlacementProductWeight
    endpointPositiveSetContent endpointSignedSetContent endpointGraphContent fixedRootShiftedContent fixedTwoRootShiftedContent
  rw [ggf_source_cross_comm (unrestrictedCycleProfileWord m) (unrestrictedCycleProfileWord b)]
  simp only [Int.natCast_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem degree_endpoint_three_selection_sum_neg (profile : NumericCycleProfile)
    (weight : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int) :
    endpointThreeProfileSelectionSum profile (fun i a b m => -weight i a b m) =
      -endpointThreeProfileSelectionSum profile weight := by
  unfold endpointThreeProfileSelectionSum endpointTwoProfileSelectionSum endpointProfileSelectionSum
  simp only [Int.mul_neg, sum_map_neg_integer]

noncomputable def degreeEndpointFivePlacementContent (loops : Bool) (profile : NumericCycleProfile) : Int :=
  endpointCiProfileProduct (endpointPositiveSetContent loops)
    (endpointGgfProfileProduct (fixedRootShiftedContent (endpointSignedSetContent loops))
      (endpointGgfProfileProduct (fixedRootShiftedContent (endpointSignedSetContent loops)) (endpointGraphContent loops))) profile +
  (-endpointCiProfileProduct (fixedRootShiftedContent (endpointPositiveSetContent loops))
    (endpointGgfProfileProduct (fixedRootShiftedContent (endpointSignedSetContent loops))
      (endpointGgfProfileProduct (endpointSignedSetContent loops) (endpointGraphContent loops))) profile +
  (-endpointCiProfileProduct (fixedRootShiftedContent (endpointPositiveSetContent loops))
    (endpointGgfProfileProduct (endpointSignedSetContent loops)
      (endpointGgfProfileProduct (fixedRootShiftedContent (endpointSignedSetContent loops)) (endpointGraphContent loops))) profile +
  (endpointCiProfileProduct (fixedRootShiftedContent (endpointPositiveSetContent loops))
    (endpointGgfProfileProduct (endpointSignedSetContent loops)
      (endpointGgfProfileProduct (endpointSignedSetContent loops) (endpointGraphContent loops))) profile +
  endpointCiProfileProduct (fixedTwoRootShiftedContent (endpointPositiveSetContent loops))
    (endpointGgfProfileProduct (endpointSignedSetContent loops)
      (endpointGgfProfileProduct (endpointSignedSetContent loops) (endpointGraphContent loops))) profile)))

theorem degree_endpoint_whole_five_placement_composition (loops : Bool) (profile : NumericCycleProfile) :
    degreeEndpointFourRegionProfileSelectionSum loops profile = degreeEndpointFivePlacementContent loops profile := by
  change endpointThreeProfileSelectionSum profile (degreeEndpointFourProfileWeight loops) = _
  have expanded : endpointThreeProfileSelectionSum profile (degreeEndpointFourProfileWeight loops) =
      endpointThreeProfileSelectionSum profile (fun i a b m =>
        endpointFourPlacementProductWeight (endpointPositiveSetContent loops)
          (fixedRootShiftedContent (endpointSignedSetContent loops)) (fixedRootShiftedContent (endpointSignedSetContent loops))
          (endpointGraphContent loops) i a b m +
        (-endpointFourPlacementProductWeight (fixedRootShiftedContent (endpointPositiveSetContent loops))
          (fixedRootShiftedContent (endpointSignedSetContent loops)) (endpointSignedSetContent loops) (endpointGraphContent loops) i a b m +
        (-endpointFourPlacementProductWeight (fixedRootShiftedContent (endpointPositiveSetContent loops))
          (endpointSignedSetContent loops) (fixedRootShiftedContent (endpointSignedSetContent loops)) (endpointGraphContent loops) i a b m +
        (endpointFourPlacementProductWeight (fixedRootShiftedContent (endpointPositiveSetContent loops))
          (endpointSignedSetContent loops) (endpointSignedSetContent loops) (endpointGraphContent loops) i a b m +
        endpointFourPlacementProductWeight (fixedTwoRootShiftedContent (endpointPositiveSetContent loops))
          (endpointSignedSetContent loops) (endpointSignedSetContent loops) (endpointGraphContent loops) i a b m)))) := by
    unfold endpointThreeProfileSelectionSum endpointTwoProfileSelectionSum
    apply endpoint_selection_sum_congr
    intro first
    apply endpoint_selection_sum_congr
    intro second
    apply endpoint_selection_sum_congr
    intro third
    exact degree_endpoint_five_profile_weight_expansion loops _ _ _ _
  refine expanded.trans ?_
  rw [endpoint_three_selection_sum_add, endpoint_three_selection_sum_add,
    endpoint_three_selection_sum_add, endpoint_three_selection_sum_add,
    degree_endpoint_three_selection_sum_neg, degree_endpoint_three_selection_sum_neg,
    endpoint_three_selection_product_composition, endpoint_three_selection_product_composition,
    endpoint_three_selection_product_composition, endpoint_three_selection_product_composition,
    endpoint_three_selection_product_composition]
  rfl

theorem degree_source_sink_whole_fixed_graph_five_placement_count {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    (finiteCardinality ⟨degreeSourceSinkPlainFixedGraphListing vertices permutation loops⟩ : Int) =
      degreeEndpointFivePlacementContent loops profile :=
  (degree_source_sink_entire_profile_count vertices permutation loops profile inventory).trans
    (degree_endpoint_whole_five_placement_composition loops profile)

theorem degree_source_sink_whole_profile_class_five_placement_count {V : Type} (vertices : FiniteListing V)
    (loops : Bool) (profile : NumericCycleProfile) (size : vertices.elements.length = numericCycleProfileWeight profile) :
    ((tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) profile.multiplicity).elements.map
      (fun permutation => (finiteCardinality ⟨degreeSourceSinkPlainFixedGraphListing vertices permutation.val loops⟩ : Int))).sum =
      (arithmeticCycleClassWeight profile : Int) * degreeEndpointFivePlacementContent loops profile := by
  rw [degree_source_sink_entire_permutation_profile_class_count vertices loops profile size]
  unfold degreeEndpointFourRegionProfileCell
  rw [degree_endpoint_whole_five_placement_composition]

end ReducibleFlow.Formal

