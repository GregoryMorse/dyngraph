module
public import FixedRootCiShiftLaws
public import EndpointMixedPlacementReduction

@[expose] public section

/-! EXACT original degree-zero count simplification. Full shifted CI
laws and previously proved E X D/F CI E inverses reduce all five actual
placements, retaining ONE-root and TWO-ordered-root profile corrections. -/
namespace ReducibleFlow.Formal

theorem degree_shifted_signed_ggf_graph_unit (loops : Bool) :
    endpointGgfProfileProduct (fixedRootShiftedContent (endpointSignedSetContent loops))
      (endpointGgfProfileProduct (endpointSignedSetContent loops) (endpointGraphContent loops)) =
      fixedRootShiftedContent (endpointSignedSetContent loops) := by
  have unit : endpointGgfProfileProduct (endpointSignedSetContent loops) (endpointGraphContent loops) = endpointProfileUnit :=
    funext (endpoint_ggf_signed_graph_whole_inverse loops)
  rw [unit]
  funext profile
  exact endpoint_ggf_whole_profile_right_unit _
    (fixed_root_shifted_content_inventory_invariant _ (endpoint_signed_set_content_inventory_invariant loops)) profile

theorem degree_signed_ggf_shifted_graph_reduction (loops : Bool) :
    endpointGgfProfileProduct (endpointSignedSetContent loops)
      (endpointGgfProfileProduct (fixedRootShiftedContent (endpointSignedSetContent loops)) (endpointGraphContent loops)) =
      fixedRootShiftedContent (endpointSignedSetContent loops) := by
  have left := endpoint_signed_set_content_inventory_invariant loops
  have shifted := fixed_root_shifted_content_inventory_invariant _ left
  have graph := endpoint_graph_content_inventory_invariant loops
  have first : endpointGgfProfileProduct (endpointSignedSetContent loops)
      (endpointGgfProfileProduct (fixedRootShiftedContent (endpointSignedSetContent loops)) (endpointGraphContent loops)) =
      endpointGgfProfileProduct (fixedRootShiftedContent (endpointSignedSetContent loops))
        (endpointGgfProfileProduct (endpointSignedSetContent loops) (endpointGraphContent loops)) := by
    funext profile
    have before := endpoint_ggf_whole_profile_associativity _ _ _ left shifted graph profile
    have after := endpoint_ggf_whole_profile_associativity _ _ _ shifted left graph profile
    have commutes : endpointGgfProfileProduct (endpointSignedSetContent loops) (fixedRootShiftedContent (endpointSignedSetContent loops)) =
        endpointGgfProfileProduct (fixedRootShiftedContent (endpointSignedSetContent loops)) (endpointSignedSetContent loops) :=
      funext (endpoint_ggf_profile_product_commutative _ _ left shifted)
    rw [commutes] at before
    exact before.symm.trans after
  exact first.trans (degree_shifted_signed_ggf_graph_unit loops)

noncomputable def degreeEndpointMainShiftedContent (loops : Bool) (profile : NumericCycleProfile) : Int :=
  endpointCiProfileProduct (endpointPositiveSetContent loops)
    (endpointGgfProfileProduct (fixedRootShiftedContent (endpointSignedSetContent loops))
      (endpointGgfProfileProduct (fixedRootShiftedContent (endpointSignedSetContent loops)) (endpointGraphContent loops))) profile

theorem degree_endpoint_whole_shifted_correction (loops : Bool) (profile : NumericCycleProfile) :
    degreeEndpointFivePlacementContent loops profile = degreeEndpointMainShiftedContent loops profile +
      fixedRootShiftedContent endpointProfileUnit profile - fixedTwoRootShiftedContent endpointProfileUnit profile := by
  have unit : endpointCiProfileProduct (endpointPositiveSetContent loops) (endpointSignedSetContent loops) = endpointProfileUnit :=
    funext (endpoint_ci_positive_signed_whole_inverse loops)
  unfold degreeEndpointFivePlacementContent
  rw [degree_shifted_signed_ggf_graph_unit, degree_signed_ggf_shifted_graph_reduction,
    endpoint_signed_ggf_signed_graph_reduction,
    fixed_root_ci_whole_shift_both _ _ (endpoint_positive_set_content_inventory_invariant loops)
      (endpoint_signed_set_content_inventory_invariant loops),
    fixed_root_ci_whole_shift_left _ _ (endpoint_positive_set_content_inventory_invariant loops)
      (endpoint_signed_set_content_inventory_invariant loops),
    fixed_two_root_ci_whole_shift_left _ _ (endpoint_positive_set_content_inventory_invariant loops)
      (endpoint_signed_set_content_inventory_invariant loops), unit]
  change degreeEndpointMainShiftedContent loops profile +
    (-fixedTwoRootShiftedContent endpointProfileUnit profile +
    (-fixedTwoRootShiftedContent endpointProfileUnit profile +
    (fixedRootShiftedContent endpointProfileUnit profile + fixedTwoRootShiftedContent endpointProfileUnit profile))) = _
  omega

theorem degree_endpoint_actual_big_operand_order (loops : Bool) :
    endpointGgfProfileProduct (fixedRootShiftedContent (endpointSignedSetContent loops))
      (endpointGgfProfileProduct (fixedRootShiftedContent (endpointSignedSetContent loops)) (endpointGraphContent loops)) =
      endpointGgfProfileProduct (endpointGraphContent loops)
        (endpointGgfProfileProduct (fixedRootShiftedContent (endpointSignedSetContent loops))
          (fixedRootShiftedContent (endpointSignedSetContent loops))) := by
  let shifted := fixedRootShiftedContent (endpointSignedSetContent loops)
  have shiftedInv := fixed_root_shifted_content_inventory_invariant _ (endpoint_signed_set_content_inventory_invariant loops)
  funext profile
  have associated := endpoint_ggf_whole_profile_associativity shifted shifted (endpointGraphContent loops)
    shiftedInv shiftedInv (endpoint_graph_content_inventory_invariant loops) profile
  exact associated.symm.trans (endpoint_ggf_profile_product_commutative (endpointGgfProfileProduct shifted shifted)
    (endpointGraphContent loops) (endpoint_ggf_profile_product_inventory_invariant shifted shifted shiftedInv shiftedInv)
    (endpoint_graph_content_inventory_invariant loops) profile)

theorem degree_source_sink_whole_fixed_graph_shifted_formula {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    (finiteCardinality ⟨degreeSourceSinkPlainFixedGraphListing vertices permutation loops⟩ : Int) =
      degreeEndpointMainShiftedContent loops profile + fixedRootShiftedContent endpointProfileUnit profile -
        fixedTwoRootShiftedContent endpointProfileUnit profile :=
  (degree_source_sink_whole_fixed_graph_five_placement_count vertices permutation loops profile inventory).trans
    (degree_endpoint_whole_shifted_correction loops profile)

theorem degree_source_sink_whole_profile_class_shifted_formula {V : Type} (vertices : FiniteListing V)
    (loops : Bool) (profile : NumericCycleProfile) (size : vertices.elements.length = numericCycleProfileWeight profile) :
    ((tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) profile.multiplicity).elements.map
      (fun permutation => (finiteCardinality ⟨degreeSourceSinkPlainFixedGraphListing vertices permutation.val loops⟩ : Int))).sum =
      (arithmeticCycleClassWeight profile : Int) *
        (degreeEndpointMainShiftedContent loops profile + fixedRootShiftedContent endpointProfileUnit profile -
          fixedTwoRootShiftedContent endpointProfileUnit profile) := by
  rw [degree_source_sink_whole_profile_class_five_placement_count vertices loops profile size,
    degree_endpoint_whole_shifted_correction]

end ReducibleFlow.Formal

