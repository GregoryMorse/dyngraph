module
public import EndpointGgfProfileAssociativity

@[expose] public section

/-! Actual inverse reduction of the mixed endpoint placements. Every GGF
association/unit premise comes from proved entire graph/count interfaces. -/
namespace ReducibleFlow.Formal

theorem endpoint_signed_point_ggf_graph_unit (loops : Bool) :
    endpointGgfProfileProduct (endpointPointContent (endpointSignedSetContent loops))
      (endpointGgfProfileProduct (endpointSignedSetContent loops) (endpointGraphContent loops)) =
      endpointPointContent (endpointSignedSetContent loops) := by
  have unit : endpointGgfProfileProduct (endpointSignedSetContent loops) (endpointGraphContent loops) = endpointProfileUnit :=
    funext (endpoint_ggf_signed_graph_whole_inverse loops)
  rw [unit]
  funext profile
  exact endpoint_ggf_whole_profile_right_unit _
    (endpoint_point_content_inventory_invariant _ (endpoint_signed_set_content_inventory_invariant loops)) profile

theorem endpoint_signed_ggf_point_graph_reduction (loops : Bool) :
    endpointGgfProfileProduct (endpointSignedSetContent loops)
      (endpointGgfProfileProduct (endpointPointContent (endpointSignedSetContent loops)) (endpointGraphContent loops)) =
      endpointPointContent (endpointSignedSetContent loops) := by
  have left := endpoint_signed_set_content_inventory_invariant loops
  have point := endpoint_point_content_inventory_invariant _ left
  have graph := endpoint_graph_content_inventory_invariant loops
  have first : endpointGgfProfileProduct (endpointSignedSetContent loops)
      (endpointGgfProfileProduct (endpointPointContent (endpointSignedSetContent loops)) (endpointGraphContent loops)) =
      endpointGgfProfileProduct (endpointPointContent (endpointSignedSetContent loops))
        (endpointGgfProfileProduct (endpointSignedSetContent loops) (endpointGraphContent loops)) := by
    funext profile
    have before := endpoint_ggf_whole_profile_associativity _ _ _ left point graph profile
    have after := endpoint_ggf_whole_profile_associativity _ _ _ point left graph profile
    have commutes : endpointGgfProfileProduct (endpointSignedSetContent loops) (endpointPointContent (endpointSignedSetContent loops)) =
        endpointGgfProfileProduct (endpointPointContent (endpointSignedSetContent loops)) (endpointSignedSetContent loops) :=
      funext (endpoint_ggf_profile_product_commutative _ _ left point)
    rw [commutes] at before
    exact before.symm.trans after
  exact first.trans (endpoint_signed_point_ggf_graph_unit loops)

theorem endpoint_signed_ggf_signed_graph_reduction (loops : Bool) :
    endpointGgfProfileProduct (endpointSignedSetContent loops)
      (endpointGgfProfileProduct (endpointSignedSetContent loops) (endpointGraphContent loops)) = endpointSignedSetContent loops := by
  have unit : endpointGgfProfileProduct (endpointSignedSetContent loops) (endpointGraphContent loops) = endpointProfileUnit :=
    funext (endpoint_ggf_signed_graph_whole_inverse loops)
  rw [unit]
  funext profile
  exact endpoint_ggf_whole_profile_right_unit _ (endpoint_signed_set_content_inventory_invariant loops) profile

theorem endpoint_whole_four_placement_inverse_reduction (loops : Bool) (profile : NumericCycleProfile) :
    endpointFourRegionProfileSelectionSum loops profile =
      endpointCiProfileProduct (endpointPositiveSetContent loops)
        (endpointGgfProfileProduct (endpointPointContent (endpointSignedSetContent loops))
          (endpointGgfProfileProduct (endpointPointContent (endpointSignedSetContent loops)) (endpointGraphContent loops))) profile +
      (2 * endpointCiProfileProduct (endpointPointContent (endpointPositiveSetContent loops))
        (endpointPointContent (endpointSignedSetContent loops)) profile +
      endpointCiProfileProduct (endpointDistinctPointContent (endpointPositiveSetContent loops))
        (endpointSignedSetContent loops) profile) := by
  rw [endpoint_whole_four_placement_composition, endpoint_signed_point_ggf_graph_unit,
    endpoint_signed_ggf_point_graph_reduction, endpoint_signed_ggf_signed_graph_reduction]
  omega

end ReducibleFlow.Formal

