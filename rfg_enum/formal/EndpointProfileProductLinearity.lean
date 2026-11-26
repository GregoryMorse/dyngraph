module
public import EndpointMixedPlacementReduction

@[expose] public section

/-! Exact signed CI/GGF product linearity and twice-pointing law used
in the actual endpoint correction. Every complete cycle-vector term kept. -/
namespace ReducibleFlow.Formal

theorem endpoint_ci_product_add_left (first second right : NumericCycleProfile → Int) (profile : NumericCycleProfile) :
    endpointCiProfileProduct (fun p => first p + second p) right profile =
      endpointCiProfileProduct first right profile + endpointCiProfileProduct second right profile := by
  unfold endpointCiProfileProduct
  simp only [Int.add_mul]
  exact endpoint_selection_sum_add _ _ _

theorem endpoint_ci_product_add_right (left first second : NumericCycleProfile → Int) (profile : NumericCycleProfile) :
    endpointCiProfileProduct left (fun p => first p + second p) profile =
      endpointCiProfileProduct left first profile + endpointCiProfileProduct left second profile := by
  unfold endpointCiProfileProduct
  simp only [Int.mul_add]
  exact endpoint_selection_sum_add _ _ _

theorem endpoint_ci_product_neg_left (left right : NumericCycleProfile → Int) (profile : NumericCycleProfile) :
    endpointCiProfileProduct (fun p => -left p) right profile = -endpointCiProfileProduct left right profile := by
  unfold endpointCiProfileProduct endpointProfileSelectionSum
  simp only [Int.neg_mul, Int.mul_neg]
  exact sum_map_neg_integer _ _

theorem endpoint_ci_product_neg_right (left right : NumericCycleProfile → Int) (profile : NumericCycleProfile) :
    endpointCiProfileProduct left (fun p => -right p) profile = -endpointCiProfileProduct left right profile := by
  unfold endpointCiProfileProduct endpointProfileSelectionSum
  simp only [Int.mul_neg]
  exact sum_map_neg_integer _ _

theorem endpoint_ggf_product_neg_left (left right : NumericCycleProfile → Int) (profile : NumericCycleProfile) :
    endpointGgfProfileProduct (fun p => -left p) right profile = -endpointGgfProfileProduct left right profile := by
  unfold endpointGgfProfileProduct endpointGgfPairWeight endpointProfileSelectionSum
  simp only [Int.neg_mul, Int.mul_neg]
  exact sum_map_neg_integer _ _

theorem endpoint_ggf_product_neg_right (left right : NumericCycleProfile → Int) (profile : NumericCycleProfile) :
    endpointGgfProfileProduct left (fun p => -right p) profile = -endpointGgfProfileProduct left right profile := by
  unfold endpointGgfProfileProduct endpointGgfPairWeight endpointProfileSelectionSum
  simp only [Int.neg_mul, Int.mul_neg]
  exact sum_map_neg_integer _ _

theorem endpoint_point_neg_content (value : NumericCycleProfile → Int) (profile : NumericCycleProfile) :
    endpointPointContent (fun p => -value p) profile = -endpointPointContent value profile := by
  unfold endpointPointContent
  exact Int.neg_mul _ _

theorem endpoint_point_twice_content (value : NumericCycleProfile → Int) (profile : NumericCycleProfile) :
    endpointPointContent (endpointPointContent value) profile = endpointDistinctPointContent value profile + endpointPointContent value profile := by
  unfold endpointPointContent endpointDistinctPointContent
  rw [endpoint_distinct_point_integer_factor]
  simp only [Int.mul_sub, Int.mul_one, ← Int.mul_assoc]
  omega

theorem endpoint_two_negative_ggf_factors (value graph : NumericCycleProfile → Int) :
    endpointGgfProfileProduct (fun p => -value p) (endpointGgfProfileProduct (fun p => -value p) graph) =
      endpointGgfProfileProduct value (endpointGgfProfileProduct value graph) := by
  have inside : endpointGgfProfileProduct (fun p => -value p) graph = fun p => -endpointGgfProfileProduct value graph p :=
    funext (endpoint_ggf_product_neg_left value graph)
  rw [inside]
  funext profile
  rw [endpoint_ggf_product_neg_left, endpoint_ggf_product_neg_right, Int.neg_neg]

end ReducibleFlow.Formal

