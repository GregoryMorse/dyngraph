module
public import StrongSetSignedProductCounts
public import CiSourcePointing

@[expose] public section

/-! Whole CI pointing and ordered-DISTINCT-point product laws, retaining
literal fixed-point multiplicity and the actual source signed convention. -/
namespace ReducibleFlow.Formal

theorem endpoint_point_ci_product_law (left right : NumericCycleProfile → Int) (profile : NumericCycleProfile) :
    endpointPointContent (endpointCiProfileProduct left right) profile =
      endpointCiProfileProduct (endpointPointContent left) right profile +
        endpointCiProfileProduct left (endpointPointContent right) profile := by
  unfold endpointPointContent endpointCiProfileProduct endpointProfileSelectionSum
  rw [← sum_map_mul_right_integer, ← sum_map_add_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  have split := numeric_selection_profile_multiplicity_split profile vector 1
  rw [← split, Int.natCast_add, Int.mul_add]
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem endpoint_distinct_point_integer_factor (count : Nat) :
    (count * (count - 1) : Nat) = (count : Int) * ((count : Int) - 1) := by
  have factor := double_point_ci_source_literal_signed_factor (1 : Int) count
  simpa only [Int.one_mul] using factor

theorem endpoint_distinct_point_sum_factor (first second : Nat) :
    ((first + second) * (first + second - 1) : Nat) =
      (first * (first - 1) : Nat) + (2 : Int) * (first : Int) * (second : Int) +
        (second * (second - 1) : Nat) := by
  rw [endpoint_distinct_point_integer_factor, endpoint_distinct_point_integer_factor, endpoint_distinct_point_integer_factor]
  simp only [Int.natCast_add, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_one]
  rw [Int.mul_comm (second : Int) (first : Int), Int.mul_assoc (2 : Int)]
  omega

theorem endpoint_distinct_point_ci_product_law (left right : NumericCycleProfile → Int) (profile : NumericCycleProfile) :
    endpointDistinctPointContent (endpointCiProfileProduct left right) profile =
      endpointCiProfileProduct (endpointDistinctPointContent left) right profile +
        (2 * endpointCiProfileProduct (endpointPointContent left) (endpointPointContent right) profile +
          endpointCiProfileProduct left (endpointDistinctPointContent right) profile) := by
  unfold endpointDistinctPointContent endpointPointContent endpointCiProfileProduct
  have expanded : endpointProfileSelectionSum profile (fun a b => left a * right b) *
      (profile.multiplicity 1 * (profile.multiplicity 1 - 1) : Nat) =
      endpointProfileSelectionSum profile (fun a b =>
        left a * right b * (a.multiplicity 1 * (a.multiplicity 1 - 1) : Nat) +
        (2 * (left a * right b * (a.multiplicity 1 : Nat) * (b.multiplicity 1 : Nat)) +
          left a * right b * (b.multiplicity 1 * (b.multiplicity 1 - 1) : Nat))) := by
    unfold endpointProfileSelectionSum
    rw [← sum_map_mul_right_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro vector _
    have split := numeric_selection_profile_multiplicity_split profile vector 1
    rw [← split, endpoint_distinct_point_sum_factor]
    simp only [Int.mul_add, Int.add_assoc, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  refine expanded.trans ?_
  rw [endpoint_selection_sum_add, endpoint_selection_sum_add, endpoint_selection_sum_mul_left]
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem endpoint_point_content_inventory_invariant (value : NumericCycleProfile → Int)
    (invariant : ∀ a b, a.multiplicity = b.multiplicity → value a = value b)
    (first second : NumericCycleProfile) (same : first.multiplicity = second.multiplicity) :
    endpointPointContent value first = endpointPointContent value second := by
  unfold endpointPointContent
  rw [invariant first second same, congrFun same 1]

theorem endpoint_distinct_point_content_inventory_invariant (value : NumericCycleProfile → Int)
    (invariant : ∀ a b, a.multiplicity = b.multiplicity → value a = value b)
    (first second : NumericCycleProfile) (same : first.multiplicity = second.multiplicity) :
    endpointDistinctPointContent value first = endpointDistinctPointContent value second := by
  unfold endpointDistinctPointContent
  rw [invariant first second same, congrFun same 1]

end ReducibleFlow.Formal

