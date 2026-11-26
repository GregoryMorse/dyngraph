module
public import EndpointCiGgfProfileModels
public import GgfInverseCoefficientIsolation

@[expose] public section

/-! Whole profile-selection CI/GGF products: exact linearity and proved
input inventory invariance, linked directly to actual source coefficients. -/
namespace ReducibleFlow.Formal

noncomputable def endpointCiProfileProduct (left right : NumericCycleProfile → Int) (profile : NumericCycleProfile) : Int :=
  endpointProfileSelectionSum profile (fun first second => left first * right second)

noncomputable def endpointGgfProfileProduct (left right : NumericCycleProfile → Int) (profile : NumericCycleProfile) : Int :=
  endpointProfileSelectionSum profile (endpointGgfPairWeight left right)

theorem endpoint_selection_sum_congr (profile : NumericCycleProfile)
    (first second : NumericCycleProfile → NumericCycleProfile → Int)
    (same : ∀ vector : NumericCycleSelectionVector profile,
      first (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector) =
        second (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector)) :
    endpointProfileSelectionSum profile first = endpointProfileSelectionSum profile second :=
  congrArg List.sum (List.map_congr_left (fun vector _ => congrArg
    (fun n : Int => (numericCycleSelectionBinomial profile vector : Int) * n) (same vector)))

theorem endpoint_selection_sum_add (profile : NumericCycleProfile)
    (first second : NumericCycleProfile → NumericCycleProfile → Int) :
    endpointProfileSelectionSum profile (fun a b => first a b + second a b) =
      endpointProfileSelectionSum profile first + endpointProfileSelectionSum profile second := by
  unfold endpointProfileSelectionSum
  simp only [Int.mul_add]
  exact sum_map_add_integer _ _ _

theorem endpoint_selection_sum_mul_left (profile : NumericCycleProfile) (constant : Int)
    (weight : NumericCycleProfile → NumericCycleProfile → Int) :
    endpointProfileSelectionSum profile (fun a b => constant * weight a b) =
      constant * endpointProfileSelectionSum profile weight := by
  unfold endpointProfileSelectionSum
  simp only [Int.mul_left_comm (numericCycleSelectionBinomial profile _) constant]
  exact sum_map_mul_left_integer _ _ _

theorem endpoint_ci_profile_product_inventory_invariant (left right : NumericCycleProfile → Int)
    (leftInvariant : ∀ a b, a.multiplicity = b.multiplicity → left a = left b)
    (rightInvariant : ∀ a b, a.multiplicity = b.multiplicity → right a = right b)
    (first second : NumericCycleProfile) (same : first.multiplicity = second.multiplicity) :
    endpointCiProfileProduct left right first = endpointCiProfileProduct left right second := by
  have invariant : ∀ a b c d, a.multiplicity = b.multiplicity → c.multiplicity = d.multiplicity →
      left a * right c = left b * right d := by
    intro a b c d ab cd
    rw [leftInvariant a b ab, rightInvariant c d cd]
  exact endpoint_profile_selection_sum_compare first second same _ _ invariant invariant invariant

theorem endpoint_ggf_profile_product_inventory_invariant (left right : NumericCycleProfile → Int)
    (leftInvariant : ∀ a b, a.multiplicity = b.multiplicity → left a = left b)
    (rightInvariant : ∀ a b, a.multiplicity = b.multiplicity → right a = right b)
    (first second : NumericCycleProfile) (same : first.multiplicity = second.multiplicity) :
    endpointGgfProfileProduct left right first = endpointGgfProfileProduct left right second := by
  have invariant : ∀ a b c d, a.multiplicity = b.multiplicity → c.multiplicity = d.multiplicity →
      endpointGgfPairWeight left right a c = endpointGgfPairWeight left right b d :=
    fun a b c d ab cd => endpoint_ggf_pair_inventory_invariant left right leftInvariant rightInvariant a c b d ab cd
  exact endpoint_profile_selection_sum_compare first second same _ _ invariant invariant invariant

theorem endpoint_selected_remainder_sum_inventory (profile : NumericCycleProfile) (vector : NumericCycleSelectionVector profile) :
    (numericCycleProfileSum (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector)).multiplicity =
      profile.multiplicity := funext (numeric_selection_profile_multiplicity_split profile vector)

theorem endpoint_selected_remainder_full_word (profile : NumericCycleProfile) (vector : NumericCycleSelectionVector profile) :
    unrestrictedCycleProfileWord
      (numericCycleProfileSum (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector)) =
      unrestrictedCycleProfileWord profile :=
  ggf_profile_word_inventory_equal _ _ (endpoint_selected_remainder_sum_inventory profile vector)

end ReducibleFlow.Formal

