module
public import FixedRootOrdinaryTrace
public import PythonDoublyPointedOutput

@[expose] public section

/-! Complete ordinary degree-zero count formula in the ACTUAL written
D GGF (xE GGF xE) operand order, with exact singleton/two-root corrections. -/
namespace ReducibleFlow.Formal

noncomputable def degreeEndpointActualBigContent (loops : Bool) : NumericCycleProfile → Int :=
  endpointGgfProfileProduct (endpointGraphContent loops)
    (endpointGgfProfileProduct (fixedRootShiftedContent (endpointSignedSetContent loops))
      (fixedRootShiftedContent (endpointSignedSetContent loops)))

noncomputable def degreeEndpointOrdinaryMain (loops : Bool) : RationalSeries :=
  rationalSeriesProduct (endpointOrdinaryContentTrace (endpointPositiveSetContent loops))
    (endpointOrdinaryContentTrace (degreeEndpointActualBigContent loops))

theorem degree_endpoint_actual_big_inventory_invariant (loops : Bool) (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) :
    degreeEndpointActualBigContent loops first = degreeEndpointActualBigContent loops second :=
  endpoint_ggf_profile_product_inventory_invariant _ _ (endpoint_graph_content_inventory_invariant loops)
    (endpoint_ggf_profile_product_inventory_invariant _ _
      (fixed_root_shifted_content_inventory_invariant _ (endpoint_signed_set_content_inventory_invariant loops))
      (fixed_root_shifted_content_inventory_invariant _ (endpoint_signed_set_content_inventory_invariant loops))) first second same

theorem degree_endpoint_main_whole_ordinary_product (loops : Bool) :
    endpointOrdinaryContentTrace (degreeEndpointMainShiftedContent loops) = degreeEndpointOrdinaryMain loops := by
  unfold degreeEndpointMainShiftedContent
  rw [degree_endpoint_actual_big_operand_order]
  exact endpoint_whole_ordinary_trace_ci_product _ _ (endpoint_positive_set_content_inventory_invariant loops)
    (degree_endpoint_actual_big_inventory_invariant loops)

theorem degree_endpoint_whole_ordinary_shifted_formula (loops : Bool) (n : Nat) :
    endpointOrdinaryContentTrace (degreeEndpointFivePlacementContent loops) n =
      degreeEndpointOrdinaryMain loops n + rationalSeriesShift rationalSeriesOne n -
        rationalSeriesShift (rationalSeriesShift rationalSeriesOne) n := by
  have formula : degreeEndpointFivePlacementContent loops = fun profile =>
      degreeEndpointMainShiftedContent loops profile + fixedRootShiftedContent endpointProfileUnit profile -
        fixedTwoRootShiftedContent endpointProfileUnit profile :=
    funext (degree_endpoint_whole_shifted_correction loops)
  rw [formula, endpoint_ordinary_trace_subtract, endpoint_ordinary_trace_add,
    degree_endpoint_main_whole_ordinary_product, fixed_root_unit_whole_ordinary_trace,
    fixed_two_root_unit_whole_ordinary_trace]

theorem degree_endpoint_whole_ordinary_literal_corrections (loops : Bool) (n : Nat) :
    endpointOrdinaryContentTrace (degreeEndpointFivePlacementContent loops) n =
      degreeEndpointOrdinaryMain loops n + (if n = 1 then 1 else 0) - (if n = 2 then 1 else 0) := by
  rw [degree_endpoint_whole_ordinary_shifted_formula]
  have one : rationalSeriesShift rationalSeriesOne n = if n = 1 then (1 : Rat) else 0 := by
    cases n with
    | zero => rfl
    | succ n =>
        by_cases zero : n = 0
        · subst n; rfl
        · simp only [rationalSeriesShift, rationalSeriesOne, ite_eq_right zero, ite_eq_right (by omega : n + 1 ≠ 1)]
  have two : rationalSeriesShift (rationalSeriesShift rationalSeriesOne) n = if n = 2 then (1 : Rat) else 0 := by
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
          by_cases zero : n = 0
          · subst n; rfl
          · simp only [rationalSeriesShift, rationalSeriesOne, ite_eq_right zero, ite_eq_right (by omega : n + 1 + 1 ≠ 2)]
  rw [one, two]

end ReducibleFlow.Formal

