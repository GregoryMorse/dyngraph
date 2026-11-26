module
public import DegreeEndpointOrdinaryFormula

@[expose] public section

/-! Literal _init_finally_v D/E/xE slice and nested GGF operands. The
actual graph producer/inverse/ASSIGNMENT shift is connected at every key. -/
namespace ReducibleFlow.Formal

def pythonDegreeEndpointShiftSource (loops : Bool) (bound : Nat) : List GgfWordTable :=
  (shiftCiSourceLevels (pythonDigraphInverseSource loops bound) 1).take (bound + 1)

def pythonDegreeEndpointInnerSource (loops : Bool) (bound : Nat) : List GgfWordTable :=
  ggfSourceMultiply (pythonDegreeEndpointShiftSource loops bound) (pythonDegreeEndpointShiftSource loops bound)

def pythonDegreeEndpointBigSource (loops : Bool) (bound : Nat) : List GgfWordTable :=
  ggfSourceMultiply (pythonGraphCiSource loops bound) (pythonDegreeEndpointInnerSource loops bound)

theorem python_degree_endpoint_actual_shift_length (loops : Bool) (bound : Nat) :
    (pythonDegreeEndpointShiftSource loops bound).length = bound + 1 := by
  rw [pythonDegreeEndpointShiftSource, List.length_take, shift_ci_source_levels_length,
    python_digraph_inverse_source_length, Nat.min_eq_left (by omega)]

theorem python_degree_endpoint_actual_shift_all_keys (loops : Bool) (bound row : Nat)
    (bounded : row ≤ bound) (key : List Nat) :
    weightedTableLookup ((pythonDegreeEndpointShiftSource loops bound).getD row []) key =
      weightedTableLookup ((shiftCiActualSignedInverseSlice loops bound 1).getD row []) key := by
  unfold pythonDegreeEndpointShiftSource
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : row < bound + 1)]
  change weightedTableLookup ((shiftCiSourceLevels (pythonDigraphInverseSource loops bound) 1).getD row []) key =
    weightedTableLookup ((shiftCiActualSignedInverseSlice loops bound 1).getD row []) key
  rw [shift_ci_actual_signed_inverse_slice_read loops bound 1 row (by omega)]
  cases row with
  | zero => rfl
  | succ row =>
    let reference := strongPrimitiveSourceInput loops bound
    have actualBound : row < (pythonDigraphInverseSource loops bound).length := by
      rw [python_digraph_inverse_source_length]; omega
    have referenceBound : row < reference.length := by
      unfold reference strongPrimitiveSourceInput
      rw [ggf_source_inverse_length, ggf_profile_levels_length]; omega
    have referenceCanonical : ∀ entry, entry ∈ reference.getD row [] → sortedMassList entry.fst = entry.fst :=
      ggf_inverse_source_output_canonical _ _ referenceBound
    have same : ∀ word, weightedTableLookup ((pythonDigraphInverseSource loops bound).getD row []) word =
        weightedTableLookup (reference.getD row []) word := by
      intro word
      rw [← ggf_dictionary_lookup_model _ word (python_digraph_inverse_source_unique loops bound row (by omega)),
        ← ggf_dictionary_lookup_model (reference.getD row []) word (ggf_source_inverse_output_unique _ row referenceBound)]
      exact python_digraph_inverse_whole_native_getter loops bound row (by omega) word
    change weightedTableLookup ((shiftCiSourceLevels (pythonDigraphInverseSource loops bound) 1).getD (row + 1) []) key =
      weightedTableLookup ((shiftCiSourceLevels reference 1).getD (row + 1) []) key
    rw [shift_ci_source_written_row _ _ row actualBound,
      shift_ci_actual_assignment_row_complete _ _ _
        (python_digraph_inverse_source_unique loops bound row (by omega))
        (ggf_inverse_source_output_canonical _ row actualBound),
      shift_ci_source_written_row reference 1 row referenceBound,
      shift_ci_actual_assignment_row_complete (row + 1) 1 (reference.getD row []) (ggf_source_inverse_output_unique _ row referenceBound) referenceCanonical]
    exact shift_ci_steps_lookup_complete_model _ _ _ _ same key

theorem python_degree_endpoint_actual_shift_whole_models (loops : Bool) (bound : Nat) :
    EndpointNativeTableModels bound (pythonDegreeEndpointShiftSource loops bound)
      (fixedRootShiftedContent (endpointSignedSetContent loops)) := by
  refine ⟨python_degree_endpoint_actual_shift_length loops bound, ?_⟩
  intro row bounded key
  exact (python_degree_endpoint_actual_shift_all_keys loops bound row bounded key).trans
    ((shift_ci_actual_inverse_fixed_root_slice_models loops bound).2 row bounded key)

theorem python_degree_endpoint_actual_inner_whole_models (loops : Bool) (bound : Nat) :
    EndpointNativeTableModels bound (pythonDegreeEndpointInnerSource loops bound)
      (endpointGgfProfileProduct (fixedRootShiftedContent (endpointSignedSetContent loops))
        (fixedRootShiftedContent (endpointSignedSetContent loops))) :=
  endpoint_native_ggf_product_models bound _ _ _ _
    (fixed_root_shifted_content_inventory_invariant _ (endpoint_signed_set_content_inventory_invariant loops))
    (fixed_root_shifted_content_inventory_invariant _ (endpoint_signed_set_content_inventory_invariant loops))
    (python_degree_endpoint_actual_shift_whole_models loops bound) (python_degree_endpoint_actual_shift_whole_models loops bound)

theorem python_degree_endpoint_actual_big_whole_models (loops : Bool) (bound : Nat) :
    EndpointNativeTableModels bound (pythonDegreeEndpointBigSource loops bound) (degreeEndpointActualBigContent loops) :=
  endpoint_native_ggf_product_models bound _ _ _ _ (endpoint_graph_content_inventory_invariant loops)
    (endpoint_ggf_profile_product_inventory_invariant _ _
      (fixed_root_shifted_content_inventory_invariant _ (endpoint_signed_set_content_inventory_invariant loops))
      (fixed_root_shifted_content_inventory_invariant _ (endpoint_signed_set_content_inventory_invariant loops)))
    (python_doubly_pointed_D_whole_models loops bound) (python_degree_endpoint_actual_inner_whole_models loops bound)

theorem python_degree_endpoint_actual_big_ordinary_models (loops : Bool) (bound : Nat) :
    RationalPolynomialModels bound (unlabeledOgfSource (pythonDegreeEndpointBigSource loops bound))
      (endpointOrdinaryContentTrace (degreeEndpointActualBigContent loops)) :=
  endpoint_native_whole_ordinary_models bound _ _ (python_degree_endpoint_actual_big_whole_models loops bound)

end ReducibleFlow.Formal

