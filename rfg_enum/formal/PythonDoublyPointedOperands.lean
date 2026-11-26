module
public import EndpointNativeTableModels
public import PythonDigraphAlgebra

@[expose] public section

/-! ACTUAL D/E/S producers, Point(S), DPt, PtE and right-nested GGF operands
of _doubly_pointed, at every bound and every signed dictionary key. -/
namespace ReducibleFlow.Formal

def pythonDoublyPointedPtSource (loops : Bool) (bound : Nat) : List GgfWordTable :=
  pointCiSource (pythonDigraphStrongSource loops bound)

def pythonDoublyPointedDPtSource (loops : Bool) (bound : Nat) : List GgfWordTable :=
  doublePointCiSource (pythonDigraphStrongSource loops bound)

def pythonDoublyPointedPtESource (loops : Bool) (bound : Nat) : List GgfWordTable :=
  ciSourceMultiply (pythonDoublyPointedPtSource loops bound) (pythonDigraphInverseSource loops bound)

def pythonDoublyPointedInnerSource (loops : Bool) (bound : Nat) : List GgfWordTable :=
  ggfSourceMultiply (pythonDoublyPointedPtESource loops bound) (pythonGraphCiSource loops bound)

def pythonDoublyPointedBigSource (loops : Bool) (bound : Nat) : List GgfWordTable :=
  ggfSourceMultiply (pythonDoublyPointedPtESource loops bound) (pythonDoublyPointedInnerSource loops bound)

def pythonDoublyPointedPtPtSource (loops : Bool) (bound : Nat) : List GgfWordTable :=
  ciSourceMultiply (pythonDoublyPointedPtSource loops bound) (pythonDoublyPointedPtSource loops bound)

noncomputable def endpointPairedPtEContent (loops : Bool) : NumericCycleProfile → Int :=
  endpointCiProfileProduct (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int)))
    (endpointSignedSetContent loops)

noncomputable def endpointPairedBigContent (loops : Bool) : NumericCycleProfile → Int :=
  endpointGgfProfileProduct (endpointPairedPtEContent loops)
    (endpointGgfProfileProduct (endpointPairedPtEContent loops) (endpointGraphContent loops))

theorem python_doubly_pointed_D_whole_models (loops : Bool) (bound : Nat) :
    EndpointNativeTableModels bound (pythonGraphCiSource loops bound) (endpointGraphContent loops) := by
  refine ⟨python_graph_ci_source_length loops bound, ?_⟩
  intro row bounded key
  rw [← ggf_dictionary_lookup_model _ key (python_graph_ci_source_output_unique loops bound row (by omega)),
    python_graph_ci_source_every_native_input_getter loops bound row (by omega) key,
    ggf_profile_levels_getter _ _ row (by omega), endpoint_graph_content_class_series]

theorem python_doubly_pointed_E_whole_models (loops : Bool) (bound : Nat) :
    EndpointNativeTableModels bound (pythonDigraphInverseSource loops bound) (endpointSignedSetContent loops) := by
  refine ⟨python_digraph_inverse_source_length loops bound, ?_⟩
  intro row bounded key
  rw [← ggf_dictionary_lookup_model _ key (python_digraph_inverse_source_unique loops bound row (by omega)),
    python_digraph_inverse_whole_signed_profile_table loops bound row (by omega) key,
    endpoint_signed_content_class_series]

theorem python_doubly_pointed_Pt_whole_models (loops : Bool) (bound : Nat) :
    EndpointNativeTableModels bound (pythonDoublyPointedPtSource loops bound)
      (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int))) := by
  refine ⟨?_, ?_⟩
  · rw [pythonDoublyPointedPtSource, pointCiSource, ci_source_mark_length, python_digraph_strong_source_length]
  · intro row bounded key
    rw [pythonDoublyPointedPtSource, pointCiSource, ci_source_mark_complete_row,
      ci_source_mark_table_weighted_lookup,
      ← ggf_dictionary_lookup_model _ key (python_digraph_strong_source_unique loops bound row (by omega)),
      python_digraph_strong_whole_profile_table loops bound row (by omega) key,
      ← ci_source_mark_table_weighted_lookup, point_ci_source_complete_profile_table,
      endpoint_point_strong_content_class_series]
    rfl

theorem python_doubly_pointed_DPt_literal_rows (loops : Bool) (bound : Nat) :
    pythonDoublyPointedDPtSource loops bound = (pythonDigraphStrongSource loops bound).map
      (fun table => table.map (fun entry => (entry.fst, entry.snd * (entry.fst.count 1 : Int) *
        ((entry.fst.count 1 : Int) - 1)))) :=
  double_point_ci_source_literal_rows _

theorem python_doubly_pointed_DPt_whole_models (loops : Bool) (bound : Nat) :
    EndpointNativeTableModels bound (pythonDoublyPointedDPtSource loops bound)
      (endpointDistinctPointContent (fun p => (actualStrongProfileCount loops p : Int))) := by
  have actual : pythonDoublyPointedDPtSource loops bound =
      ciSourceMark (fun key => key.count 1 - 1) (pythonDoublyPointedPtSource loops bound) := by
    unfold pythonDoublyPointedDPtSource pythonDoublyPointedPtSource doublePointCiSource pointCiSource ciSourceMark ciSourceMarkTable
    rw [List.map_map]
    apply List.map_congr_left
    intro table _
    dsimp only [Function.comp_def]
    rw [List.map_map]
    apply List.map_congr_left
    intro entry _
    simp only [Function.comp_def, Int.natCast_mul, Int.mul_assoc]
  have model := endpoint_native_mark_models bound (fun key => key.count 1 - 1) _ _
    (python_doubly_pointed_Pt_whole_models loops bound)
  have content : (fun profile => endpointPointContent (fun p => (actualStrongProfileCount loops p : Int)) profile *
      ((unrestrictedCycleProfileWord profile).count 1 - 1 : Nat)) =
      endpointDistinctPointContent (fun p => (actualStrongProfileCount loops p : Int)) := by
    funext profile
    rw [unrestricted_profile_word_multiplicity]
    unfold endpointPointContent endpointDistinctPointContent
    rw [Int.natCast_mul, Int.mul_assoc]
  rw [content, ← actual] at model
  exact model

theorem python_doubly_pointed_PtE_whole_models (loops : Bool) (bound : Nat) :
    EndpointNativeTableModels bound (pythonDoublyPointedPtESource loops bound) (endpointPairedPtEContent loops) :=
  endpoint_native_ci_product_models bound _ _ _ _ (endpoint_point_strong_content_inventory_invariant loops)
    (endpoint_signed_set_content_inventory_invariant loops)
    (python_doubly_pointed_Pt_whole_models loops bound) (python_doubly_pointed_E_whole_models loops bound)

theorem endpoint_paired_PtE_inventory_invariant (loops : Bool) (a b : NumericCycleProfile)
    (same : a.multiplicity = b.multiplicity) : endpointPairedPtEContent loops a = endpointPairedPtEContent loops b :=
  endpoint_ci_profile_product_inventory_invariant _ _ (endpoint_point_strong_content_inventory_invariant loops)
    (endpoint_signed_set_content_inventory_invariant loops) a b same

theorem python_doubly_pointed_inner_whole_models (loops : Bool) (bound : Nat) :
    EndpointNativeTableModels bound (pythonDoublyPointedInnerSource loops bound)
      (endpointGgfProfileProduct (endpointPairedPtEContent loops) (endpointGraphContent loops)) :=
  endpoint_native_ggf_product_models bound _ _ _ _ (endpoint_paired_PtE_inventory_invariant loops)
    (endpoint_graph_content_inventory_invariant loops)
    (python_doubly_pointed_PtE_whole_models loops bound) (python_doubly_pointed_D_whole_models loops bound)

theorem python_doubly_pointed_big_whole_models (loops : Bool) (bound : Nat) :
    EndpointNativeTableModels bound (pythonDoublyPointedBigSource loops bound) (endpointPairedBigContent loops) :=
  endpoint_native_ggf_product_models bound _ _ _ _ (endpoint_paired_PtE_inventory_invariant loops)
    (endpoint_ggf_profile_product_inventory_invariant _ _ (endpoint_paired_PtE_inventory_invariant loops)
      (endpoint_graph_content_inventory_invariant loops))
    (python_doubly_pointed_PtE_whole_models loops bound) (python_doubly_pointed_inner_whole_models loops bound)

theorem python_doubly_pointed_PtPt_whole_models (loops : Bool) (bound : Nat) :
    EndpointNativeTableModels bound (pythonDoublyPointedPtPtSource loops bound)
      (endpointCiProfileProduct (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int)))
        (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int)))) :=
  endpoint_native_ci_product_models bound _ _ _ _ (endpoint_point_strong_content_inventory_invariant loops)
    (endpoint_point_strong_content_inventory_invariant loops)
    (python_doubly_pointed_Pt_whole_models loops bound) (python_doubly_pointed_Pt_whole_models loops bound)

theorem python_doubly_pointed_big_ordinary_models (loops : Bool) (bound : Nat) :
    RationalPolynomialModels bound (unlabeledOgfSource (pythonDoublyPointedBigSource loops bound))
      (endpointOrdinaryContentTrace (endpointPairedBigContent loops)) :=
  endpoint_native_whole_ordinary_models bound _ _ (python_doubly_pointed_big_whole_models loops bound)

theorem python_doubly_pointed_DPt_ordinary_models (loops : Bool) (bound : Nat) :
    RationalPolynomialModels bound (unlabeledOgfSource (pythonDoublyPointedDPtSource loops bound))
      (endpointOrdinaryContentTrace (endpointDistinctPointContent (fun p => (actualStrongProfileCount loops p : Int)))) :=
  endpoint_native_whole_ordinary_models bound _ _ (python_doubly_pointed_DPt_whole_models loops bound)

theorem python_doubly_pointed_PtPt_ordinary_models (loops : Bool) (bound : Nat) :
    RationalPolynomialModels bound (unlabeledOgfSource (pythonDoublyPointedPtPtSource loops bound))
      (endpointOrdinaryContentTrace (endpointCiProfileProduct (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int)))
        (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int))))) :=
  endpoint_native_whole_ordinary_models bound _ _ (python_doubly_pointed_PtPt_whole_models loops bound)

end ReducibleFlow.Formal

