module
public import PythonDigraphAlgebra

@[expose] public section

/-! Entire literal _pointed_initially body, using actual source D/E/S.
Point, CI/GGF products, values/factorial Fraction and integral conversion
are linked to the whole rooted-reach native count at every order. -/
namespace ReducibleFlow.Formal
variable {V : Type}

def pythonPointedStrongInverseSource (loops : Bool) (bound : Nat) : List GgfWordTable :=
  ciSourceMultiply (pointCiSource (pythonDigraphStrongSource loops bound)) (pythonDigraphInverseSource loops bound)

def pythonPointedInitiallyGraphSource (loops : Bool) (bound : Nat) : List GgfWordTable :=
  ggfSourceMultiply (pythonGraphCiSource loops bound) (pythonPointedStrongInverseSource loops bound)

def pythonPointedInitiallyProgram (loops : Bool) (bound : Nat) : List Int :=
  let (D, E, S) := pythonDigraphAlgebraSource loops bound
  unlabeledOgfToIntsSource (unlabeledOgfSource (ggfSourceMultiply D (ciSourceMultiply (pointCiSource S) E)))

theorem python_pointed_strong_inverse_source_length (loops : Bool) (bound : Nat) :
    (pythonPointedStrongInverseSource loops bound).length = bound + 1 := by
  rw [pythonPointedStrongInverseSource, ci_source_multiply_length, pointCiSource, ci_source_mark_length,
    python_digraph_strong_source_length, python_digraph_inverse_source_length, Nat.min_self]

theorem python_pointed_strong_inverse_source_unique (loops : Bool) (bound row : Nat) (bounded : row < bound + 1) :
    (((pythonPointedStrongInverseSource loops bound).getD row []).map Prod.fst).Nodup :=
  ci_source_multiply_output_unique _ _ row (by
    rw [pointCiSource, ci_source_mark_length, python_digraph_strong_source_length,
      python_digraph_inverse_source_length, Nat.min_self]; exact bounded)

theorem python_pointed_strong_inverse_whole_native_getter (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (key : List Nat) :
    ggfDictionaryLookup ((pythonPointedStrongInverseSource loops bound).getD row []) key =
      ggfDictionaryLookup ((pointedStrongInverseCiSource loops bound).getD row []) key := by
  unfold pythonPointedStrongInverseSource pointedStrongInverseCiSource
  rw [ci_source_multiply_native_getter _ _ row (by
    rw [pointCiSource, ci_source_mark_length, python_digraph_strong_source_length,
      python_digraph_inverse_source_length, Nat.min_self]; exact bounded),
    ci_source_multiply_native_getter _ _ row (by
      rw [pointed_strong_ci_source_length, strong_primitive_source_input_length, Nat.min_self]; exact bounded)]
  apply ci_source_convolution_complete_lookup_ext
  · intro index within word
    have valid : index < bound + 1 := by omega
    have firstUnique : (((pointCiSource (pythonDigraphStrongSource loops bound)).getD index []).map Prod.fst).Nodup := by
      rw [pointCiSource, ci_source_mark_complete_row]
      exact ci_source_mark_table_unique _ _ (python_digraph_strong_source_unique loops bound index valid)
    rw [← ggf_dictionary_lookup_model _ word firstUnique,
      ← ggf_dictionary_lookup_model _ word (pointed_strong_ci_source_output_unique loops bound index valid),
      point_ci_source_whole_getter _ index word (python_digraph_strong_source_unique loops bound index valid),
      pointedStrongCiSource,
      point_ci_source_whole_getter _ index word (strong_ci_source_output_unique loops bound index valid),
      python_digraph_strong_whole_native_getter loops bound index valid word]
  · intro index within word
    have valid : index < bound + 1 := by omega
    have secondUnique := ggf_source_inverse_output_unique
      (ggfProfileLevels (ggfUnrestrictedProfileSeries loops) (bound + 1)) index
      (by rw [ggf_source_inverse_length, ggf_profile_levels_length]; omega)
    exact (ggf_dictionary_lookup_model _ word (python_digraph_inverse_source_unique loops bound index valid)).symm.trans
      ((python_digraph_inverse_whole_native_getter loops bound index valid word).trans
        (ggf_dictionary_lookup_model _ word secondUnique))

theorem python_pointed_initially_graph_source_length (loops : Bool) (bound : Nat) :
    (pythonPointedInitiallyGraphSource loops bound).length = bound + 1 := by
  rw [pythonPointedInitiallyGraphSource, ggf_source_multiply_length, python_graph_ci_source_length,
    python_pointed_strong_inverse_source_length, Nat.min_self]

theorem python_pointed_initially_graph_source_unique (loops : Bool) (bound row : Nat) (bounded : row < bound + 1) :
    (((pythonPointedInitiallyGraphSource loops bound).getD row []).map Prod.fst).Nodup :=
  ggf_source_multiply_output_unique _ _ row (by
    rw [python_graph_ci_source_length, python_pointed_strong_inverse_source_length, Nat.min_self]; exact bounded)

theorem python_pointed_initially_graph_whole_native_getter (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (key : List Nat) :
    ggfDictionaryLookup ((pythonPointedInitiallyGraphSource loops bound).getD row []) key =
      ggfDictionaryLookup ((pointedRootReachGgfSource loops bound).getD row []) key := by
  unfold pythonPointedInitiallyGraphSource pointedRootReachGgfSource
  rw [ggf_source_multiply_native_getter _ _ row (by
    rw [python_graph_ci_source_length, python_pointed_strong_inverse_source_length, Nat.min_self]; exact bounded),
    ggf_source_multiply_native_getter _ _ row (by
      rw [ggf_profile_levels_length, pointed_strong_inverse_ci_source_length, Nat.min_self]; exact bounded)]
  apply ggf_source_convolution_complete_lookup_ext
  · intro index within word
    have valid : index < bound + 1 := by omega
    exact (ggf_dictionary_lookup_model _ word (python_graph_ci_source_output_unique loops bound index valid)).symm.trans
      (python_graph_ci_source_every_native_input_getter loops bound index valid word)
  · intro index within word
    have valid : index < bound + 1 := by omega
    have secondUnique : (((pointedStrongInverseCiSource loops bound).getD index []).map Prod.fst).Nodup := by
      unfold pointedStrongInverseCiSource
      exact ci_source_multiply_output_unique _ _ index (by
        rw [pointed_strong_ci_source_length, strong_primitive_source_input_length, Nat.min_self]; exact valid)
    exact (ggf_dictionary_lookup_model _ word (python_pointed_strong_inverse_source_unique loops bound index valid)).symm.trans
      ((python_pointed_strong_inverse_whole_native_getter loops bound index valid word).trans
        (ggf_dictionary_lookup_model _ word secondUnique))

theorem python_pointed_initially_graph_whole_values (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) :
    (((pythonPointedInitiallyGraphSource loops bound).getD row []).map Prod.snd).sum =
      (((pointedRootReachGgfSource loops bound).getD row []).map Prod.snd).sum := by
  have secondUnique : (((pointedRootReachGgfSource loops bound).getD row []).map Prod.fst).Nodup := by
    unfold pointedRootReachGgfSource
    exact ggf_source_multiply_output_unique _ _ row (by
      rw [ggf_profile_levels_length, pointed_strong_inverse_ci_source_length, Nat.min_self]; exact bounded)
  have same : ∀ key, weightedTableLookup ((pythonPointedInitiallyGraphSource loops bound).getD row []) key =
      weightedTableLookup ((pointedRootReachGgfSource loops bound).getD row []) key := by
    intro key
    exact (ggf_dictionary_lookup_model _ key (python_pointed_initially_graph_source_unique loops bound row bounded)).symm.trans
      ((python_pointed_initially_graph_whole_native_getter loops bound row bounded key).trans
        (ggf_dictionary_lookup_model _ key secondUnique))
  have observed := weighted_table_lookup_observation_ext _ _ same (fun _ => 1)
  simpa only [weightedTableObservation, Int.mul_one] using observed

theorem python_pointed_initially_program_body (loops : Bool) (bound : Nat) :
    pythonPointedInitiallyProgram loops bound =
      unlabeledOgfToIntsSource (unlabeledOgfSource (pythonPointedInitiallyGraphSource loops bound)) := rfl

theorem python_pointed_initially_program_length (loops : Bool) (bound : Nat) :
    (pythonPointedInitiallyProgram loops bound).length = bound + 1 := by
  rw [python_pointed_initially_program_body, unlabeledOgfToIntsSource, List.length_map,
    unlabeled_ogf_source_length, python_pointed_initially_graph_source_length]

theorem python_pointed_initially_whole_fraction (loops : Bool) (bound row : Nat) (bounded : row < bound + 1) :
    (unlabeledOgfSource (pythonPointedInitiallyGraphSource loops bound)).getD row 0 =
      (unlabeledOgfSource (pointedRootReachGgfSource loops bound)).getD row 0 := by
  rw [unlabeled_ogf_source_whole_getter _ row (by rw [python_pointed_initially_graph_source_length]; exact bounded),
    unlabeled_ogf_source_whole_getter _ row (by rw [pointed_root_reach_ggf_source_length]; exact bounded),
    python_pointed_initially_graph_whole_values loops bound row bounded]

theorem python_pointed_initially_whole_integral_assert (loops : Bool) (bound row : Nat) (bounded : row < bound + 1) :
    ((unlabeledOgfSource (pythonPointedInitiallyGraphSource loops bound)).getD row 0).den = 1 := by
  rw [python_pointed_initially_whole_fraction loops bound row bounded]
  exact entry_reach_unlabeled_ogf_whole_assert_integral loops bound row bounded

theorem python_pointed_initially_program_whole_native_getter (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) :
    (pythonPointedInitiallyProgram loops bound).getD row 0 = (pointedInitiallyNativeSeries loops bound).getD row 0 := by
  rw [python_pointed_initially_program_body, pointedInitiallyNativeSeries, unlabeledOgfToIntsSource, unlabeledOgfToIntsSource]
  have firstBound : row < (unlabeledOgfSource (pythonPointedInitiallyGraphSource loops bound)).length := by
    rw [unlabeled_ogf_source_length, python_pointed_initially_graph_source_length]; exact bounded
  have secondBound : row < (unlabeledOgfSource (pointedRootReachGgfSource loops bound)).length := by
    rw [unlabeled_ogf_source_length, pointed_root_reach_ggf_source_length]; exact bounded
  rw [← List.getElem_eq_getD (h := by rw [List.length_map]; exact firstBound),
    ← List.getElem_eq_getD (h := by rw [List.length_map]; exact secondBound),
    List.getElem_map, List.getElem_map, List.getElem_eq_getD, List.getElem_eq_getD,
    python_pointed_initially_whole_fraction loops bound row bounded]

theorem python_pointed_initially_program_whole_orbit_count (loops : Bool) (bound row : Nat) (bounded : row < bound + 1) :
    (pythonPointedInitiallyProgram loops bound).getD row 0 = (entryReachOrbitCount (finListing row) loops : Int) :=
  (python_pointed_initially_program_whole_native_getter loops bound row bounded).trans
    (pointed_initially_native_whole_orbit_getter loops bound row bounded)

theorem python_pointed_initially_program_whole_rooted_count (vertices : FiniteListing V) (h : V) (loops : Bool)
    (bound : Nat) (bounded : vertices.elements.length < bound + 1) :
    (pythonPointedInitiallyProgram loops bound).getD vertices.elements.length 0 =
      ((rootedGraphFamilyOrbitListing vertices h (fun E => sccSourceLoopFamily loops E ∧ Flow E h)).elements.length : Int) :=
  (python_pointed_initially_program_whole_native_getter loops bound vertices.elements.length bounded).trans
    (pointed_initially_native_whole_rooted_getter vertices h loops bound bounded)

theorem python_pointed_initially_program_whole_table (loops : Bool) (bound : Nat) :
    pythonPointedInitiallyProgram loops bound = pointedInitiallyNativeSeries loops bound := by
  apply List.ext_getElem
  · rw [python_pointed_initially_program_length, pointed_initially_native_series_length]
  · intro row firstBound secondBound
    have bounded : row < bound + 1 := by
      rw [python_pointed_initially_program_length] at firstBound; exact firstBound
    rw [List.getElem_eq_getD, List.getElem_eq_getD]
    exact python_pointed_initially_program_whole_native_getter loops bound row bounded

theorem python_pointed_initially_program_every_bound_getter (loops : Bool) (first second row : Nat)
    (firstBound : row < first + 1) (secondBound : row < second + 1) :
    (pythonPointedInitiallyProgram loops first).getD row 0 = (pythonPointedInitiallyProgram loops second).getD row 0 := by
  rw [python_pointed_initially_program_whole_table, python_pointed_initially_program_whole_table]
  exact pointed_initially_native_every_bound_getter loops first second row firstBound secondBound

theorem python_pointed_initially_program_internal_empty (loops : Bool) (bound : Nat) :
    (pythonPointedInitiallyProgram loops bound).getD 0 0 = 0 := by
  rw [python_pointed_initially_program_whole_table]
  exact pointed_initially_native_internal_empty loops bound

end ReducibleFlow.Formal

