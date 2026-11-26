module
public import GgfSourceInverseInputExt

@[expose] public section

/-! Actual _inv_ggf on the actual _graph_ci producer. Every complete
native signed SCC-discrete graph input getter is instantiated. -/
namespace ReducibleFlow.Formal

def pythonDigraphInverseSource (loops : Bool) (bound : Nat) : List GgfWordTable :=
  ggfSourceInverse (pythonGraphCiSource loops bound)

theorem python_digraph_inverse_source_length (loops : Bool) (bound : Nat) :
    (pythonDigraphInverseSource loops bound).length = bound + 1 := by
  rw [pythonDigraphInverseSource, ggf_source_inverse_length, python_graph_ci_source_length]
  omega

theorem python_digraph_inverse_source_unique (loops : Bool) (bound row : Nat) (bounded : row < bound + 1) :
    (((pythonDigraphInverseSource loops bound).getD row []).map Prod.fst).Nodup :=
  ggf_source_inverse_output_unique _ row (by rw [← pythonDigraphInverseSource, python_digraph_inverse_source_length]; exact bounded)

theorem python_digraph_inverse_whole_native_getter (loops : Bool) (bound row : Nat) (bounded : row < bound + 1) (key : List Nat) :
    ggfDictionaryLookup ((pythonDigraphInverseSource loops bound).getD row []) key =
      ggfDictionaryLookup ((strongPrimitiveSourceInput loops bound).getD row []) key := by
  unfold pythonDigraphInverseSource strongPrimitiveSourceInput
  apply ggf_source_inverse_every_input_getter_ext _ _ row
    (by rw [ggf_source_inverse_length, python_graph_ci_source_length]; omega)
    (by rw [ggf_source_inverse_length, ggf_profile_levels_length]; omega)
  intro index within word
  have valid : index < bound + 1 := by omega
  rw [← ggf_dictionary_lookup_model _ word (python_graph_ci_source_output_unique loops bound index valid)]
  exact python_graph_ci_source_every_native_input_getter loops bound index valid word

theorem python_digraph_inverse_whole_signed_profile_table (loops : Bool) (bound row : Nat) (bounded : row < bound + 1) (key : List Nat) :
    ggfDictionaryLookup ((pythonDigraphInverseSource loops bound).getD row []) key =
      weightedTableLookup (ggfProfileTable (sccSourceSignedProfileSeries loops) row) key := by
  rw [python_digraph_inverse_whole_native_getter loops bound row bounded key, strongPrimitiveSourceInput,
    ggf_source_inverse_actual_scc_count loops bound row bounded key, ggf_profile_levels_getter _ _ row bounded]

end ReducibleFlow.Formal

