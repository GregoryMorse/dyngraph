module
public import PythonDigraphInverseModels

@[expose] public section

/-! Actual _prim_log/_log_ci/_neg_ci on the actual _graph_ci inverse.
All signed input getters are supplied by the genuine source producer. -/
namespace ReducibleFlow.Formal

def pythonDigraphPrimitiveSource (loops : Bool) (bound : Nat) : List GgfWordTable :=
  primitiveLogSource (pythonDigraphInverseSource loops bound)

def pythonDigraphLogSource (loops : Bool) (bound : Nat) : List GgfWordTable :=
  logCiSource (pythonDigraphInverseSource loops bound)

def pythonDigraphStrongSource (loops : Bool) (bound : Nat) : List GgfWordTable :=
  negCiSource (pythonDigraphLogSource loops bound)

theorem python_digraph_primitive_source_length (loops : Bool) (bound : Nat) :
    (pythonDigraphPrimitiveSource loops bound).length = bound + 1 := by
  rw [pythonDigraphPrimitiveSource, primitive_log_source_length, python_digraph_inverse_source_length]
  omega

theorem python_digraph_primitive_source_unique (loops : Bool) (bound row : Nat) (bounded : row < bound + 1) :
    (((pythonDigraphPrimitiveSource loops bound).getD row []).map Prod.fst).Nodup :=
  primitive_log_source_output_unique _
    (fun index within => python_digraph_inverse_source_unique loops bound index (by
      rw [python_digraph_inverse_source_length] at within; exact within)) row
    (by change row < (pythonDigraphPrimitiveSource loops bound).length
        rw [python_digraph_primitive_source_length]; exact bounded)

theorem python_digraph_primitive_whole_native_getter (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (key : List Nat) :
    ggfDictionaryLookup ((pythonDigraphPrimitiveSource loops bound).getD row []) key =
      ggfDictionaryLookup ((strongPrimitiveSource loops bound).getD row []) key := by
  let input := pythonDigraphInverseSource loops bound
  let reference := strongPrimitiveSourceInput loops bound
  let model := strongPrimitiveSource loops bound
  have inputUnique : ∀ index, index < input.length → ((input.getD index []).map Prod.fst).Nodup := by
    intro index within
    exact python_digraph_inverse_source_unique loops bound index (by
      change index < (pythonDigraphInverseSource loops bound).length at within
      rw [python_digraph_inverse_source_length] at within; exact within)
  have inputSame : ∀ index, index < input.length → ∀ word,
      weightedTableLookup (input.getD index []) word = weightedTableLookup (reference.getD index []) word := by
    intro index within word
    have valid : index < bound + 1 := by
      change index < (pythonDigraphInverseSource loops bound).length at within
      rw [python_digraph_inverse_source_length] at within; exact within
    have referenceUnique := ggf_source_inverse_output_unique
      (ggfProfileLevels (ggfUnrestrictedProfileSeries loops) (bound + 1)) index
      (by rw [ggf_source_inverse_length, ggf_profile_levels_length]; omega)
    exact (ggf_dictionary_lookup_model _ word (inputUnique index within)).symm.trans
      ((python_digraph_inverse_whole_native_getter loops bound index valid word).trans
        (ggf_dictionary_lookup_model _ word referenceUnique))
  have initial : ∀ word, weightedTableLookup (model.getD 0 []) word = weightedTableLookup [([], 0)] word := by
    intro word
    rw [show model = primitiveLogSource reference from rfl, primitive_log_source_zero_row]
  have recurrence : ∀ n, n + 1 < (primitiveLogSource input).length → ∀ word,
      weightedTableLookup (model.getD (n + 1) []) word = primitiveLogSourceCoefficient reference model (n + 1) word := by
    intro n within word
    have valid : n + 1 < bound + 1 := by
      change n + 1 < (pythonDigraphPrimitiveSource loops bound).length at within
      rw [python_digraph_primitive_source_length] at within; exact within
    rw [← ggf_dictionary_lookup_model _ word (strong_primitive_source_output_unique loops bound (n + 1) valid)]
    exact primitive_log_source_complete_native_selector reference
      (fun index before => ggf_source_inverse_output_unique _ index before) n
      (by change n + 1 < (strongPrimitiveSource loops bound).length
          rw [strong_primitive_source_length]; exact valid) word
  have transfer := primitive_log_source_whole_coefficient_unique input reference model inputUnique inputSame initial recurrence row
    (by change row < (pythonDigraphPrimitiveSource loops bound).length
        rw [python_digraph_primitive_source_length]; exact bounded) key
  exact transfer.trans (ggf_dictionary_lookup_model _ key (strong_primitive_source_output_unique loops bound row bounded)).symm

theorem python_digraph_log_source_length (loops : Bool) (bound : Nat) :
    (pythonDigraphLogSource loops bound).length = bound + 1 := by
  rw [pythonDigraphLogSource, log_ci_source_length, python_digraph_inverse_source_length]
  omega

theorem python_digraph_log_source_unique (loops : Bool) (bound row : Nat) (bounded : row < bound + 1) :
    (((pythonDigraphLogSource loops bound).getD row []).map Prod.fst).Nodup :=
  log_ci_source_output_unique _ row (by
    change row < (pythonDigraphLogSource loops bound).length
    rw [python_digraph_log_source_length]; exact bounded)

theorem python_digraph_log_whole_native_getter (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (key : List Nat) :
    ggfDictionaryLookup ((pythonDigraphLogSource loops bound).getD row []) key =
      ggfDictionaryLookup ((strongLogCiSource loops bound).getD row []) key := by
  cases row with
  | zero => rw [pythonDigraphLogSource, strongLogCiSource, log_ci_source_zero_row, log_ci_source_zero_row]
  | succ n =>
    rw [pythonDigraphLogSource, strongLogCiSource,
      log_ci_source_complete_native_selector _ n (by
        change n + 1 < (pythonDigraphLogSource loops bound).length
        rw [python_digraph_log_source_length]; exact bounded),
      log_ci_source_complete_native_selector _ n (by
        change n + 1 < (strongLogCiSource loops bound).length
        rw [strong_log_ci_source_length]; exact bounded)]
    apply log_ci_source_coefficient_complete_lookup_ext
    intro index _ within word
    have valid : index < bound + 1 := by omega
    exact (ggf_dictionary_lookup_model _ word (python_digraph_primitive_source_unique loops bound index valid)).symm.trans
      ((python_digraph_primitive_whole_native_getter loops bound index valid word).trans
        (ggf_dictionary_lookup_model _ word (strong_primitive_source_output_unique loops bound index valid)))

theorem python_digraph_strong_source_length (loops : Bool) (bound : Nat) :
    (pythonDigraphStrongSource loops bound).length = bound + 1 := by
  rw [pythonDigraphStrongSource, neg_ci_source_length, python_digraph_log_source_length]

theorem python_digraph_strong_source_unique (loops : Bool) (bound row : Nat) (bounded : row < bound + 1) :
    (((pythonDigraphStrongSource loops bound).getD row []).map Prod.fst).Nodup := by
  rw [pythonDigraphStrongSource, neg_ci_source_complete_row]
  exact neg_ci_source_table_unique _ (python_digraph_log_source_unique loops bound row bounded)

theorem python_digraph_strong_whole_native_getter (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (key : List Nat) :
    ggfDictionaryLookup ((pythonDigraphStrongSource loops bound).getD row []) key =
      ggfDictionaryLookup ((strongCiSource loops bound).getD row []) key := by
  rw [pythonDigraphStrongSource, strongCiSource, neg_ci_source_complete_row, neg_ci_source_complete_row,
    neg_ci_source_table_whole_lookup _ key (python_digraph_log_source_unique loops bound row bounded),
    neg_ci_source_table_whole_lookup _ key (strong_log_ci_source_output_unique loops bound row bounded),
    python_digraph_log_whole_native_getter loops bound row bounded key]

theorem python_digraph_strong_whole_profile_table (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (key : List Nat) :
    ggfDictionaryLookup ((pythonDigraphStrongSource loops bound).getD row []) key =
      weightedTableLookup (ggfProfileTable (actualStrongCiProfileSeries loops) row) key :=
  (python_digraph_strong_whole_native_getter loops bound row bounded key).trans
    (strong_ci_source_whole_actual_profile_table loops bound row bounded key)

end ReducibleFlow.Formal

