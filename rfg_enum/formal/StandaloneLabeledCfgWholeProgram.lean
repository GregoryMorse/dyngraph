module
public import StandaloneLabeledCfgR2Exports

@[expose] public section

/-! Whole supplied labeled PROGRAM: literal six-output order, complete
SEQUENCE_NAMES zip dictionary, every literal selector, all positive offsets,
lossless signed conversion, strong wrapper and compatibility alias. -/
namespace ReducibleFlow.Formal

def standaloneCfgSixSource (bound : Nat) : List (List Int) :=
  let primary := standaloneCfgPrimaryProgram bound
  [primary.1, primary.2.1, primary.2.2, standaloneCfgTSource bound,
    standaloneCfgR2Source bound, standaloneCfgS2Source bound]

def standaloneCfgSixProgram (bound : Nat) : List (List Nat) :=
  (standaloneCfgSixSource bound).map (fun row => row.map Int.toNat)

def standaloneCfgSequenceNames : List String :=
  ["labeled_reducible_cfgs", "labeled_reducible_single_source", "labeled_reducible_strong",
    "labeled_reducible_elections", "labeled_reducible_cfgs_single_sink", "labeled_reducible_ss_single_sink"]

noncomputable def standaloneCfgLiteralQueries : List (Nat → Nat) :=
  [A398465EntryNumber, A394955EntryNumber, A397470EntryNumber, A397965EntryNumber, A397655EntryNumber, A397967EntryNumber]

def standaloneCfgNativeQueries : List (Nat → Nat) :=
  [A398465Native, A394955Native, A397470Native, A397965Native, A397655Native, A397967Native]

def standaloneCfgOutputDictionary (bound : Nat) : List (String × List Nat) :=
  standaloneCfgSequenceNames.zip (standaloneCfgSixProgram bound)

def standaloneCfgSequenceTerms (bound : Nat) (name : String) : Option (List Nat) :=
  (standaloneCfgOutputDictionary bound).lookup name

theorem standalone_cfg_six_source_complete (bound : Nat) :
    standaloneCfgSixSource bound = standaloneCfgLiteralQueries.map (fun query =>
      (List.range bound).map (fun i => (query (i + 1) : Int))) := by
  rw [standaloneCfgSixSource, standalone_cfg_complete_primary, standalone_cfg_T_source_complete,
    standalone_cfg_R2_source_complete, standalone_cfg_S2_source_complete]
  rfl

theorem standalone_cfg_six_exact_projections (bound : Nat) :
    standaloneCfgSixProgram bound = [standaloneCfgR bound, standaloneCfgS bound, standaloneCfgW bound,
      standaloneCfgT bound, standaloneCfgR2 bound, standaloneCfgS2 bound] := rfl

theorem standalone_cfg_six_whole_literal_count (bound : Nat) :
    standaloneCfgSixProgram bound = standaloneCfgLiteralQueries.map (fun query =>
      (List.range bound).map (fun i => query (i + 1))) := by
  rw [standalone_cfg_six_exact_projections, standalone_cfg_r_complete, standalone_cfg_s_complete,
    standalone_cfg_w_complete, standalone_cfg_T_complete, standalone_cfg_R2_complete, standalone_cfg_S2_complete]
  rfl

theorem standalone_cfg_six_whole_native_export (bound : Nat) :
    standaloneCfgSixProgram bound = standaloneCfgNativeQueries.map (fun query =>
      (List.range bound).map (fun i => query (i + 1))) := by
  rw [standalone_cfg_six_whole_literal_count]
  simp only [standaloneCfgNativeQueries, standaloneCfgLiteralQueries, List.map_cons, List.map_nil,
    a398465_native_export, a394955_native_export, a397470_native_export, a397965_native_export,
    a397655_native_export, a397967_native_export]

theorem standalone_cfg_six_signed_conversion_lossless (bound : Nat) :
    standaloneCfgSixSource bound = (standaloneCfgSixProgram bound).map (fun row => row.map Int.ofNat) := by
  rw [standalone_cfg_six_source_complete, standalone_cfg_six_whole_literal_count, List.map_map]
  apply List.map_congr_left
  intro query _
  simp only [Function.comp_def, List.map_map]
  rfl

theorem standalone_cfg_six_output_count (bound : Nat) : (standaloneCfgSixProgram bound).length = 6 := by
  rw [standalone_cfg_six_exact_projections]
  rfl

theorem standalone_cfg_output_dictionary_whole_count (bound : Nat) :
    standaloneCfgOutputDictionary bound = standaloneCfgSequenceNames.zip
      (standaloneCfgLiteralQueries.map (fun query => (List.range bound).map (fun i => query (i + 1)))) := by
  rw [standaloneCfgOutputDictionary, standalone_cfg_six_whole_literal_count]

theorem standalone_cfg_output_dictionary_whole_native_export (bound : Nat) :
    standaloneCfgOutputDictionary bound = standaloneCfgSequenceNames.zip
      (standaloneCfgNativeQueries.map (fun query => (List.range bound).map (fun i => query (i + 1)))) := by
  rw [standaloneCfgOutputDictionary, standalone_cfg_six_whole_native_export]

theorem standalone_cfg_output_dictionary_exact_keys (bound : Nat) :
    (standaloneCfgOutputDictionary bound).map Prod.fst = standaloneCfgSequenceNames := by
  rw [standaloneCfgOutputDictionary, standalone_cfg_six_exact_projections]
  rfl

theorem standalone_cfg_output_dictionary_unique_keys (bound : Nat) :
    ((standaloneCfgOutputDictionary bound).map Prod.fst).Nodup := by
  rw [standalone_cfg_output_dictionary_exact_keys]
  decide

theorem standalone_cfg_sequence_terms_unknown (bound : Nat) (name : String)
    (missing : name ∉ standaloneCfgSequenceNames) : standaloneCfgSequenceTerms bound name = none := by
  apply List.lookup_eq_none_iff.mpr
  intro value member
  have key : value.fst ∈ standaloneCfgSequenceNames := by
    rw [← standalone_cfg_output_dictionary_exact_keys bound]
    exact List.mem_map.mpr ⟨value, member, rfl⟩
  exact bne_iff_ne.mpr (fun same => missing (same ▸ key))

theorem standalone_cfg_whole_r_selector (bound : Nat) :
    standaloneCfgSequenceTerms bound "labeled_reducible_cfgs" =
      some ((List.range bound).map (fun i => A398465EntryNumber (i + 1))) := by
  rw [standaloneCfgSequenceTerms, standalone_cfg_output_dictionary_whole_count]
  rfl

theorem standalone_cfg_whole_s_selector (bound : Nat) :
    standaloneCfgSequenceTerms bound "labeled_reducible_single_source" =
      some ((List.range bound).map (fun i => A394955EntryNumber (i + 1))) := by
  rw [standaloneCfgSequenceTerms, standalone_cfg_output_dictionary_whole_count]
  rfl

theorem standalone_cfg_whole_w_selector (bound : Nat) :
    standaloneCfgSequenceTerms bound "labeled_reducible_strong" =
      some ((List.range bound).map (fun i => A397470EntryNumber (i + 1))) := by
  rw [standaloneCfgSequenceTerms, standalone_cfg_output_dictionary_whole_count]
  rfl

theorem standalone_cfg_whole_T_selector (bound : Nat) :
    standaloneCfgSequenceTerms bound "labeled_reducible_elections" =
      some ((List.range bound).map (fun i => A397965EntryNumber (i + 1))) := by
  rw [standaloneCfgSequenceTerms, standalone_cfg_output_dictionary_whole_count]
  rfl

theorem standalone_cfg_whole_R2_selector (bound : Nat) :
    standaloneCfgSequenceTerms bound "labeled_reducible_cfgs_single_sink" =
      some ((List.range bound).map (fun i => A397655EntryNumber (i + 1))) := by
  rw [standaloneCfgSequenceTerms, standalone_cfg_output_dictionary_whole_count]
  rfl

theorem standalone_cfg_whole_S2_selector (bound : Nat) :
    standaloneCfgSequenceTerms bound "labeled_reducible_ss_single_sink" =
      some ((List.range bound).map (fun i => A397967EntryNumber (i + 1))) := by
  rw [standaloneCfgSequenceTerms, standalone_cfg_output_dictionary_whole_count]
  rfl

theorem standalone_cfg_whole_every_positive_offset (bound n : Nat) (query : Nat → Nat)
    (positive : 0 < n) (within : n ≤ bound) :
    ((List.range bound).map (fun i => query (i + 1))).getD (n - 1) 0 = query n := by
  rw [← List.getElem_eq_getD (h := by rw [List.length_map, List.length_range]; omega)]
  simp only [List.getElem_map, List.getElem_range]
  rw [show n - 1 + 1 = n by omega]

theorem standalone_cfg_whole_empty_program : standaloneCfgSixProgram 0 = [[], [], [], [], [], []] := rfl

theorem standalone_cfg_whole_empty_dictionary (name : String)
    (member : name ∈ standaloneCfgSequenceNames) : standaloneCfgSequenceTerms 0 name = some [] := by
  have known : name = "labeled_reducible_cfgs" ∨ name = "labeled_reducible_single_source" ∨
      name = "labeled_reducible_strong" ∨ name = "labeled_reducible_elections" ∨
      name = "labeled_reducible_cfgs_single_sink" ∨ name = "labeled_reducible_ss_single_sink" := by
    simpa only [standaloneCfgSequenceNames, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] using member
  rcases known with r | s | w | T | R2 | S2
  · subst name; rw [standalone_cfg_whole_r_selector]; rfl
  · subst name; rw [standalone_cfg_whole_s_selector]; rfl
  · subst name; rw [standalone_cfg_whole_w_selector]; rfl
  · subst name; rw [standalone_cfg_whole_T_selector]; rfl
  · subst name; rw [standalone_cfg_whole_R2_selector]; rfl
  · subst name; rw [standalone_cfg_whole_S2_selector]; rfl

def standaloneCfgWholeStrongCount (n : Nat) : Nat :=
  if n = 0 then 1 else ((standaloneCfgSixProgram n).getD 2 []).getD (n - 1) 0

theorem standalone_cfg_whole_strong_wrapper_exact (n : Nat) :
    standaloneCfgWholeStrongCount n = standaloneCfgStrongCount n := by
  rw [standaloneCfgWholeStrongCount, standalone_cfg_six_exact_projections]
  rfl

theorem standalone_cfg_whole_strong_wrapper_native (n : Nat) :
    standaloneCfgWholeStrongCount n = A397470Native n := by
  rw [standalone_cfg_whole_strong_wrapper_exact, standalone_cfg_strong_count_core_export]

def standaloneCfgCompatibilityAlias (bound : Nat) : List (List Nat) := standaloneCfgSixProgram bound

theorem standalone_cfg_whole_compatibility_alias (bound : Nat) :
    standaloneCfgCompatibilityAlias bound = standaloneCfgNativeQueries.map (fun query =>
      (List.range bound).map (fun i => query (i + 1))) := standalone_cfg_six_whole_native_export bound

end ReducibleFlow.Formal

