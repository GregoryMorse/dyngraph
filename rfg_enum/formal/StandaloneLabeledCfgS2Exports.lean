module
public import StandaloneLabeledCfgG2Counts
public import OeisLabeledExitSourceQueries

@[expose] public section

/-! Actual complete S2 source list: G2[n-2].values(), singleton/two
exceptions and early empty return, with every table/query/name export.
The existing original A397967 literal family remains unchanged. -/
namespace ReducibleFlow.Formal

theorem standalone_cfg_g2_program_whole_count (bound row key : Nat)
    (positive : 0 < bound) (written : row ≤ bound - 2) :
    weightedTableLookup ((standaloneCfgG2Program bound row).getD []) key =
      (RegionCoReachSinkAssemblyNumber 1 row key : Int) := by
  rw [standalone_cfg_g2_program_actual_schedule]
  exact standalone_cfg_g2_actual_cache_whole_count bound (bound - 2) row key (by omega) written

theorem standalone_cfg_g2_program_direct_read_present (bound row : Nat) (written : row ≤ bound - 2) :
    ∃ table, standaloneCfgG2Program bound row = some table := by
  rw [standalone_cfg_g2_program_actual_schedule]
  exact standalone_cfg_g2_every_earlier_direct_read_present bound (bound - 2) row (by omega)

theorem standalone_cfg_g2_program_literal_getter (bound row key : Nat)
    (positive : 0 < bound) (written : row ≤ bound - 2) :
    standaloneCfgDictionaryRead ((standaloneCfgG2Program bound row).getD []) key =
      (RegionCoReachSinkAssemblyNumber 1 row key : Int) := by
  obtain ⟨table, stored⟩ := standalone_cfg_g2_program_direct_read_present bound row written
  have unique := standalone_cfg_g2_cache_entire_dictionary_unique bound (bound - 2) row table
    (by rw [← standalone_cfg_g2_program_actual_schedule]; exact stored)
  rw [stored]
  change standaloneCfgDictionaryRead table key = _
  rw [standalone_cfg_dictionary_read_whole_lookup table unique]
  have counted := standalone_cfg_g2_program_whole_count bound row key positive written
  rw [stored] at counted
  exact counted

theorem standalone_cfg_g2_program_complete_values_sum (bound row : Nat)
    (positive : 0 < bound) (written : row ≤ bound - 2) :
    (((standaloneCfgG2Program bound row).getD []).map Prod.snd).sum =
      IntPrefixSum (row + 1) (fun key => (RegionCoReachSinkAssemblyNumber 1 row key : Int)) := by
  have values : (((standaloneCfgG2Program bound row).getD []).map Prod.snd).sum =
      weightedTableObservation ((standaloneCfgG2Program bound row).getD []) (fun _ => 1) := by
    unfold weightedTableObservation
    simp only [Int.mul_one]
  rw [values, standalone_cfg_g2_program_actual_schedule, standalone_cfg_g2_actual_items_complete_observation]
  rw [standalone_cfg_prefix_as_range]
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  rw [standalone_cfg_g2_actual_cache_whole_count bound (bound - 2) row key (by omega) written, Int.mul_one]

theorem standalone_cfg_g2_program_existing_native (bound row key : Nat)
    (positive : 0 < bound) (written : row ≤ bound - 2) (column : key ≤ bound) :
    standaloneCfgDictionaryRead ((standaloneCfgG2Program bound row).getD []) key =
      oeisLabeledExitG2 bound row key := by
  rw [standalone_cfg_g2_program_literal_getter bound row key positive written,
    oeis_labeled_exit_g2_count bound row key (by omega) column]

def standaloneCfgS2Source (bound : Nat) : List Int :=
  if bound = 0 then [] else if bound = 1 then [1] else [1, 1] ++
    (List.range' 3 (bound - 2)).map (fun n =>
      2 * (((standaloneCfgG2Program bound (n - 2)).getD []).map Prod.snd).sum)

theorem standalone_cfg_S2_actual_larger_entry (bound i : Nat) (within : i + 3 ≤ bound) :
    2 * (((standaloneCfgG2Program bound (i + 3 - 2)).getD []).map Prod.snd).sum =
      (A397967EntryNumber (i + 3) : Int) := by
  rw [standalone_cfg_g2_program_complete_values_sum bound (i + 3 - 2) (by omega) (by omega),
    show i + 3 - 2 = i + 1 by omega]
  rw [← source_sink_number_co_reach_sum i, a397967_literal_count (i + 2)]

theorem standalone_cfg_S2_source_positive_range (bound : Nat) :
    standaloneCfgS2Source bound = (List.range' 1 bound).map (fun n => (A397967EntryNumber n : Int)) := by
  cases bound with
  | zero => rfl
  | succ n =>
    cases n with
    | zero =>
      rw [standaloneCfgS2Source, ite_eq_right (by omega : 1 ≠ 0), ite_eq_left rfl]
      change [1] = [(A397967EntryNumber 1 : Int)]
      rw [a397967_literal_count 0, source_sink_number_one]; rfl
    | succ n =>
      rw [standaloneCfgS2Source, ite_eq_right (by omega : n + 2 ≠ 0), ite_eq_right (by omega : n + 2 ≠ 1),
        show n + 2 - 2 = n by omega]
      have split : List.range' 1 (n + 2) = [1, 2] ++ List.range' 3 n := by
        rw [show n + 2 = 2 + n by omega, ← List.range'_append_1]
        rfl
      rw [split, List.map_append]
      change [1, 1] ++ _ = [(A397967EntryNumber 1 : Int), (A397967EntryNumber 2 : Int)] ++ _
      rw [a397967_literal_count 0, source_sink_number_one, a397967_literal_count 1, source_sink_number_two]
      apply congrArg (fun tail : List Int => [1, 1] ++ tail)
      apply List.map_congr_left
      intro size member
      have within := List.mem_range'.mp member
      have originalSize : size = (size - 3) + 3 := by omega
      rw [originalSize]
      exact standalone_cfg_S2_actual_larger_entry (n + 2) (size - 3) (by omega)

theorem standalone_cfg_S2_source_complete (bound : Nat) :
    standaloneCfgS2Source bound = (List.range bound).map (fun i => (A397967EntryNumber (i + 1) : Int)) := by
  rw [standalone_cfg_S2_source_positive_range, List.range'_eq_map_range, List.map_map]
  apply List.map_congr_left
  intro i _
  dsimp only [Function.comp_def]
  rw [Nat.add_comm 1 i]

def standaloneCfgS2 (bound : Nat) : List Nat := (standaloneCfgS2Source bound).map Int.toNat

theorem standalone_cfg_S2_complete (bound : Nat) :
    standaloneCfgS2 bound = (List.range bound).map (fun i => A397967EntryNumber (i + 1)) := by
  rw [standaloneCfgS2, standalone_cfg_S2_source_complete]
  simp only [List.map_map, Function.comp_def, Int.toNat_natCast]

theorem standalone_cfg_S2_length (bound : Nat) : (standaloneCfgS2 bound).length = bound := by
  rw [standalone_cfg_S2_complete, List.length_map, List.length_range]

theorem standalone_cfg_S2_every_getter (bound i : Nat) (within : i < bound) :
    (standaloneCfgS2 bound).getD i 0 = A397967EntryNumber (i + 1) := by
  rw [← List.getElem_eq_getD (h := by rw [standalone_cfg_S2_length]; exact within)]
  simp only [standalone_cfg_S2_complete, List.getElem_map, List.getElem_range]

theorem standalone_cfg_S2_existing_native (bound i : Nat) (within : i < bound) :
    (standaloneCfgS2 bound).getD i 0 = A397967Native (i + 1) := by
  rw [standalone_cfg_S2_every_getter bound i within, a397967_native_export]

theorem standalone_cfg_S2_empty : standaloneCfgS2 0 = [] := rfl

theorem standalone_cfg_S2_singleton : standaloneCfgS2 1 = [1] := rfl

theorem standalone_cfg_S2_two_vertex : standaloneCfgS2 2 = [1, 1] := rfl

def standaloneCfgSourceSinkSequenceTerms (bound : Nat) (name : String) : Option (List Nat) :=
  if name = "labeled_reducible_ss_single_sink" then some (standaloneCfgS2 bound) else none

theorem standalone_cfg_S2_literal_name (bound : Nat) :
    standaloneCfgSourceSinkSequenceTerms bound "labeled_reducible_ss_single_sink" =
      some ((List.range bound).map (fun i => A397967EntryNumber (i + 1))) := by
  rw [standaloneCfgSourceSinkSequenceTerms, ite_eq_left rfl, standalone_cfg_S2_complete]

end ReducibleFlow.Formal

