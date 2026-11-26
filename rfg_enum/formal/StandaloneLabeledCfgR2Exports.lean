module
public import StandaloneLabeledCfgG3Cache

@[expose] public section

/-! Actual full R2 output from W and every G3[vertices,capacity].values()
contribution. Original arbitrary-bound literal counts/native and selectors. -/
namespace ReducibleFlow.Formal

theorem standalone_cfg_g3_program_literal_getter (bound capacity row key : Nat)
    (positive : 0 < capacity) (frame : capacity < bound) (written : row + capacity ≤ bound) :
    standaloneCfgDictionaryRead ((standaloneCfgG3SourceDictionary bound (row, capacity)).getD []) key =
      (RegionCoReachPointedAssemblyNumber capacity row key : Int) := by
  obtain ⟨table, stored⟩ := standalone_cfg_g3_program_direct_read_present bound capacity row positive frame written
  have unique := standalone_cfg_g3_cache_dictionary_unique bound capacity (bound - capacity) row table
    (by rw [← standalone_cfg_g3_program_exact_source_frame bound capacity row positive frame]; exact stored)
  rw [stored]
  change standaloneCfgDictionaryRead table key = _
  rw [standalone_cfg_dictionary_read_whole_lookup table unique]
  have counted := standalone_cfg_g3_program_whole_count bound capacity row key positive frame written
  rw [stored] at counted
  exact counted

theorem standalone_cfg_g3_program_entire_values_count (bound capacity row : Nat)
    (positive : 0 < capacity) (frame : capacity < bound) (written : row + capacity ≤ bound) :
    (((standaloneCfgG3SourceDictionary bound (row, capacity)).getD []).map Prod.snd).sum =
      IntPrefixSum (row + 1) (fun key => (RegionCoReachPointedAssemblyNumber capacity row key : Int)) := by
  have values : (((standaloneCfgG3SourceDictionary bound (row, capacity)).getD []).map Prod.snd).sum =
      weightedTableObservation ((standaloneCfgG3SourceDictionary bound (row, capacity)).getD []) (fun _ => 1) := by
    unfold weightedTableObservation
    simp only [Int.mul_one]
  rw [values, standalone_cfg_g3_program_exact_source_frame bound capacity row positive frame,
    weighted_table_supported_observation _ (List.range (row + 1)) List.nodup_range
      (fun cell member => List.mem_range.mpr (by
        have bounded := standalone_cfg_g3_cache_full_support bound capacity (bound - capacity) row cell member; omega)),
    standalone_cfg_prefix_as_range]
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  rw [standalone_cfg_g3_actual_cache_whole_count bound capacity (bound - capacity) row key positive (by omega) (by omega), Int.mul_one]

theorem standalone_cfg_g3_program_existing_native (bound capacity row key : Nat)
    (positive : 0 < capacity) (frame : capacity < bound) (written : row + capacity ≤ bound) (column : key ≤ bound) :
    standaloneCfgDictionaryRead ((standaloneCfgG3SourceDictionary bound (row, capacity)).getD []) key =
      oeisLabeledExitG3 bound capacity row key := by
  rw [standalone_cfg_g3_program_literal_getter bound capacity row key positive frame written,
    oeis_labeled_exit_g3_count bound capacity row key (by omega) (by omega) column]

theorem standalone_cfg_g3_source_exact_written_keys (bound row capacity : Nat) :
    (standaloneCfgG3SourceDictionary bound (row, capacity)).isSome =
      decide (0 < capacity ∧ capacity < bound ∧ row + capacity ≤ bound) := by
  unfold standaloneCfgG3SourceDictionary standaloneCfgG3Program
  rw [standalone_cfg_g3_outer_exact_capacity bound (bound - 1) capacity]
  by_cases valid : 0 < capacity ∧ capacity ≤ bound - 1
  · rw [ite_eq_left valid, standalone_cfg_g3_capacity_actual_schedule,
      standalone_cfg_g3_cache_exact_written_rows]
    by_cases written : row ≤ bound - capacity
    · rw [decide_eq_true written, decide_eq_true (by omega : 0 < capacity ∧ capacity < bound ∧ row + capacity ≤ bound)]
    · rw [decide_eq_false written, decide_eq_false (by omega : ¬ (0 < capacity ∧ capacity < bound ∧ row + capacity ≤ bound))]
  · rw [ite_eq_right valid]
    change false = decide (0 < capacity ∧ capacity < bound ∧ row + capacity ≤ bound)
    rw [decide_eq_false (by omega : ¬ (0 < capacity ∧ capacity < bound ∧ row + capacity ≤ bound))]

def standaloneCfgR2Source (bound : Nat) : List Int :=
  if bound = 0 then [] else [1] ++ (List.range' 2 (bound - 1)).map (fun n =>
    standaloneCfgProgramState bound (.strong n) +
      ((List.range' 1 (n - 1)).map (fun capacity =>
        (Binomial (n - 2) (capacity - 1) : Int) * standaloneCfgProgramState bound (.strong capacity) *
          (((standaloneCfgG3SourceDictionary bound (n - capacity, capacity)).getD []).map Prod.snd).sum)).sum)

theorem standalone_cfg_R2_actual_larger_entry (bound i : Nat) (within : i + 2 ≤ bound) :
    standaloneCfgProgramState bound (.strong (i + 2)) +
      ((List.range' 1 (i + 2 - 1)).map (fun capacity =>
        (Binomial (i + 2 - 2) (capacity - 1) : Int) * standaloneCfgProgramState bound (.strong capacity) *
          (((standaloneCfgG3SourceDictionary bound (i + 2 - capacity, capacity)).getD []).map Prod.snd).sum)).sum =
      (A397655EntryNumber (i + 2) : Int) := by
  rw [standalone_cfg_program_state_exact bound (.strong (i + 2)) within,
    a397655_literal_count (i + 1), rooted_exit_number_table_formula]
  apply congrArg (fun value : Int => (StrongRootNumber (i + 2) : Int) + value)
  rw [show i + 2 - 1 = i + 1 by omega, show i + 2 - 2 = i by omega,
    List.range'_eq_map_range, List.map_map, standalone_cfg_prefix_as_range]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m member
  have earlier := List.mem_range.mp member
  dsimp only [Function.comp_def]
  rw [standalone_cfg_program_state_exact bound (.strong (1 + m)) (show 1 + m ≤ bound by omega),
    standalone_cfg_g3_program_entire_values_count bound (1 + m) (i + 2 - (1 + m)) (by omega) (by omega) (by omega),
    show 1 + m - 1 = m by omega, show 1 + m = m + 1 by omega]
  rfl

theorem standalone_cfg_R2_source_positive_range (bound : Nat) :
    standaloneCfgR2Source bound = (List.range' 1 bound).map (fun n => (A397655EntryNumber n : Int)) := by
  cases bound with
  | zero => rfl
  | succ n =>
    rw [standaloneCfgR2Source, ite_eq_right (by omega : n + 1 ≠ 0), Nat.add_sub_cancel]
    have split : List.range' 1 (n + 1) = [1] ++ List.range' 2 n := by
      rw [show n + 1 = 1 + n by omega, ← List.range'_append_1]
      rfl
    rw [split, List.map_append]
    change [1] ++ _ = [(A397655EntryNumber 1 : Int)] ++ _
    rw [a397655_literal_count 0, rooted_exit_number_one]
    apply congrArg (fun tail : List Int => [1] ++ tail)
    apply List.map_congr_left
    intro size member
    have within := List.mem_range'.mp member
    have originalSize : size = (size - 2) + 2 := by omega
    rw [originalSize]
    exact standalone_cfg_R2_actual_larger_entry (n + 1) (size - 2) (by omega)

theorem standalone_cfg_R2_source_complete (bound : Nat) :
    standaloneCfgR2Source bound = (List.range bound).map (fun i => (A397655EntryNumber (i + 1) : Int)) := by
  rw [standalone_cfg_R2_source_positive_range, List.range'_eq_map_range, List.map_map]
  apply List.map_congr_left
  intro i _
  dsimp only [Function.comp_def]
  rw [Nat.add_comm 1 i]

def standaloneCfgR2 (bound : Nat) : List Nat := (standaloneCfgR2Source bound).map Int.toNat

theorem standalone_cfg_R2_complete (bound : Nat) :
    standaloneCfgR2 bound = (List.range bound).map (fun i => A397655EntryNumber (i + 1)) := by
  rw [standaloneCfgR2, standalone_cfg_R2_source_complete]
  simp only [List.map_map, Function.comp_def, Int.toNat_natCast]

theorem standalone_cfg_R2_length (bound : Nat) : (standaloneCfgR2 bound).length = bound := by
  rw [standalone_cfg_R2_complete, List.length_map, List.length_range]

theorem standalone_cfg_R2_every_getter (bound i : Nat) (within : i < bound) :
    (standaloneCfgR2 bound).getD i 0 = A397655EntryNumber (i + 1) := by
  rw [← List.getElem_eq_getD (h := by rw [standalone_cfg_R2_length]; exact within)]
  simp only [standalone_cfg_R2_complete, List.getElem_map, List.getElem_range]

theorem standalone_cfg_R2_existing_native (bound i : Nat) (within : i < bound) :
    (standaloneCfgR2 bound).getD i 0 = A397655Native (i + 1) := by
  rw [standalone_cfg_R2_every_getter bound i within, a397655_native_export]

theorem standalone_cfg_R2_empty : standaloneCfgR2 0 = [] := rfl

theorem standalone_cfg_R2_singleton : standaloneCfgR2 1 = [1] := rfl

def standaloneCfgExitSequenceTerms (bound : Nat) (name : String) : Option (List Nat) :=
  if name = "labeled_reducible_cfgs_single_sink" then some (standaloneCfgR2 bound) else none

theorem standalone_cfg_R2_literal_name (bound : Nat) :
    standaloneCfgExitSequenceTerms bound "labeled_reducible_cfgs_single_sink" =
      some ((List.range bound).map (fun i => A397655EntryNumber (i + 1))) := by
  rw [standaloneCfgExitSequenceTerms, ite_eq_left rfl, standalone_cfg_R2_complete]

end ReducibleFlow.Formal

