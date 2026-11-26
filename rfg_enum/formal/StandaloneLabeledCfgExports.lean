module
public import StandaloneLabeledCfgExecution

@[expose] public section

/-! Exact three primary selectors of the public standalone PROGRAM. All
tables use the written positive-size order; the other three sequence names
are not part of this projection. -/
namespace ReducibleFlow.Formal

def standaloneCfgR (bound : Nat) : List Nat := (standaloneCfgPrimaryProgram bound).1.map Int.toNat
def standaloneCfgS (bound : Nat) : List Nat := (standaloneCfgPrimaryProgram bound).2.1.map Int.toNat
def standaloneCfgW (bound : Nat) : List Nat := (standaloneCfgPrimaryProgram bound).2.2.map Int.toNat

theorem standalone_cfg_r_complete (bound : Nat) :
    standaloneCfgR bound = (List.range bound).map (fun i => A398465EntryNumber (i + 1)) := by
  rw [standaloneCfgR, standalone_cfg_complete_primary]
  simp only [List.map_map, Function.comp_def, Int.toNat_natCast]

theorem standalone_cfg_s_complete (bound : Nat) :
    standaloneCfgS bound = (List.range bound).map (fun i => A394955EntryNumber (i + 1)) := by
  rw [standaloneCfgS, standalone_cfg_complete_primary]
  simp only [List.map_map, Function.comp_def, Int.toNat_natCast]

theorem standalone_cfg_w_complete (bound : Nat) :
    standaloneCfgW bound = (List.range bound).map (fun i => A397470EntryNumber (i + 1)) := by
  rw [standaloneCfgW, standalone_cfg_complete_primary]
  simp only [List.map_map, Function.comp_def, Int.toNat_natCast]

theorem standalone_cfg_r_length (bound : Nat) : (standaloneCfgR bound).length = bound := by
  rw [standalone_cfg_r_complete, List.length_map, List.length_range]
theorem standalone_cfg_s_length (bound : Nat) : (standaloneCfgS bound).length = bound := by
  rw [standalone_cfg_s_complete, List.length_map, List.length_range]
theorem standalone_cfg_w_length (bound : Nat) : (standaloneCfgW bound).length = bound := by
  rw [standalone_cfg_w_complete, List.length_map, List.length_range]

theorem standalone_cfg_r_getter (bound i : Nat) (bounded : i < bound) :
    (standaloneCfgR bound)[i]'(by rw [standalone_cfg_r_length]; exact bounded) = A398465EntryNumber (i + 1) := by
  simp only [standalone_cfg_r_complete, List.getElem_map, List.getElem_range]
theorem standalone_cfg_s_getter (bound i : Nat) (bounded : i < bound) :
    (standaloneCfgS bound)[i]'(by rw [standalone_cfg_s_length]; exact bounded) = A394955EntryNumber (i + 1) := by
  simp only [standalone_cfg_s_complete, List.getElem_map, List.getElem_range]
theorem standalone_cfg_w_getter (bound i : Nat) (bounded : i < bound) :
    (standaloneCfgW bound)[i]'(by rw [standalone_cfg_w_length]; exact bounded) = A397470EntryNumber (i + 1) := by
  simp only [standalone_cfg_w_complete, List.getElem_map, List.getElem_range]

def standaloneCfgPrimarySequenceTerms (bound : Nat) (name : String) : Option (List Nat) :=
  if name = "labeled_reducible_cfgs" then some (standaloneCfgR bound)
  else if name = "labeled_reducible_single_source" then some (standaloneCfgS bound)
  else if name = "labeled_reducible_strong" then some (standaloneCfgW bound)
  else none

theorem standalone_cfg_r_name (bound : Nat) :
    standaloneCfgPrimarySequenceTerms bound "labeled_reducible_cfgs" =
      some ((List.range bound).map (fun i => A398465EntryNumber (i + 1))) := by
  simp only [standaloneCfgPrimarySequenceTerms, ite_true, standalone_cfg_r_complete]
theorem standalone_cfg_s_name (bound : Nat) :
    standaloneCfgPrimarySequenceTerms bound "labeled_reducible_single_source" =
      some ((List.range bound).map (fun i => A394955EntryNumber (i + 1))) := by
  simp only [standaloneCfgPrimarySequenceTerms, String.reduceEq, ite_false, ite_true, standalone_cfg_s_complete]
theorem standalone_cfg_w_name (bound : Nat) :
    standaloneCfgPrimarySequenceTerms bound "labeled_reducible_strong" =
      some ((List.range bound).map (fun i => A397470EntryNumber (i + 1))) := by
  simp only [standaloneCfgPrimarySequenceTerms, String.reduceEq, ite_false, ite_true, standalone_cfg_w_complete]

/-- The public strong wrapper's zero branch and literal third-output n-1
getter. The default is never reached for a positive size. -/
def standaloneCfgStrongCount (n : Nat) : Nat :=
  if n = 0 then 1 else (standaloneCfgW n).getD (n - 1) 0

theorem standalone_cfg_strong_count_export (n : Nat) :
    standaloneCfgStrongCount n = A397470EntryNumber n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (standaloneCfgW (n + 1)).getD ((n + 1) - 1) 0 = A397470EntryNumber (n + 1)
    have bounded : (n + 1) - 1 < (standaloneCfgW (n + 1)).length := by
      rw [standalone_cfg_w_length]
      omega
    rw [← List.getElem_eq_getD (h := bounded) 0]
    simpa only [Nat.add_sub_cancel] using standalone_cfg_w_getter (n + 1) n (by omega)

theorem standalone_cfg_strong_count_core_export (n : Nat) :
    standaloneCfgStrongCount n = A397470Native n := by
  rw [standalone_cfg_strong_count_export, a397470_native_export]

end ReducibleFlow.Formal

