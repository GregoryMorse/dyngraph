module
public import StandaloneValidHeaderElectionCallbacks
public import StandaloneLabeledCfgWholeProgram

@[expose] public section

/-! Actual third-output W and source c/ch comprehensions. Only proved
in-range positive reads bind the original kernels; source zero sentinels
remain zero and are not silently replaced by kernel empty values. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderElectionW (bound : Nat) : List Int :=
  (standaloneCfgSixSource bound).getD 2 []

theorem standalone_valid_header_election_W_models (bound : Nat) :
    standaloneValidHeaderElectionW bound = (List.range bound).map (fun i => (StrongRootNumber (i + 1) : Int)) := by
  change (List.range bound).map (fun i => standaloneCfgProgramState bound (.strong (i + 1))) = _
  apply List.map_congr_left
  intro i member
  rw [standalone_cfg_program_state_exact bound (.strong (i + 1)) (by have limits := List.mem_range.mp member; exact show i + 1 ≤ bound by omega)]
  rfl

theorem standalone_valid_header_election_W_length (bound : Nat) :
    (standaloneValidHeaderElectionW bound).length = bound := by
  rw [standalone_valid_header_election_W_models, List.length_map, List.length_range]

theorem standalone_valid_header_election_W_read (bound m : Nat) (positive : 0 < m) (within : m ≤ bound) :
    (standaloneValidHeaderElectionW bound).getD (m - 1) 0 = (StrongRootNumber m : Int) := by
  rw [standalone_valid_header_election_W_models]
  rw [← List.getElem_eq_getD (h := by simp only [List.length_map, List.length_range]; omega) 0,
    List.getElem_map, List.getElem_range, Nat.sub_add_cancel (by omega)]

def standaloneValidHeaderElectionC (bound : Nat) : List Int :=
  0 :: (List.range' 1 bound).map (fun (m : Nat) => if m = 1 then 1 else (m : Int) * (standaloneValidHeaderElectionW bound).getD (m - 1) 0)

def standaloneValidHeaderElectionCh (bound : Nat) (vmode c : List Int) : List Int :=
  0 :: (List.range' 1 bound).map (fun m => vmode.getD m 0 - c.getD m 0)

theorem standalone_valid_header_election_positive_array_read (bound m : Nat) (value : Nat → Int)
    (positive : 0 < m) (within : m ≤ bound) :
    (0 :: (List.range bound).map (fun i => value (i + 1))).getD m 0 = value m := by
  cases m with
  | zero => omega
  | succ m =>
    rw [List.getD_cons_succ, ← List.getElem_eq_getD (h := by simp only [List.length_map, List.length_range]; omega) 0,
      List.getElem_map, List.getElem_range]

theorem standalone_valid_header_election_C_models (bound : Nat) :
    standaloneValidHeaderElectionC bound = 0 :: (List.range bound).map (fun i => electionUnmarkedBlockKernel (i + 1)) := by
  rw [standaloneValidHeaderElectionC, List.range'_eq_map_range, List.map_map]
  apply congrArg (List.cons 0)
  apply List.map_congr_left
  intro i member
  have within := List.mem_range.mp member
  dsimp only [Function.comp_def]
  by_cases unit : 1 + i = 1
  · rw [ite_eq_left unit, show i + 1 = 1 by omega, electionUnmarkedBlockKernel, strong_root_number_one]
    rfl
  · rw [ite_eq_right unit, standalone_valid_header_election_W_read bound (1 + i) (by omega) (by omega)]
    simp only [electionUnmarkedBlockKernel, Int.natCast_mul, Nat.add_comm 1]

theorem standalone_valid_header_election_C_read (bound m : Nat) (positive : 0 < m) (within : m ≤ bound) :
    (standaloneValidHeaderElectionC bound).getD m 0 = electionUnmarkedBlockKernel m := by
  rw [standalone_valid_header_election_C_models]
  exact standalone_valid_header_election_positive_array_read bound m _ positive within

theorem standalone_valid_header_election_vmode_read (mode : ElectionMode) (bound m : Nat)
    (positive : 0 < m) (within : m ≤ bound) (state : StandaloneValidHeaderElectionCallbackCaches)
    (models : StandaloneValidHeaderElectionCallbackModels state) :
    (standaloneValidHeaderElectionVmode mode bound state).fst.getD m 0 = (StrongElectionKernelNumber mode m : Int) := by
  rw [(standalone_valid_header_election_vmode_models mode bound state models).1]
  exact standalone_valid_header_election_positive_array_read bound m (fun k => (StrongElectionKernelNumber mode k : Int)) positive within

theorem standalone_valid_header_election_Ch_models (mode : ElectionMode) (bound : Nat)
    (state : StandaloneValidHeaderElectionCallbackCaches) (models : StandaloneValidHeaderElectionCallbackModels state) :
    standaloneValidHeaderElectionCh bound (standaloneValidHeaderElectionVmode mode bound state).fst (standaloneValidHeaderElectionC bound) =
      0 :: (List.range bound).map (fun i => electionMarkedBlockKernel mode (i + 1)) := by
  rw [standaloneValidHeaderElectionCh, List.range'_eq_map_range, List.map_map]
  apply congrArg (List.cons 0)
  apply List.map_congr_left
  intro i member
  have within := List.mem_range.mp member
  dsimp only [Function.comp_def]
  rw [standalone_valid_header_election_vmode_read mode bound (1 + i) (by omega) (by omega) state models,
    standalone_valid_header_election_C_read bound (1 + i) (by omega) (by omega)]
  simp only [electionMarkedBlockKernel, Nat.add_comm 1]

structure StandaloneValidHeaderElectionPrepared where
  vmode : List Int
  W : List Int
  ordinary : List Int
  correction : List Int
  caches : StandaloneValidHeaderElectionCallbackCaches

def standaloneValidHeaderElectionPrepare (mode : ElectionMode) (bound : Nat)
    (state : StandaloneValidHeaderElectionCallbackCaches) : StandaloneValidHeaderElectionPrepared :=
  let vm := standaloneValidHeaderElectionVmode mode bound state
  let W := standaloneValidHeaderElectionW bound
  let c := standaloneValidHeaderElectionC bound
  let ch := standaloneValidHeaderElectionCh bound vm.fst c
  ⟨vm.fst, W, c, ch, vm.snd⟩

theorem standalone_valid_header_election_prepared_models (mode : ElectionMode) (bound : Nat)
    (state : StandaloneValidHeaderElectionCallbackCaches) (models : StandaloneValidHeaderElectionCallbackModels state) :
    StandaloneValidHeaderElectionCallbackModels (standaloneValidHeaderElectionPrepare mode bound state).caches ∧
      (standaloneValidHeaderElectionPrepare mode bound state).ordinary = 0 :: (List.range bound).map (fun i => electionUnmarkedBlockKernel (i + 1)) ∧
      (standaloneValidHeaderElectionPrepare mode bound state).correction = 0 :: (List.range bound).map (fun i => electionMarkedBlockKernel mode (i + 1)) :=
  ⟨(standalone_valid_header_election_vmode_models mode bound state models).2,
    standalone_valid_header_election_C_models bound, standalone_valid_header_election_Ch_models mode bound state models⟩

theorem standalone_valid_header_election_prepared_lengths (mode : ElectionMode) (bound : Nat)
    (state : StandaloneValidHeaderElectionCallbackCaches) (models : StandaloneValidHeaderElectionCallbackModels state) :
    (standaloneValidHeaderElectionPrepare mode bound state).vmode.length = bound + 1 ∧
      (standaloneValidHeaderElectionPrepare mode bound state).W.length = bound ∧
      (standaloneValidHeaderElectionPrepare mode bound state).ordinary.length = bound + 1 ∧
      (standaloneValidHeaderElectionPrepare mode bound state).correction.length = bound + 1 := by
  have vm := (standalone_valid_header_election_vmode_models mode bound state models).1
  have prep := standalone_valid_header_election_prepared_models mode bound state models
  exact ⟨by change (standaloneValidHeaderElectionVmode mode bound state).fst.length = _; rw [vm, List.length_cons, List.length_map, List.length_range],
    standalone_valid_header_election_W_length bound,
    by rw [prep.2.1, List.length_cons, List.length_map, List.length_range],
    by rw [prep.2.2, List.length_cons, List.length_map, List.length_range]⟩

theorem standalone_valid_header_election_prepared_reads (mode : ElectionMode) (bound m : Nat)
    (positive : 0 < m) (within : m ≤ bound) (state : StandaloneValidHeaderElectionCallbackCaches)
    (models : StandaloneValidHeaderElectionCallbackModels state) :
    (standaloneValidHeaderElectionPrepare mode bound state).ordinary.getD m 0 = electionUnmarkedBlockKernel m ∧
      (standaloneValidHeaderElectionPrepare mode bound state).correction.getD m 0 = electionMarkedBlockKernel mode m := by
  have prep := standalone_valid_header_election_prepared_models mode bound state models
  rw [prep.2.1, prep.2.2]
  exact ⟨standalone_valid_header_election_positive_array_read bound m _ positive within,
    standalone_valid_header_election_positive_array_read bound m _ positive within⟩

theorem standalone_valid_header_election_prepared_zero_sentinels (mode : ElectionMode) (bound : Nat)
    (state : StandaloneValidHeaderElectionCallbackCaches) :
    (standaloneValidHeaderElectionPrepare mode bound state).vmode.getD 0 0 = 0 ∧
      (standaloneValidHeaderElectionPrepare mode bound state).ordinary.getD 0 0 = 0 ∧
      (standaloneValidHeaderElectionPrepare mode bound state).correction.getD 0 0 = 0 := by
  exact ⟨rfl, rfl, rfl⟩

end ReducibleFlow.Formal

