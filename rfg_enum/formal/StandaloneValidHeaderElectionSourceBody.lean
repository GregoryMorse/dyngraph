module
public import StandaloneValidHeaderElectionArrays
public import StandaloneValidHeaderElectionReaders
public import ElectionAcyclicArithmetic

@[expose] public section

/-! Actual prepared arrays, ordered final D2 queries and filtered sum for
BOTH election modes. Cache misses execute the actual numerical body;
positive coefficient-reader equality is derived from source preparation.
The decorator's own global cache and string/error selectors are separate. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderElectionProfiles (n : Nat) : List StandaloneValidHeaderElectionB2Key :=
  (List.range (n + 1)).flatMap (fun ku =>
    ((List.range (n + 1)).filter (fun km => decide (1 ≤ ku + km ∧ ku + km ≤ n))).map (fun km => (n, ku, km)))

theorem standalone_valid_header_election_profiles_vertices (n : Nat)
    (key : StandaloneValidHeaderElectionB2Key) (member : key ∈ standaloneValidHeaderElectionProfiles n) : key.fst = n := by
  obtain ⟨ku, _, selected⟩ := List.mem_flatMap.mp member
  obtain ⟨km, _, same⟩ := List.mem_map.mp selected
  exact congrArg Prod.fst same.symm

theorem standalone_valid_header_election_profile_filter (mode : ElectionMode) (n ku : Nat) (positive : 0 < n)
    (indices : List Nat) :
    ((indices.filter (fun km => decide (1 ≤ ku + km ∧ ku + km ≤ n))).map (fun km => electionAcyclicTable mode n ku km)).sum =
      (indices.map (fun km => electionAcyclicTable mode n ku km)).sum := by
  induction indices with
  | nil => rfl
  | cons km indices ih =>
    by_cases selected : 1 ≤ ku + km ∧ ku + km ≤ n
    · have guard : decide (1 ≤ ku + km ∧ ku + km ≤ n) = true := by simp [selected]
      simp only [List.filter_cons, guard, ite_true, List.map_cons, List.sum_cons, ih]
    · have zero : electionAcyclicTable mode n ku km = 0 := by
        by_cases empty : ku + km = 0
        · have first : ku = 0 := by omega
          have second : km = 0 := by omega
          rw [first, second]
          exact election_acyclic_table_nonempty_no_blocks mode n positive
        · exact election_acyclic_table_above_bound mode n ku km (by omega)
      simp only [List.filter_cons, selected, decide_false, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons, zero, Int.zero_add, ih]

theorem standalone_valid_header_election_profile_flat_sum (indices : List Nat)
    (rows : Nat → List StandaloneValidHeaderElectionB2Key) (value : StandaloneValidHeaderElectionB2Key → Int) :
    ((indices.flatMap rows).map value).sum = (indices.map (fun k => ((rows k).map value).sum)).sum := by
  induction indices with
  | nil => rfl
  | cons k indices ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

theorem standalone_valid_header_election_profile_sum (mode : ElectionMode) (n : Nat) (positive : 0 < n) :
    ((standaloneValidHeaderElectionProfiles n).map (fun key => electionAcyclicTable mode key.fst key.snd.fst key.snd.snd)).sum =
      (ElectionGraphNumber mode n : Int) := by
  rw [standaloneValidHeaderElectionProfiles, standalone_valid_header_election_profile_flat_sum,
    actual_election_acyclic_table_sum mode n, standalone_cfg_prefix_as_range]
  apply congrArg List.sum
  apply List.map_congr_left
  intro ku _
  simp only [List.map_map, Function.comp_def]
  rw [standalone_valid_header_election_profile_filter mode n ku positive, standalone_cfg_prefix_as_range]

def standaloneValidHeaderElectionPreparedRequests (bound : Nat)
    (prepared : StandaloneValidHeaderElectionPrepared) : List Int × StandaloneValidHeaderElectionD2Caches :=
  standaloneValidHeaderElectionD2Requests (fun m => prepared.ordinary.getD m 0)
    (fun m => prepared.correction.getD m 0) (standaloneValidHeaderElectionProfiles bound) standaloneValidHeaderElectionD2Initial

theorem standalone_valid_header_election_prepared_requests_exact (mode : ElectionMode) (bound : Nat)
    (state : StandaloneValidHeaderElectionCallbackCaches) (models : StandaloneValidHeaderElectionCallbackModels state) :
    standaloneValidHeaderElectionPreparedRequests bound (standaloneValidHeaderElectionPrepare mode bound state) =
      standaloneValidHeaderElectionD2Requests electionUnmarkedBlockKernel (electionMarkedBlockKernel mode)
        (standaloneValidHeaderElectionProfiles bound) standaloneValidHeaderElectionD2Initial := by
  exact standalone_valid_header_election_d2_requests_readers electionUnmarkedBlockKernel (electionMarkedBlockKernel mode) _ _ bound
    (fun m positive within => standalone_valid_header_election_prepared_reads mode bound m positive within state models)
    (standaloneValidHeaderElectionProfiles bound)
    (fun key member => by rw [standalone_valid_header_election_profiles_vertices bound key member]; exact Nat.le_refl _) _

theorem standalone_valid_header_election_prepared_requests_models (mode : ElectionMode) (bound : Nat)
    (state : StandaloneValidHeaderElectionCallbackCaches) (models : StandaloneValidHeaderElectionCallbackModels state) :
    (standaloneValidHeaderElectionPreparedRequests bound (standaloneValidHeaderElectionPrepare mode bound state)).fst =
        (standaloneValidHeaderElectionProfiles bound).map (fun key => electionAcyclicTable mode key.fst key.snd.fst key.snd.snd) ∧
      StandaloneValidHeaderElectionD2Models electionUnmarkedBlockKernel (electionMarkedBlockKernel mode)
        (standaloneValidHeaderElectionPreparedRequests bound (standaloneValidHeaderElectionPrepare mode bound state)).snd := by
  rw [standalone_valid_header_election_prepared_requests_exact mode bound state models]
  have actual := standalone_valid_header_election_d2_seeded_requests electionUnmarkedBlockKernel (electionMarkedBlockKernel mode)
    (standaloneValidHeaderElectionProfiles bound)
  constructor
  · rw [actual.1]
    apply List.map_congr_left
    intro key _
    exact (election_acyclic_table_exact mode key.fst key.snd.fst key.snd.snd).symm
  · exact actual.2

def standaloneValidHeaderElectionCompute (mode : ElectionMode) (n : Nat)
    (state : StandaloneValidHeaderElectionCallbackCaches) : Int × StandaloneValidHeaderElectionCallbackCaches :=
  let prepared := standaloneValidHeaderElectionPrepare mode n state
  let result := standaloneValidHeaderElectionPreparedRequests n prepared
  (result.fst.sum, prepared.caches)

theorem standalone_valid_header_election_compute_models (mode : ElectionMode) (n : Nat) (positive : 0 < n)
    (state : StandaloneValidHeaderElectionCallbackCaches) (models : StandaloneValidHeaderElectionCallbackModels state) :
    (standaloneValidHeaderElectionCompute mode n state).fst = (ElectionGraphNumber mode n : Int) ∧
      StandaloneValidHeaderElectionCallbackModels (standaloneValidHeaderElectionCompute mode n state).snd := by
  have actual := standalone_valid_header_election_prepared_requests_models mode n state models
  constructor
  · change (standaloneValidHeaderElectionPreparedRequests n (standaloneValidHeaderElectionPrepare mode n state)).fst.sum = _
    rw [actual.1]
    exact standalone_valid_header_election_profile_sum mode n positive
  · exact (standalone_valid_header_election_prepared_models mode n state models).1

def standaloneValidHeaderElectionCountBody (mode : ElectionMode) (n : Nat)
    (state : StandaloneValidHeaderElectionCallbackCaches) : Int × StandaloneValidHeaderElectionCallbackCaches :=
  if n = 0 then (1, state) else standaloneValidHeaderElectionCompute mode n state

theorem standalone_valid_header_election_count_body_models (mode : ElectionMode) (n : Nat)
    (state : StandaloneValidHeaderElectionCallbackCaches) (models : StandaloneValidHeaderElectionCallbackModels state) :
    (standaloneValidHeaderElectionCountBody mode n state).fst = (ElectionGraphNumber mode n : Int) ∧
      StandaloneValidHeaderElectionCallbackModels (standaloneValidHeaderElectionCountBody mode n state).snd := by
  by_cases empty : n = 0
  · subst n
    rw [standaloneValidHeaderElectionCountBody, ite_eq_left rfl, actual_election_empty_count]
    exact ⟨rfl, models⟩
  · rw [standaloneValidHeaderElectionCountBody, ite_eq_right empty]
    exact standalone_valid_header_election_compute_models mode n (by omega) state models

theorem standalone_valid_header_election_count_body_cold (mode : ElectionMode) (n : Nat) :
    (standaloneValidHeaderElectionCountBody mode n standaloneValidHeaderElectionCallbackInitial).fst = (ElectionGraphNumber mode n : Int) ∧
      StandaloneValidHeaderElectionCallbackModels (standaloneValidHeaderElectionCountBody mode n standaloneValidHeaderElectionCallbackInitial).snd :=
  standalone_valid_header_election_count_body_models mode n _ standalone_valid_header_election_callback_initial_models

theorem standalone_valid_header_election_count_body_zero_no_callbacks (mode : ElectionMode)
    (state : StandaloneValidHeaderElectionCallbackCaches) : standaloneValidHeaderElectionCountBody mode 0 state = (1, state) := rfl

end ReducibleFlow.Formal

