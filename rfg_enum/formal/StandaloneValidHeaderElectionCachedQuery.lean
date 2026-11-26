module
public import StandaloneValidHeaderElectionCacheState

@[expose] public section

/-! Actual count OWN hit before the raw body; successful misses store,
failed misses do not. The body executes actual prepared arrays and local
B2/D2 calls, never the mathematical count model. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderElectionCountQuery (n : Int) (mode : String)
    (caches : StandaloneValidHeaderElectionCountCaches) : Except String Int × StandaloneValidHeaderElectionCountCaches :=
  match caches.fst.lookup (n, mode) with
  | some value => (.ok value, caches)
  | none =>
    let result := standaloneValidHeaderElectionRawBody n mode caches.snd
    match result.fst with
    | .error payload => (.error payload, (caches.fst, result.snd))
    | .ok value => (.ok value, (standaloneValidHeaderScalarStore (n, mode) value caches.fst, result.snd))

theorem standalone_valid_header_election_count_query_models (n : Int) (mode : String)
    (caches : StandaloneValidHeaderElectionCountCaches) (models : StandaloneValidHeaderElectionCountCachesModels caches) :
    (standaloneValidHeaderElectionCountQuery n mode caches).fst = standaloneValidHeaderElectionRawExpected n mode ∧
      StandaloneValidHeaderElectionCountCachesModels (standaloneValidHeaderElectionCountQuery n mode caches).snd := by
  cases found : caches.fst.lookup (n, mode) with
  | some value =>
    rw [standaloneValidHeaderElectionCountQuery, found]
    exact ⟨(standalone_valid_header_election_count_memo_lookup caches.fst models.1 (n, mode) value found).symm, models⟩
  | none =>
    have body := standalone_valid_header_election_raw_body_models n mode caches.snd models.2
    rw [standaloneValidHeaderElectionCountQuery, found]
    dsimp only
    cases outcome : (standaloneValidHeaderElectionRawBody n mode caches.snd).fst with
    | error payload =>
      have correct := body.1.symm.trans outcome
      rw [correct]
      exact ⟨rfl, models.1, body.2⟩
    | ok value =>
      have correct := body.1.symm.trans outcome
      rw [correct]
      exact ⟨rfl, standalone_valid_header_election_count_store_models caches.fst models.1 (n, mode) value correct, body.2⟩

theorem standalone_valid_header_election_count_query_cold (n : Int) (mode : String) :
    (standaloneValidHeaderElectionCountQuery n mode standaloneValidHeaderElectionCountInitial).fst = standaloneValidHeaderElectionRawExpected n mode ∧
      StandaloneValidHeaderElectionCountCachesModels (standaloneValidHeaderElectionCountQuery n mode standaloneValidHeaderElectionCountInitial).snd :=
  standalone_valid_header_election_count_query_models n mode _ standalone_valid_header_election_count_initial_models

theorem standalone_valid_header_election_count_query_hit (n : Int) (mode : String)
    (caches : StandaloneValidHeaderElectionCountCaches) (value : Int) (found : caches.fst.lookup (n, mode) = some value) :
    standaloneValidHeaderElectionCountQuery n mode caches = (.ok value, caches) := by
  rw [standaloneValidHeaderElectionCountQuery, found]

theorem standalone_valid_header_election_count_query_parent (n : Int) (mode : String)
    (caches : StandaloneValidHeaderElectionCountCaches) (value : Int)
    (success : (standaloneValidHeaderElectionCountQuery n mode caches).fst = .ok value) :
    (standaloneValidHeaderElectionCountQuery n mode caches).snd.fst.lookup (n, mode) = some value := by
  cases found : caches.fst.lookup (n, mode) with
  | some stored =>
    rw [standalone_valid_header_election_count_query_hit n mode caches stored found] at success ⊢
    exact found.trans (congrArg some (Except.ok.inj success))
  | none =>
    simp only [standaloneValidHeaderElectionCountQuery, found] at success ⊢
    cases outcome : (standaloneValidHeaderElectionRawBody n mode caches.snd).fst with
    | error payload => simp only [outcome] at success; cases success
    | ok stored =>
      simp only [outcome] at success ⊢
      exact standalone_valid_header_scalar_store_getter _ _ stored |>.trans (congrArg some (Except.ok.inj success))

theorem standalone_valid_header_election_count_query_repeat (n : Int) (mode : String)
    (caches : StandaloneValidHeaderElectionCountCaches) (value : Int)
    (success : (standaloneValidHeaderElectionCountQuery n mode caches).fst = .ok value) :
    standaloneValidHeaderElectionCountQuery n mode (standaloneValidHeaderElectionCountQuery n mode caches).snd =
      standaloneValidHeaderElectionCountQuery n mode caches := by
  rw [standalone_valid_header_election_count_query_hit n mode _ value
    (standalone_valid_header_election_count_query_parent n mode caches value success)]
  exact Prod.ext success.symm rfl

theorem standalone_valid_header_election_count_query_retains (n : Int) (mode : String)
    (caches : StandaloneValidHeaderElectionCountCaches) :
    StandaloneValidHeaderScalarRetains caches.fst (standaloneValidHeaderElectionCountQuery n mode caches).snd.fst := by
  cases found : caches.fst.lookup (n, mode) with
  | some value => rw [standalone_valid_header_election_count_query_hit n mode caches value found]; exact standalone_valid_header_scalar_retains_refl _
  | none =>
    rw [standaloneValidHeaderElectionCountQuery, found]
    dsimp only
    cases outcome : (standaloneValidHeaderElectionRawBody n mode caches.snd).fst with
    | error payload => exact standalone_valid_header_scalar_retains_refl _
    | ok value => exact fun key member => standalone_valid_header_scalar_store_keeps_key caches.fst (n, mode) key value member

theorem standalone_valid_header_election_count_query_invalid_uncached (n : Int) (nonzero : n ≠ 0) (mode : String)
    (invalid : standaloneValidHeaderElectionParseMode mode = none) (caches : StandaloneValidHeaderElectionCountCaches)
    (models : StandaloneValidHeaderElectionCountCachesModels caches) :
    standaloneValidHeaderElectionCountQuery n mode caches = (.error mode, caches) := by
  cases found : caches.fst.lookup (n, mode) with
  | none => rw [standaloneValidHeaderElectionCountQuery, found, standalone_valid_header_election_raw_body_invalid n nonzero mode invalid caches.snd]
  | some value =>
    have correct := standalone_valid_header_election_count_memo_lookup caches.fst models.1 (n, mode) value found
    rw [standaloneValidHeaderElectionRawExpected, ite_eq_right nonzero, invalid] at correct
    cases correct

theorem standalone_valid_header_election_count_query_zero_all_modes (mode : String) :
    standaloneValidHeaderElectionCountQuery 0 mode standaloneValidHeaderElectionCountInitial =
      (.ok 1, ([( (0, mode), 1)], standaloneValidHeaderElectionCallbackInitial)) := rfl

end ReducibleFlow.Formal

