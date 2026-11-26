module
public import StandaloneValidHeaderElectionCachedQuery

@[expose] public section

/-! Arbitrary successful/failed raw count requests derive the own cache
and callback models; failed nonzero modes leave every state unchanged.
All own keys survive and every successful requested final cell is exact. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderElectionCountRequests : List StandaloneValidHeaderElectionCountKey →
    StandaloneValidHeaderElectionCountCaches → List (Except String Int) × StandaloneValidHeaderElectionCountCaches
  | [], caches => ([], caches)
  | key :: keys, caches =>
    let first := standaloneValidHeaderElectionCountQuery key.fst key.snd caches
    let later := standaloneValidHeaderElectionCountRequests keys first.snd
    (first.fst :: later.fst, later.snd)

theorem standalone_valid_header_election_count_requests_models (keys : List StandaloneValidHeaderElectionCountKey)
    (caches : StandaloneValidHeaderElectionCountCaches) (models : StandaloneValidHeaderElectionCountCachesModels caches) :
    (standaloneValidHeaderElectionCountRequests keys caches).fst =
        keys.map (fun key => standaloneValidHeaderElectionRawExpected key.fst key.snd) ∧
      StandaloneValidHeaderElectionCountCachesModels (standaloneValidHeaderElectionCountRequests keys caches).snd := by
  induction keys generalizing caches with
  | nil => exact ⟨rfl, models⟩
  | cons key keys ih =>
    have first := standalone_valid_header_election_count_query_models key.fst key.snd caches models
    have later := ih _ first.2
    exact ⟨by change _ :: _ = _; rw [first.1, later.1]; rfl, later.2⟩

theorem standalone_valid_header_election_count_cold_requests (keys : List StandaloneValidHeaderElectionCountKey) :
    (standaloneValidHeaderElectionCountRequests keys standaloneValidHeaderElectionCountInitial).fst =
        keys.map (fun key => standaloneValidHeaderElectionRawExpected key.fst key.snd) ∧
      StandaloneValidHeaderElectionCountCachesModels (standaloneValidHeaderElectionCountRequests keys standaloneValidHeaderElectionCountInitial).snd :=
  standalone_valid_header_election_count_requests_models keys _ standalone_valid_header_election_count_initial_models

theorem standalone_valid_header_election_count_requests_retains (keys : List StandaloneValidHeaderElectionCountKey)
    (caches : StandaloneValidHeaderElectionCountCaches) :
    StandaloneValidHeaderScalarRetains caches.fst (standaloneValidHeaderElectionCountRequests keys caches).snd.fst := by
  induction keys generalizing caches with
  | nil => exact standalone_valid_header_scalar_retains_refl _
  | cons key keys ih =>
    exact standalone_valid_header_scalar_retains_trans _ _ _
      (standalone_valid_header_election_count_query_retains key.fst key.snd caches) (ih _)

theorem standalone_valid_header_election_count_history_lookup (keys : List StandaloneValidHeaderElectionCountKey)
    (caches : StandaloneValidHeaderElectionCountCaches) (models : StandaloneValidHeaderElectionCountCachesModels caches)
    (key : StandaloneValidHeaderElectionCountKey) (member : key ∈ keys) (value : Int)
    (success : standaloneValidHeaderElectionRawExpected key.fst key.snd = .ok value) :
    (standaloneValidHeaderElectionCountRequests keys caches).snd.fst.lookup key = some value := by
  induction keys generalizing caches with
  | nil => cases member
  | cons first keys ih =>
    have current := standalone_valid_header_election_count_query_models first.fst first.snd caches models
    rcases List.mem_cons.mp member with equal | later
    · subst key
      have result := current.1.trans success
      have parent := standalone_valid_header_election_count_query_parent first.fst first.snd caches value result
      have present : first ∈ (standaloneValidHeaderElectionCountQuery first.fst first.snd caches).snd.fst.map Prod.fst := by
        obtain ⟨before, after, same, _⟩ := List.lookup_eq_some_iff.mp parent
        rw [same]
        simp
      have retained := standalone_valid_header_election_count_requests_retains keys _ first present
      have valid := (standalone_valid_header_election_count_requests_models keys _ current.2).2
      change (standaloneValidHeaderElectionCountRequests keys (standaloneValidHeaderElectionCountQuery first.fst first.snd caches).snd).snd.fst.lookup first = _
      cases found : (standaloneValidHeaderElectionCountRequests keys (standaloneValidHeaderElectionCountQuery first.fst first.snd caches).snd).snd.fst.lookup first with
      | some stored =>
        have correct := standalone_valid_header_election_count_memo_lookup _ valid.1 first stored found
        have same := Except.ok.inj (correct.symm.trans success)
        rw [same]
      | none =>
        obtain ⟨entry, old, same⟩ := List.mem_map.mp retained
        have absent := List.lookup_eq_none_iff.mp found entry old
        simp only [same, bne_self_eq_false] at absent
        cases absent
    · exact ih _ current.2 later

theorem standalone_valid_header_election_count_cached_errors_impossible (caches : StandaloneValidHeaderElectionCountCaches)
    (models : StandaloneValidHeaderElectionCountCachesModels caches) (n : Int) (mode : String)
    (error : standaloneValidHeaderElectionRawExpected n mode = .error mode) : caches.fst.lookup (n, mode) = none := by
  cases found : caches.fst.lookup (n, mode) with
  | none => rfl
  | some value =>
    have correct := standalone_valid_header_election_count_memo_lookup caches.fst models.1 (n, mode) value found
    rw [error] at correct
    cases correct

end ReducibleFlow.Formal

