module
public import StandaloneValidHeaderElectionD2Persistence

@[expose] public section

/-! Literal seeded or previously warmed D2/B2 request histories derive
both full count models, retain all keys, and expose final requested cells. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderElectionD2Requests (ordinary correction : Nat → Int) :
    List StandaloneValidHeaderElectionB2Key → StandaloneValidHeaderElectionD2Caches → List Int × StandaloneValidHeaderElectionD2Caches
  | [], caches => ([], caches)
  | key :: keys, caches =>
    let first := standaloneValidHeaderElectionD2Query ordinary correction key caches
    let later := standaloneValidHeaderElectionD2Requests ordinary correction keys first.snd
    (first.fst :: later.fst, later.snd)

theorem standalone_valid_header_election_d2_requests_models (ordinary correction : Nat → Int)
    (keys : List StandaloneValidHeaderElectionB2Key) (caches : StandaloneValidHeaderElectionD2Caches)
    (models : StandaloneValidHeaderElectionD2Models ordinary correction caches) :
    (standaloneValidHeaderElectionD2Requests ordinary correction keys caches).fst =
        keys.map (standaloneValidHeaderElectionD2Value ordinary correction) ∧
      StandaloneValidHeaderElectionD2Models ordinary correction (standaloneValidHeaderElectionD2Requests ordinary correction keys caches).snd := by
  induction keys generalizing caches with
  | nil => exact ⟨rfl, models⟩
  | cons key keys ih =>
    have first := standalone_valid_header_election_d2_query_models ordinary correction key caches models
    have later := ih _ first.2
    exact ⟨by change _ :: _ = _; rw [first.1, later.1]; rfl, later.2⟩

theorem standalone_valid_header_election_d2_seeded_requests (ordinary correction : Nat → Int)
    (keys : List StandaloneValidHeaderElectionB2Key) :
    (standaloneValidHeaderElectionD2Requests ordinary correction keys standaloneValidHeaderElectionD2Initial).fst =
        keys.map (standaloneValidHeaderElectionD2Value ordinary correction) ∧
      StandaloneValidHeaderElectionD2Models ordinary correction
        (standaloneValidHeaderElectionD2Requests ordinary correction keys standaloneValidHeaderElectionD2Initial).snd :=
  standalone_valid_header_election_d2_requests_models ordinary correction keys _ (standalone_valid_header_election_d2_initial_models ordinary correction)

theorem standalone_valid_header_election_d2_requests_retains (ordinary correction : Nat → Int)
    (keys : List StandaloneValidHeaderElectionB2Key) (caches : StandaloneValidHeaderElectionD2Caches) :
    StandaloneValidHeaderElectionD2Retains caches (standaloneValidHeaderElectionD2Requests ordinary correction keys caches).snd := by
  induction keys generalizing caches with
  | nil => exact standalone_valid_header_election_d2_retains_refl caches
  | cons key keys ih =>
    exact standalone_valid_header_election_d2_retains_trans caches _ _
      (standalone_valid_header_election_d2_query_retains ordinary correction key caches) (ih _)

theorem standalone_valid_header_election_d2_history_lookup (ordinary correction : Nat → Int)
    (keys : List StandaloneValidHeaderElectionB2Key) (caches : StandaloneValidHeaderElectionD2Caches)
    (models : StandaloneValidHeaderElectionD2Models ordinary correction caches)
    (key : StandaloneValidHeaderElectionB2Key) (member : key ∈ keys) :
    (standaloneValidHeaderElectionD2Requests ordinary correction keys caches).snd.fst.lookup key =
      some (standaloneValidHeaderElectionD2Value ordinary correction key) := by
  induction keys generalizing caches with
  | nil => cases member
  | cons first keys ih =>
    have current := standalone_valid_header_election_d2_query_models ordinary correction first caches models
    rcases List.mem_cons.mp member with equal | later
    · subst key
      have parent := standalone_valid_header_election_d2_query_parent ordinary correction first caches
      rw [current.1] at parent
      have present : first ∈ (standaloneValidHeaderElectionD2Query ordinary correction first caches).snd.fst.map Prod.fst := by
        obtain ⟨before, after, same, _⟩ := List.lookup_eq_some_iff.mp parent
        rw [same]
        simp
      have retained := (standalone_valid_header_election_d2_requests_retains ordinary correction keys _).1 first present
      have valid := (standalone_valid_header_election_d2_requests_models ordinary correction keys _ current.2).2
      cases found : (standaloneValidHeaderElectionD2Requests ordinary correction keys
          (standaloneValidHeaderElectionD2Query ordinary correction first caches).snd).snd.fst.lookup first with
      | some value =>
        have correct := standalone_valid_header_scalar_lookup _ _ valid.1.1 first value found
        change (standaloneValidHeaderElectionD2Requests ordinary correction keys
          (standaloneValidHeaderElectionD2Query ordinary correction first caches).snd).snd.fst.lookup first = _
        rw [found, correct]
      | none =>
        obtain ⟨entry, old, same⟩ := List.mem_map.mp retained
        have absent := List.lookup_eq_none_iff.mp found entry old
        simp only [same, bne_self_eq_false] at absent
        cases absent
    · exact ih _ current.2 later

theorem standalone_valid_header_election_d2_seeded_native (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) :
    (standaloneValidHeaderElectionD2Query ordinary correction key standaloneValidHeaderElectionD2Initial).fst =
      signedColoredAcyclicInventoryTable ordinary correction key.fst key.snd.fst key.snd.snd ∧
      StandaloneValidHeaderElectionD2Models ordinary correction
        (standaloneValidHeaderElectionD2Query ordinary correction key standaloneValidHeaderElectionD2Initial).snd :=
  ⟨standalone_valid_header_election_d2_query_native ordinary correction key _
      (standalone_valid_header_election_d2_initial_models ordinary correction),
    (standalone_valid_header_election_d2_query_models ordinary correction key _
      (standalone_valid_header_election_d2_initial_models ordinary correction)).2⟩

end ReducibleFlow.Formal

