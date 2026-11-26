module
public import StandaloneValidHeaderNoStrongProgram

@[expose] public section

/-! Arbitrary ACTUAL NO-callback histories derive ELEVEN cache models,
whole signed values, no eviction, and both requested scalar cache getters.
No warm cache or native-count oracle is assumed from a source hash. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderNoStrongRequests : List Nat → StandaloneValidHeaderNoStrongCaches →
    List (Option Int) × StandaloneValidHeaderNoStrongCaches
  | [], caches => ([], caches)
  | n :: requests, caches =>
    let first := standaloneValidHeaderNoStrongQuery n caches
    let later := standaloneValidHeaderNoStrongRequests requests first.snd
    (first.fst :: later.fst, later.snd)

theorem standalone_valid_header_no_strong_requests_models (requests : List Nat) (caches : StandaloneValidHeaderNoStrongCaches)
    (models : StandaloneValidHeaderNoStrongModels caches) :
    (standaloneValidHeaderNoStrongRequests requests caches).fst = requests.map (fun n => some (standaloneValidHeaderNoStrongValue n)) ∧
      StandaloneValidHeaderNoStrongModels (standaloneValidHeaderNoStrongRequests requests caches).snd := by
  induction requests generalizing caches with
  | nil => exact ⟨rfl, models⟩
  | cons n requests ih =>
    have first := standalone_valid_header_no_strong_query_models n caches models
    have later := ih _ first.2
    constructor
    · change (standaloneValidHeaderNoStrongQuery n caches).fst ::
        (standaloneValidHeaderNoStrongRequests requests _).fst = _
      rw [first.1, later.1]
      rfl
    · exact later.2

theorem standalone_valid_header_no_strong_cold_requests (requests : List Nat) :
    (standaloneValidHeaderNoStrongRequests requests (([], [], []), ([], [], [], [], [], [], [], []))).fst =
        requests.map (fun n => some (standaloneValidHeaderNoStrongValue n)) ∧
      StandaloneValidHeaderNoStrongModels (standaloneValidHeaderNoStrongRequests requests (([], [], []), ([], [], [], [], [], [], [], []))).snd :=
  standalone_valid_header_no_strong_requests_models requests _ standalone_valid_header_no_strong_empty_models

theorem standalone_valid_header_no_strong_requests_retains (requests : List Nat) (caches : StandaloneValidHeaderNoStrongCaches) :
    StandaloneValidHeaderNoStrongRetains caches (standaloneValidHeaderNoStrongRequests requests caches).snd := by
  induction requests generalizing caches with
  | nil => exact ⟨standalone_valid_header_strong_robinson_retains_refl _,
      fun _ member => member, standalone_valid_header_shared_extends_refl _⟩
  | cons n requests ih =>
    have first := standalone_valid_header_no_strong_query_retains n caches
    have later := ih (standaloneValidHeaderNoStrongQuery n caches).snd
    exact ⟨standalone_valid_header_strong_robinson_retains_trans _ _ _ first.1 later.1,
      fun key member => later.2.1 key (first.2.1 key member),
      standalone_valid_header_shared_extends_trans _ _ _ first.2.2 later.2.2⟩

theorem standalone_valid_header_no_strong_history_strong_present (requests : List Nat)
    (caches : StandaloneValidHeaderNoStrongCaches) (n : Nat) (member : n ∈ requests) :
    n ∈ (standaloneValidHeaderNoStrongRequests requests caches).snd.fst.fst.map Prod.fst := by
  induction requests generalizing caches with
  | nil => cases member
  | cons head requests ih =>
    rcases List.mem_cons.mp member with same | later
    · subst head
      obtain ⟨before, after, shape, _⟩ := List.lookup_eq_some_iff.mp
        (standalone_valid_header_strong_robinson_query_parent n caches.fst)
      have present : n ∈ (standaloneValidHeaderStrongRobinsonQuery n caches.fst).snd.fst.map Prod.fst := by
        apply List.mem_map.mpr
        refine ⟨(n, (standaloneValidHeaderStrongRobinsonQuery n caches.fst).fst), ?_, rfl⟩
        rw [shape]
        simp
      exact (standalone_valid_header_no_strong_requests_retains requests _).1.1 n present
    · exact ih _ later

theorem standalone_valid_header_no_strong_history_strong_lookup (requests : List Nat)
    (caches : StandaloneValidHeaderNoStrongCaches) (models : StandaloneValidHeaderNoStrongModels caches)
    (n : Nat) (member : n ∈ requests) :
    (standaloneValidHeaderNoStrongRequests requests caches).snd.fst.fst.lookup n = some (StrongSimpleNumber n : Int) := by
  have valid := (standalone_valid_header_no_strong_requests_models requests caches models).2.1.1
  have present := standalone_valid_header_no_strong_history_strong_present requests caches n member
  cases found : (standaloneValidHeaderNoStrongRequests requests caches).snd.fst.fst.lookup n with
  | some value => exact congrArg some (standalone_valid_header_scalar_lookup _ _ valid n value found)
  | none =>
    obtain ⟨entry, inside, same⟩ := List.mem_map.mp present
    have different := (List.lookup_eq_none_iff.mp found) entry inside
    rw [same] at different
    simp only [bne_self_eq_false] at different
    cases different

theorem standalone_valid_header_no_strong_history_some_present (requests : List Nat)
    (caches : StandaloneValidHeaderNoStrongCaches) (models : StandaloneValidHeaderNoStrongModels caches)
    (n : Nat) (member : n ∈ requests) :
    (n, "some") ∈ (standaloneValidHeaderNoStrongRequests requests caches).snd.snd.fst.map Prod.fst := by
  induction requests generalizing caches with
  | nil => cases member
  | cons head requests ih =>
    have first := standalone_valid_header_no_strong_query_models head caches models
    rcases List.mem_cons.mp member with same | later
    · subst head
      have result := (standalone_valid_header_strong_some_cached_query_models n caches.snd models.2).1
      obtain ⟨before, after, shape, _⟩ := List.lookup_eq_some_iff.mp
        (standalone_valid_header_strong_some_cached_parent n caches.snd _ result)
      have present : (n, "some") ∈ (standaloneValidHeaderStrongSomeCachedQuery n caches.snd).snd.fst.map Prod.fst := by
        apply List.mem_map.mpr
        refine ⟨((n, "some"), standaloneValidHeaderStrongSomePublicValue n), ?_, rfl⟩
        rw [shape]
        simp
      exact (standalone_valid_header_no_strong_requests_retains requests _).2.1 (n, "some") present
    · exact ih _ first.2 later

theorem standalone_valid_header_no_strong_history_some_lookup (requests : List Nat)
    (caches : StandaloneValidHeaderNoStrongCaches) (models : StandaloneValidHeaderNoStrongModels caches)
    (n : Nat) (member : n ∈ requests) :
    (standaloneValidHeaderNoStrongRequests requests caches).snd.snd.fst.lookup (n, "some") =
      some (standaloneValidHeaderStrongSomePublicValue n) := by
  have valid := (standalone_valid_header_no_strong_requests_models requests caches models).2.2.1
  have present := standalone_valid_header_no_strong_history_some_present requests caches models n member
  cases found : (standaloneValidHeaderNoStrongRequests requests caches).snd.snd.fst.lookup (n, "some") with
  | some value => exact congrArg some (standalone_valid_header_strong_some_memo_lookup _ valid n value found)
  | none =>
    obtain ⟨entry, inside, same⟩ := List.mem_map.mp present
    have different := (List.lookup_eq_none_iff.mp found) entry inside
    rw [same] at different
    simp only [bne_self_eq_false] at different
    cases different

end ReducibleFlow.Formal

