module
public import StandaloneValidHeaderStrongSomeMemo

@[expose] public section

/-! Literal SOME public cache and TWO ValueError(n) wrapper share ALL
kernel states. Arbitrary mixed public requests derive EIGHT models;
other strong-header modes remain a separate, uncertified slice. -/
namespace ReducibleFlow.Formal

def StandaloneValidHeaderStrongFrontendExtends (before after : StandaloneValidHeaderStrongSomeCaches) : Prop :=
  (∀ key ∈ before.fst.map Prod.fst, key ∈ after.fst.map Prod.fst) ∧
    StandaloneValidHeaderSharedExtends before.snd after.snd

theorem standalone_valid_header_strong_memo_store_keeps_key (memo : StandaloneValidHeaderStrongMemo)
    (stamp key : Nat × String) (value : Int) (member : key ∈ memo.map Prod.fst) :
    key ∈ (standaloneValidHeaderStrongMemoStore stamp value memo).map Prod.fst := by
  obtain ⟨entry, old, same⟩ := List.mem_map.mp member
  by_cases equal : key = stamp
  · rw [equal]; change stamp ∈ stamp :: _; exact List.mem_cons_self
  · apply List.mem_cons.mpr; right
    apply List.mem_map.mpr
    refine ⟨entry, List.mem_filter.mpr ⟨old, ?_⟩, same⟩
    simp only [same, bne_iff_ne]
    exact equal

theorem standalone_valid_header_strong_some_cached_extends (n : Nat) (caches : StandaloneValidHeaderStrongSomeCaches) :
    StandaloneValidHeaderStrongFrontendExtends caches (standaloneValidHeaderStrongSomeCachedQuery n caches).snd := by
  cases found : caches.fst.lookup (n, "some") with
  | some value => simp only [standaloneValidHeaderStrongSomeCachedQuery, found]; exact ⟨fun _ member => member, standalone_valid_header_shared_extends_refl caches.snd⟩
  | none =>
    have body := standalone_valid_header_strong_some_body_extends n caches.snd
    rw [standaloneValidHeaderStrongSomeCachedQuery, found]
    dsimp only
    cases result : (standaloneValidHeaderStrongSomeBody n caches.snd).fst with
    | none => exact ⟨fun _ member => member, body⟩
    | some value => exact ⟨fun key member => standalone_valid_header_strong_memo_store_keeps_key caches.fst (n, "some") key value member, body⟩

def standaloneValidHeaderStrongTwoFrontend (n : Nat) (caches : StandaloneValidHeaderStrongSomeCaches) :
    Except Nat (Option Int) × StandaloneValidHeaderStrongSomeCaches :=
  let result := standaloneValidHeaderStrongTwoBody n caches.snd
  (result.fst, (caches.fst, result.snd))

theorem standalone_valid_header_strong_two_frontend_models (n : Nat) (caches : StandaloneValidHeaderStrongSomeCaches)
    (models : StandaloneValidHeaderStrongSomeCachesModels caches) :
    (standaloneValidHeaderStrongTwoFrontend n caches).fst =
        (if n < 2 then .error n else .ok (some (RootMomentNumber n 2 : Int))) ∧
      StandaloneValidHeaderStrongSomeCachesModels (standaloneValidHeaderStrongTwoFrontend n caches).snd := by
  by_cases small : n < 2
  · simp only [standaloneValidHeaderStrongTwoFrontend, standalone_valid_header_strong_two_body_error n small, ite_eq_left small]
    exact ⟨True.intro, models⟩
  · have result := standalone_valid_header_strong_two_body_models n (by omega) caches.snd models.2
    rw [ite_eq_right small]
    exact ⟨result.1, models.1, result.2⟩

theorem standalone_valid_header_strong_two_frontend_extends (n : Nat) (caches : StandaloneValidHeaderStrongSomeCaches) :
    StandaloneValidHeaderStrongFrontendExtends caches (standaloneValidHeaderStrongTwoFrontend n caches).snd :=
  ⟨fun _ member => member, standalone_valid_header_strong_two_body_extends n caches.snd⟩

inductive StandaloneValidHeaderStrongFrontendRequest where
  | some (n : Nat)
  | two (n : Nat)

noncomputable def standaloneValidHeaderStrongFrontendValue : StandaloneValidHeaderStrongFrontendRequest → Except Nat (Option Int)
  | .some n => .ok (some (standaloneValidHeaderStrongSomePublicValue n))
  | .two n => if n < 2 then .error n else .ok (some (RootMomentNumber n 2 : Int))

def standaloneValidHeaderStrongFrontendRequestQuery : StandaloneValidHeaderStrongFrontendRequest → StandaloneValidHeaderStrongSomeCaches →
    Except Nat (Option Int) × StandaloneValidHeaderStrongSomeCaches
  | .some n, caches =>
    let result := standaloneValidHeaderStrongSomeCachedQuery n caches
    (.ok result.fst, result.snd)
  | .two n, caches => standaloneValidHeaderStrongTwoFrontend n caches

theorem standalone_valid_header_strong_frontend_request_models (request : StandaloneValidHeaderStrongFrontendRequest)
    (caches : StandaloneValidHeaderStrongSomeCaches) (models : StandaloneValidHeaderStrongSomeCachesModels caches) :
    (standaloneValidHeaderStrongFrontendRequestQuery request caches).fst = standaloneValidHeaderStrongFrontendValue request ∧
      StandaloneValidHeaderStrongSomeCachesModels (standaloneValidHeaderStrongFrontendRequestQuery request caches).snd := by
  cases request with
  | some n =>
    have result := standalone_valid_header_strong_some_cached_query_models n caches models
    exact ⟨congrArg Except.ok result.1, result.2⟩
  | two n => exact standalone_valid_header_strong_two_frontend_models n caches models

theorem standalone_valid_header_strong_frontend_request_extends (request : StandaloneValidHeaderStrongFrontendRequest)
    (caches : StandaloneValidHeaderStrongSomeCaches) :
    StandaloneValidHeaderStrongFrontendExtends caches (standaloneValidHeaderStrongFrontendRequestQuery request caches).snd := by
  cases request with
  | some n => exact standalone_valid_header_strong_some_cached_extends n caches
  | two n => exact standalone_valid_header_strong_two_frontend_extends n caches

def standaloneValidHeaderStrongFrontendRequests : List StandaloneValidHeaderStrongFrontendRequest → StandaloneValidHeaderStrongSomeCaches →
    List (Except Nat (Option Int)) × StandaloneValidHeaderStrongSomeCaches
  | [], caches => ([], caches)
  | request :: requests, caches =>
    let first := standaloneValidHeaderStrongFrontendRequestQuery request caches
    let later := standaloneValidHeaderStrongFrontendRequests requests first.snd
    (first.fst :: later.fst, later.snd)

theorem standalone_valid_header_strong_frontend_requests_models (requests : List StandaloneValidHeaderStrongFrontendRequest)
    (caches : StandaloneValidHeaderStrongSomeCaches) (models : StandaloneValidHeaderStrongSomeCachesModels caches) :
    (standaloneValidHeaderStrongFrontendRequests requests caches).fst = requests.map standaloneValidHeaderStrongFrontendValue ∧
      StandaloneValidHeaderStrongSomeCachesModels (standaloneValidHeaderStrongFrontendRequests requests caches).snd := by
  induction requests generalizing caches with
  | nil => exact ⟨rfl, models⟩
  | cons request requests ih =>
    have first := standalone_valid_header_strong_frontend_request_models request caches models
    have later := ih _ first.2
    constructor
    · change (standaloneValidHeaderStrongFrontendRequestQuery request caches).fst ::
        (standaloneValidHeaderStrongFrontendRequests requests _).fst = _
      rw [first.1, later.1]
      rfl
    · exact later.2

theorem standalone_valid_header_strong_frontend_cold_requests (requests : List StandaloneValidHeaderStrongFrontendRequest) :
    (standaloneValidHeaderStrongFrontendRequests requests ([], [], [], [], [], [], [], [])).fst = requests.map standaloneValidHeaderStrongFrontendValue ∧
      StandaloneValidHeaderStrongSomeCachesModels (standaloneValidHeaderStrongFrontendRequests requests ([], [], [], [], [], [], [], [])).snd :=
  standalone_valid_header_strong_frontend_requests_models requests ([], [], [], [], [], [], [], []) standalone_valid_header_strong_some_caches_empty_models

theorem standalone_valid_header_strong_frontend_requests_extends (requests : List StandaloneValidHeaderStrongFrontendRequest)
    (caches : StandaloneValidHeaderStrongSomeCaches) :
    StandaloneValidHeaderStrongFrontendExtends caches (standaloneValidHeaderStrongFrontendRequests requests caches).snd := by
  induction requests generalizing caches with
  | nil => exact ⟨fun _ member => member, standalone_valid_header_shared_extends_refl caches.snd⟩
  | cons request requests ih =>
    have first := standalone_valid_header_strong_frontend_request_extends request caches
    have later := ih (standaloneValidHeaderStrongFrontendRequestQuery request caches).snd
    exact ⟨fun key member => later.1 key (first.1 key member), standalone_valid_header_shared_extends_trans caches.snd _ _ first.2 later.2⟩

theorem standalone_valid_header_strong_frontend_some_history_present (requests : List StandaloneValidHeaderStrongFrontendRequest)
    (caches : StandaloneValidHeaderStrongSomeCaches) (models : StandaloneValidHeaderStrongSomeCachesModels caches)
    (n : Nat) (member : StandaloneValidHeaderStrongFrontendRequest.some n ∈ requests) :
    (n, "some") ∈ (standaloneValidHeaderStrongFrontendRequests requests caches).snd.fst.map Prod.fst := by
  induction requests generalizing caches with
  | nil => cases member
  | cons request requests ih =>
    have first := standalone_valid_header_strong_frontend_request_models request caches models
    rcases List.mem_cons.mp member with equal | later
    · subst request
      have body := (standalone_valid_header_strong_some_cached_query_models n caches models).1
      have parent := standalone_valid_header_strong_some_cached_parent n caches _ body
      have inside : (n, "some") ∈ (standaloneValidHeaderStrongSomeCachedQuery n caches).snd.fst.map Prod.fst := by
        obtain ⟨before, after, same, _⟩ := List.lookup_eq_some_iff.mp parent
        apply List.mem_map.mpr
        refine ⟨((n, "some"), standaloneValidHeaderStrongSomePublicValue n), ?_, rfl⟩
        rw [same]
        simp
      exact (standalone_valid_header_strong_frontend_requests_extends requests _).1 (n, "some") inside
    · exact ih _ first.2 later

theorem standalone_valid_header_strong_frontend_some_history_lookup (requests : List StandaloneValidHeaderStrongFrontendRequest)
    (caches : StandaloneValidHeaderStrongSomeCaches) (models : StandaloneValidHeaderStrongSomeCachesModels caches)
    (n : Nat) (member : StandaloneValidHeaderStrongFrontendRequest.some n ∈ requests) :
    (standaloneValidHeaderStrongFrontendRequests requests caches).snd.fst.lookup (n, "some") =
      some (standaloneValidHeaderStrongSomePublicValue n) := by
  have valid := (standalone_valid_header_strong_frontend_requests_models requests caches models).2.1
  have present := standalone_valid_header_strong_frontend_some_history_present requests caches models n member
  cases found : (standaloneValidHeaderStrongFrontendRequests requests caches).snd.fst.lookup (n, "some") with
  | some value => exact congrArg some (standalone_valid_header_strong_some_memo_lookup _ valid n value found)
  | none =>
    obtain ⟨entry, inside, same⟩ := List.mem_map.mp present
    have different := (List.lookup_eq_none_iff.mp found) entry inside
    rw [same] at different
    simp only [bne_self_eq_false] at different
    cases different

theorem standalone_valid_header_strong_some_cached_empty_stores_public_unit :
    standaloneValidHeaderStrongSomeCachedQuery 0 ([], [], [], [], [], [], [], []) =
      (some 1, ([((0, "some"), 1)], [], [], [], [], [], [], [])) := rfl

end ReducibleFlow.Formal

