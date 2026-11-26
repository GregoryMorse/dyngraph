module
public import StandaloneValidHeaderStrongRobinsonPersistence

@[expose] public section

/-! Actual mixed requests to all THREE top-level cached helpers, using
one shared three-cache state. Cold histories derive every entry model,
whole scalar list, no eviction and final requested Strong getters. -/
namespace ReducibleFlow.Formal

inductive StandaloneValidHeaderStrongRobinsonRequest where
  | strong (n : Nat)
  | rooted (n : Nat)
  | pooled (m n : Nat)

noncomputable def standaloneValidHeaderStrongRobinsonRequestValue : StandaloneValidHeaderStrongRobinsonRequest → Int
  | .strong n => standaloneValidHeaderStrongRobinsonValue n
  | .rooted n => standaloneValidHeaderItildaValue n
  | .pooled m n => standaloneValidHeaderLambdaValue (m, n)

def standaloneValidHeaderStrongRobinsonRequestQuery : StandaloneValidHeaderStrongRobinsonRequest →
    StandaloneValidHeaderStrongRobinsonCaches → Int × StandaloneValidHeaderStrongRobinsonCaches
  | .strong n, caches => standaloneValidHeaderStrongRobinsonQuery n caches
  | .rooted n, caches =>
    let rooted := standaloneValidHeaderItildaQuery n caches.snd.fst
    (rooted.fst, (caches.fst, rooted.snd, caches.snd.snd))
  | .pooled m n, caches =>
    let lam := standaloneValidHeaderLambdaQuery m n caches.snd.snd
    (lam.fst, (caches.fst, caches.snd.fst, lam.snd))

theorem standalone_valid_header_strong_robinson_request_models (request : StandaloneValidHeaderStrongRobinsonRequest)
    (caches : StandaloneValidHeaderStrongRobinsonCaches) (models : StandaloneValidHeaderStrongRobinsonModels caches) :
    (standaloneValidHeaderStrongRobinsonRequestQuery request caches).fst = standaloneValidHeaderStrongRobinsonRequestValue request ∧
      StandaloneValidHeaderStrongRobinsonModels (standaloneValidHeaderStrongRobinsonRequestQuery request caches).snd := by
  cases request with
  | strong n => exact standalone_valid_header_strong_robinson_query_models n caches models
  | rooted n =>
    have rooted := standalone_valid_header_itilda_query_models n caches.snd.fst models.2.1
    exact ⟨rooted.1, models.1, rooted.2, models.2.2⟩
  | pooled m n =>
    have lam := standalone_valid_header_lambda_query_models m n caches.snd.snd models.2.2
    exact ⟨lam.1, models.1, models.2.1, lam.2⟩

theorem standalone_valid_header_strong_robinson_request_retains (request : StandaloneValidHeaderStrongRobinsonRequest)
    (caches : StandaloneValidHeaderStrongRobinsonCaches) :
    StandaloneValidHeaderStrongRobinsonRetains caches (standaloneValidHeaderStrongRobinsonRequestQuery request caches).snd := by
  cases request with
  | strong n => exact standalone_valid_header_strong_robinson_query_retains n caches
  | rooted n => exact ⟨standalone_valid_header_scalar_retains_refl _, standalone_valid_header_itilda_query_retains n _, standalone_valid_header_scalar_retains_refl _⟩
  | pooled m n => exact ⟨standalone_valid_header_scalar_retains_refl _, standalone_valid_header_scalar_retains_refl _, standalone_valid_header_lambda_query_retains m n _⟩

def standaloneValidHeaderStrongRobinsonRequests : List StandaloneValidHeaderStrongRobinsonRequest →
    StandaloneValidHeaderStrongRobinsonCaches → List Int × StandaloneValidHeaderStrongRobinsonCaches
  | [], caches => ([], caches)
  | request :: requests, caches =>
    let first := standaloneValidHeaderStrongRobinsonRequestQuery request caches
    let later := standaloneValidHeaderStrongRobinsonRequests requests first.snd
    (first.fst :: later.fst, later.snd)

theorem standalone_valid_header_strong_robinson_requests_models (requests : List StandaloneValidHeaderStrongRobinsonRequest)
    (caches : StandaloneValidHeaderStrongRobinsonCaches) (models : StandaloneValidHeaderStrongRobinsonModels caches) :
    (standaloneValidHeaderStrongRobinsonRequests requests caches).fst = requests.map standaloneValidHeaderStrongRobinsonRequestValue ∧
      StandaloneValidHeaderStrongRobinsonModels (standaloneValidHeaderStrongRobinsonRequests requests caches).snd := by
  induction requests generalizing caches with
  | nil => exact ⟨rfl, models⟩
  | cons request requests ih =>
    have first := standalone_valid_header_strong_robinson_request_models request caches models
    have later := ih _ first.2
    constructor
    · change (standaloneValidHeaderStrongRobinsonRequestQuery request caches).fst ::
        (standaloneValidHeaderStrongRobinsonRequests requests _).fst = _
      rw [first.1, later.1]
      rfl
    · exact later.2

theorem standalone_valid_header_strong_robinson_cold_requests (requests : List StandaloneValidHeaderStrongRobinsonRequest) :
    (standaloneValidHeaderStrongRobinsonRequests requests ([], [], [])).fst = requests.map standaloneValidHeaderStrongRobinsonRequestValue ∧
      StandaloneValidHeaderStrongRobinsonModels (standaloneValidHeaderStrongRobinsonRequests requests ([], [], [])).snd :=
  standalone_valid_header_strong_robinson_requests_models requests ([], [], []) standalone_valid_header_strong_robinson_empty_models

theorem standalone_valid_header_strong_robinson_requests_retains (requests : List StandaloneValidHeaderStrongRobinsonRequest)
    (caches : StandaloneValidHeaderStrongRobinsonCaches) :
    StandaloneValidHeaderStrongRobinsonRetains caches (standaloneValidHeaderStrongRobinsonRequests requests caches).snd := by
  induction requests generalizing caches with
  | nil => exact standalone_valid_header_strong_robinson_retains_refl caches
  | cons request requests ih =>
    exact standalone_valid_header_strong_robinson_retains_trans caches _ _
      (standalone_valid_header_strong_robinson_request_retains request caches) (ih _)

theorem standalone_valid_header_strong_robinson_history_strong_present (requests : List StandaloneValidHeaderStrongRobinsonRequest)
    (caches : StandaloneValidHeaderStrongRobinsonCaches) (n : Nat)
    (member : StandaloneValidHeaderStrongRobinsonRequest.strong n ∈ requests) :
    n ∈ (standaloneValidHeaderStrongRobinsonRequests requests caches).snd.fst.map Prod.fst := by
  induction requests generalizing caches with
  | nil => cases member
  | cons request requests ih =>
    rcases List.mem_cons.mp member with same | later
    · subst request
      obtain ⟨before, after, shape, _⟩ := List.lookup_eq_some_iff.mp (standalone_valid_header_strong_robinson_query_parent n caches)
      have present : n ∈ (standaloneValidHeaderStrongRobinsonQuery n caches).snd.fst.map Prod.fst := by
        apply List.mem_map.mpr
        refine ⟨(n, (standaloneValidHeaderStrongRobinsonQuery n caches).fst), ?_, rfl⟩
        rw [shape]
        simp
      exact (standalone_valid_header_strong_robinson_requests_retains requests _).1 n present
    · exact ih _ later

theorem standalone_valid_header_strong_robinson_history_strong_lookup (requests : List StandaloneValidHeaderStrongRobinsonRequest)
    (caches : StandaloneValidHeaderStrongRobinsonCaches) (models : StandaloneValidHeaderStrongRobinsonModels caches)
    (n : Nat) (member : StandaloneValidHeaderStrongRobinsonRequest.strong n ∈ requests) :
    (standaloneValidHeaderStrongRobinsonRequests requests caches).snd.fst.lookup n = some (StrongSimpleNumber n : Int) := by
  have final := (standalone_valid_header_strong_robinson_requests_models requests caches models).2.1
  have present := standalone_valid_header_strong_robinson_history_strong_present requests caches n member
  cases found : (standaloneValidHeaderStrongRobinsonRequests requests caches).snd.fst.lookup n with
  | some value => exact congrArg some (standalone_valid_header_scalar_lookup _ _ final n value found)
  | none =>
    obtain ⟨entry, inside, same⟩ := List.mem_map.mp present
    have different := (List.lookup_eq_none_iff.mp found) entry inside
    rw [same] at different
    simp only [bne_self_eq_false] at different
    cases different

theorem standalone_valid_header_strong_robinson_history_rooted_present (requests : List StandaloneValidHeaderStrongRobinsonRequest)
    (caches : StandaloneValidHeaderStrongRobinsonCaches) (n : Nat)
    (member : StandaloneValidHeaderStrongRobinsonRequest.rooted n ∈ requests) :
    n ∈ (standaloneValidHeaderStrongRobinsonRequests requests caches).snd.snd.fst.map Prod.fst := by
  induction requests generalizing caches with
  | nil => cases member
  | cons request requests ih =>
    rcases List.mem_cons.mp member with same | later
    · subst request
      obtain ⟨before, after, shape, _⟩ := List.lookup_eq_some_iff.mp (standalone_valid_header_itilda_query_parent n caches.snd.fst)
      have present : n ∈ (standaloneValidHeaderItildaQuery n caches.snd.fst).snd.map Prod.fst := by
        apply List.mem_map.mpr
        refine ⟨(n, (standaloneValidHeaderItildaQuery n caches.snd.fst).fst), ?_, rfl⟩
        rw [shape]
        simp
      exact (standalone_valid_header_strong_robinson_requests_retains requests _).2.1 n present
    · exact ih _ later

theorem standalone_valid_header_strong_robinson_history_rooted_lookup (requests : List StandaloneValidHeaderStrongRobinsonRequest)
    (caches : StandaloneValidHeaderStrongRobinsonCaches) (models : StandaloneValidHeaderStrongRobinsonModels caches)
    (n : Nat) (member : StandaloneValidHeaderStrongRobinsonRequest.rooted n ∈ requests) :
    (standaloneValidHeaderStrongRobinsonRequests requests caches).snd.snd.fst.lookup n = some (GeneralRootedCfgNumber n : Int) := by
  have final := (standalone_valid_header_strong_robinson_requests_models requests caches models).2.2.1
  have present := standalone_valid_header_strong_robinson_history_rooted_present requests caches n member
  cases found : (standaloneValidHeaderStrongRobinsonRequests requests caches).snd.snd.fst.lookup n with
  | some value => exact congrArg some (standalone_valid_header_scalar_lookup _ _ final n value found)
  | none =>
    obtain ⟨entry, inside, same⟩ := List.mem_map.mp present
    have different := (List.lookup_eq_none_iff.mp found) entry inside
    rw [same] at different
    simp only [bne_self_eq_false] at different
    cases different

theorem standalone_valid_header_strong_robinson_history_pooled_present (requests : List StandaloneValidHeaderStrongRobinsonRequest)
    (caches : StandaloneValidHeaderStrongRobinsonCaches) (m n : Nat)
    (member : StandaloneValidHeaderStrongRobinsonRequest.pooled m n ∈ requests) :
    (m, n) ∈ (standaloneValidHeaderStrongRobinsonRequests requests caches).snd.snd.snd.map Prod.fst := by
  induction requests generalizing caches with
  | nil => cases member
  | cons request requests ih =>
    rcases List.mem_cons.mp member with same | later
    · subst request
      obtain ⟨before, after, shape, _⟩ := List.lookup_eq_some_iff.mp (standalone_valid_header_lambda_query_parent m n caches.snd.snd)
      have present : (m, n) ∈ (standaloneValidHeaderLambdaQuery m n caches.snd.snd).snd.map Prod.fst := by
        apply List.mem_map.mpr
        refine ⟨((m, n), (standaloneValidHeaderLambdaQuery m n caches.snd.snd).fst), ?_, rfl⟩
        rw [shape]
        simp
      exact (standalone_valid_header_strong_robinson_requests_retains requests _).2.2 (m, n) present
    · exact ih _ later

theorem standalone_valid_header_strong_robinson_history_pooled_lookup (requests : List StandaloneValidHeaderStrongRobinsonRequest)
    (caches : StandaloneValidHeaderStrongRobinsonCaches) (models : StandaloneValidHeaderStrongRobinsonModels caches)
    (m n : Nat) (member : StandaloneValidHeaderStrongRobinsonRequest.pooled m n ∈ requests) :
    (standaloneValidHeaderStrongRobinsonRequests requests caches).snd.snd.snd.lookup (m, n) = some (GeneralPooledCfgNumber m n : Int) := by
  have final := (standalone_valid_header_strong_robinson_requests_models requests caches models).2.2.2
  have present := standalone_valid_header_strong_robinson_history_pooled_present requests caches m n member
  cases found : (standaloneValidHeaderStrongRobinsonRequests requests caches).snd.snd.snd.lookup (m, n) with
  | some value => exact congrArg some (standalone_valid_header_scalar_lookup _ _ final (m, n) value found)
  | none =>
    obtain ⟨entry, inside, same⟩ := List.mem_map.mp present
    have different := (List.lookup_eq_none_iff.mp found) entry inside
    rw [same] at different
    simp only [bne_self_eq_false] at different
    cases different


theorem standalone_valid_header_strong_robinson_query_signed_native (n : Nat)
    (caches : StandaloneValidHeaderStrongRobinsonCaches) (models : StandaloneValidHeaderStrongRobinsonModels caches) :
    (standaloneValidHeaderStrongRobinsonQuery n caches).fst = robinsonStrongEvaluate n :=
  (standalone_valid_header_strong_robinson_query_models n caches models).1.trans (robinson_strong_evaluate_model n).symm

theorem standalone_valid_header_strong_robinson_arbitrary_frame {V : Type} (vertices : FiniteListing V)
    (caches : StandaloneValidHeaderStrongRobinsonCaches) (models : StandaloneValidHeaderStrongRobinsonModels caches) :
    (standaloneValidHeaderStrongRobinsonQuery vertices.elements.length caches).fst =
      (finiteCardinality ⟨strongSimpleGraphListing vertices⟩ : Int) :=
  (standalone_valid_header_strong_robinson_query_models _ caches models).1.trans
    (congrArg (fun count : Nat => (count : Int)) (robinson_strong_graph_count_by_size vertices).symm)


end ReducibleFlow.Formal

