module
public import StandaloneValidHeaderSharedState

@[expose] public section

/-! Arbitrary valid mixed SOME/TWO histories derive SEVEN cache models.
Both use THE same ordinary/block pair; every earlier key survives. -/
namespace ReducibleFlow.Formal

def StandaloneValidHeaderSharedExtends (before after : StandaloneValidHeaderSharedCaches) : Prop :=
  (∀ key ∈ before.fst.map Prod.fst, key ∈ after.fst.map Prod.fst) ∧
    StandaloneValidHeaderTwoCoupledExtends before.snd after.snd

theorem standalone_valid_header_shared_extends_refl (caches : StandaloneValidHeaderSharedCaches) :
    StandaloneValidHeaderSharedExtends caches caches := ⟨fun _ member => member, standalone_valid_header_two_coupled_extends_refl caches.snd⟩

theorem standalone_valid_header_shared_extends_trans (first second third : StandaloneValidHeaderSharedCaches)
    (before : StandaloneValidHeaderSharedExtends first second) (after : StandaloneValidHeaderSharedExtends second third) :
    StandaloneValidHeaderSharedExtends first third :=
  ⟨fun key member => after.1 key (before.1 key member),
    standalone_valid_header_two_coupled_extends_trans first.snd second.snd third.snd before.2 after.2⟩

theorem standalone_valid_header_shared_some_extends (word : List Nat) (caches : StandaloneValidHeaderSharedCaches) :
    StandaloneValidHeaderSharedExtends caches (standaloneValidHeaderSharedSomeQuery word caches).snd := by
  have result := standalone_valid_header_some_coupled_fuel_extends (word.length + 1) word (standaloneValidHeaderSharedSomeState caches)
  exact ⟨result.1, fun _ member => member, fun _ member => member, fun _ member => member, fun _ member => member, result.2⟩

theorem standalone_valid_header_shared_two_extends (key : StandaloneValidHeaderTwoKey) (caches : StandaloneValidHeaderSharedCaches) :
    StandaloneValidHeaderSharedExtends caches (standaloneValidHeaderSharedTwoQuery key caches).snd :=
  ⟨fun _ member => member, standalone_valid_header_two_coupled_fuel_extends (key.snd.snd.length + 1) key caches.snd⟩

inductive StandaloneValidHeaderSharedRequest where
  | some (word : List Nat)
  | two (key : StandaloneValidHeaderTwoKey)

def StandaloneValidHeaderSharedRequestDomain : StandaloneValidHeaderSharedRequest → Prop
  | .some word => 0 < word.length ∧ sortedMassList word = word
  | .two key => 0 < key.fst ∧ key.fst ≤ key.snd.fst ∧ sortedMassList key.snd.snd = key.snd.snd

noncomputable def standaloneValidHeaderSharedRequestValue : StandaloneValidHeaderSharedRequest → Option Int
  | .some word => some (listHeaderMass word : Int)
  | .two key => some (listTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int)

def standaloneValidHeaderSharedRequestQuery : StandaloneValidHeaderSharedRequest → StandaloneValidHeaderSharedCaches →
    Option Int × StandaloneValidHeaderSharedCaches
  | .some word, caches => standaloneValidHeaderSharedSomeQuery word caches
  | .two key, caches => standaloneValidHeaderSharedTwoQuery key caches

theorem standalone_valid_header_shared_request_models (request : StandaloneValidHeaderSharedRequest)
    (domain : StandaloneValidHeaderSharedRequestDomain request)
    (caches : StandaloneValidHeaderSharedCaches) (models : StandaloneValidHeaderSharedModels caches) :
    (standaloneValidHeaderSharedRequestQuery request caches).fst = standaloneValidHeaderSharedRequestValue request ∧
      StandaloneValidHeaderSharedModels (standaloneValidHeaderSharedRequestQuery request caches).snd := by
  cases request with
  | some word => exact standalone_valid_header_shared_some_query_models word domain.1 domain.2 caches models
  | two key => exact standalone_valid_header_shared_two_query_models key domain.1 domain.2.1 domain.2.2 caches models

theorem standalone_valid_header_shared_request_extends (request : StandaloneValidHeaderSharedRequest) (caches : StandaloneValidHeaderSharedCaches) :
    StandaloneValidHeaderSharedExtends caches (standaloneValidHeaderSharedRequestQuery request caches).snd := by
  cases request with
  | some word => exact standalone_valid_header_shared_some_extends word caches
  | two key => exact standalone_valid_header_shared_two_extends key caches

def standaloneValidHeaderSharedRequests : List StandaloneValidHeaderSharedRequest → StandaloneValidHeaderSharedCaches →
    List (Option Int) × StandaloneValidHeaderSharedCaches
  | [], caches => ([], caches)
  | request :: requests, caches =>
    let first := standaloneValidHeaderSharedRequestQuery request caches
    let later := standaloneValidHeaderSharedRequests requests first.snd
    (first.fst :: later.fst, later.snd)

theorem standalone_valid_header_shared_requests_models (requests : List StandaloneValidHeaderSharedRequest)
    (domain : ∀ request ∈ requests, StandaloneValidHeaderSharedRequestDomain request)
    (caches : StandaloneValidHeaderSharedCaches) (models : StandaloneValidHeaderSharedModels caches) :
    (standaloneValidHeaderSharedRequests requests caches).fst = requests.map standaloneValidHeaderSharedRequestValue ∧
      StandaloneValidHeaderSharedModels (standaloneValidHeaderSharedRequests requests caches).snd := by
  induction requests generalizing caches with
  | nil => exact ⟨rfl, models⟩
  | cons request requests ih =>
    have first := standalone_valid_header_shared_request_models request (domain request (List.mem_cons_self)) caches models
    have later := ih (fun next member => domain next (List.mem_cons_of_mem request member)) _ first.2
    constructor
    · change (standaloneValidHeaderSharedRequestQuery request caches).fst :: (standaloneValidHeaderSharedRequests requests _).fst = _
      rw [first.1, later.1]
      rfl
    · exact later.2

theorem standalone_valid_header_shared_cold_requests (requests : List StandaloneValidHeaderSharedRequest)
    (domain : ∀ request ∈ requests, StandaloneValidHeaderSharedRequestDomain request) :
    (standaloneValidHeaderSharedRequests requests ([], [], [], [], [], [], [])).fst = requests.map standaloneValidHeaderSharedRequestValue ∧
      StandaloneValidHeaderSharedModels (standaloneValidHeaderSharedRequests requests ([], [], [], [], [], [], [])).snd :=
  standalone_valid_header_shared_requests_models requests domain ([], [], [], [], [], [], []) standalone_valid_header_shared_empty_models

theorem standalone_valid_header_shared_requests_extends (requests : List StandaloneValidHeaderSharedRequest) (caches : StandaloneValidHeaderSharedCaches) :
    StandaloneValidHeaderSharedExtends caches (standaloneValidHeaderSharedRequests requests caches).snd := by
  induction requests generalizing caches with
  | nil => exact standalone_valid_header_shared_extends_refl caches
  | cons request requests ih =>
    exact standalone_valid_header_shared_extends_trans caches _ _ (standalone_valid_header_shared_request_extends request caches) (ih _)

theorem standalone_valid_header_shared_some_history_present (requests : List StandaloneValidHeaderSharedRequest)
    (domain : ∀ request ∈ requests, StandaloneValidHeaderSharedRequestDomain request)
    (caches : StandaloneValidHeaderSharedCaches) (models : StandaloneValidHeaderSharedModels caches)
    (word : List Nat) (member : StandaloneValidHeaderSharedRequest.some word ∈ requests) :
    word ∈ (standaloneValidHeaderSharedRequests requests caches).snd.fst.map Prod.fst := by
  induction requests generalizing caches with
  | nil => cases member
  | cons request requests ih =>
    have first := standalone_valid_header_shared_request_models request (domain request (List.mem_cons_self)) caches models
    have tailDomain := fun next inside => domain next (List.mem_cons_of_mem request inside)
    rcases List.mem_cons.mp member with equal | later
    · subst request
      have present := standalone_valid_header_some_coupled_parent_present (word.length + 1) word
        (standaloneValidHeaderSharedSomeState caches) _ first.1
      have inside : word ∈ (standaloneValidHeaderSharedSomeQuery word caches).snd.fst.map Prod.fst := by
        obtain ⟨before, after, same, _⟩ := List.lookup_eq_some_iff.mp present
        apply List.mem_map.mpr
        refine ⟨(word, (listHeaderMass word : Int)), ?_, rfl⟩
        change (word, (listHeaderMass word : Int)) ∈
          (standaloneValidHeaderSomeCoupledFuel (word.length + 1) word (standaloneValidHeaderSharedSomeState caches)).snd.fst
        rw [same]
        simp
      exact (standalone_valid_header_shared_requests_extends requests _).1 word inside
    · exact ih tailDomain _ first.2 later

theorem standalone_valid_header_shared_two_history_present (requests : List StandaloneValidHeaderSharedRequest)
    (domain : ∀ request ∈ requests, StandaloneValidHeaderSharedRequestDomain request)
    (caches : StandaloneValidHeaderSharedCaches) (models : StandaloneValidHeaderSharedModels caches)
    (key : StandaloneValidHeaderTwoKey) (member : StandaloneValidHeaderSharedRequest.two key ∈ requests) :
    key ∈ (standaloneValidHeaderSharedRequests requests caches).snd.snd.fst.map Prod.fst := by
  induction requests generalizing caches with
  | nil => cases member
  | cons request requests ih =>
    have first := standalone_valid_header_shared_request_models request (domain request (List.mem_cons_self)) caches models
    have tailDomain := fun next inside => domain next (List.mem_cons_of_mem request inside)
    rcases List.mem_cons.mp member with equal | later
    · subst request
      have present := standalone_valid_header_two_coupled_parent_present (key.snd.snd.length + 1) key caches.snd _ first.1
      have inside : key ∈ (standaloneValidHeaderSharedTwoQuery key caches).snd.snd.fst.map Prod.fst := by
        obtain ⟨before, after, same, _⟩ := List.lookup_eq_some_iff.mp present
        apply List.mem_map.mpr
        refine ⟨(key, (listTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int)), ?_, rfl⟩
        change (key, (listTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int)) ∈
          (standaloneValidHeaderTwoCoupledFuel (key.snd.snd.length + 1) key caches.snd).snd.fst
        rw [same]
        simp
      exact (standalone_valid_header_shared_requests_extends requests _).2.1 key inside
    · exact ih tailDomain _ first.2 later

theorem standalone_valid_header_shared_some_history_lookup (requests : List StandaloneValidHeaderSharedRequest)
    (domain : ∀ request ∈ requests, StandaloneValidHeaderSharedRequestDomain request)
    (caches : StandaloneValidHeaderSharedCaches) (models : StandaloneValidHeaderSharedModels caches)
    (word : List Nat) (member : StandaloneValidHeaderSharedRequest.some word ∈ requests) :
    (standaloneValidHeaderSharedRequests requests caches).snd.fst.lookup word = some (listHeaderMass word : Int) :=
  standalone_valid_header_some_memo_present_lookup _ (standalone_valid_header_shared_requests_models requests domain caches models).2.1 word
    (standalone_valid_header_shared_some_history_present requests domain caches models word member)

theorem standalone_valid_header_shared_two_history_lookup (requests : List StandaloneValidHeaderSharedRequest)
    (domain : ∀ request ∈ requests, StandaloneValidHeaderSharedRequestDomain request)
    (caches : StandaloneValidHeaderSharedCaches) (models : StandaloneValidHeaderSharedModels caches)
    (key : StandaloneValidHeaderTwoKey) (member : StandaloneValidHeaderSharedRequest.two key ∈ requests) :
    (standaloneValidHeaderSharedRequests requests caches).snd.snd.fst.lookup key = some (listTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int) :=
  standalone_valid_header_two_memo_present_lookup _ (standalone_valid_header_shared_requests_models requests domain caches models).2.2.1 key
    (standalone_valid_header_shared_two_history_present requests domain caches models key member)

end ReducibleFlow.Formal

