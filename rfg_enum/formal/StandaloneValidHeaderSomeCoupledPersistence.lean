module
public import StandaloneValidHeaderSomeCoupledEvaluator

@[expose] public section

/-! ALL THREE cache key sets are retained by the actual coupled scalar
execution, including failed returns. Valid cold histories derive models. -/
namespace ReducibleFlow.Formal

def StandaloneValidHeaderSomeCoupledExtends (before after : StandaloneValidHeaderSomeCoupledCaches) : Prop :=
  (∀ key ∈ before.fst.map Prod.fst, key ∈ after.fst.map Prod.fst) ∧
    StandaloneValidHeaderAssemblyCachesExtends before.snd after.snd

theorem standalone_valid_header_some_coupled_extends_refl (caches : StandaloneValidHeaderSomeCoupledCaches) :
    StandaloneValidHeaderSomeCoupledExtends caches caches :=
  ⟨fun _ member => member, standalone_valid_header_assembly_caches_extends_refl caches.snd⟩

theorem standalone_valid_header_some_coupled_extends_trans (first second third : StandaloneValidHeaderSomeCoupledCaches)
    (before : StandaloneValidHeaderSomeCoupledExtends first second)
    (after : StandaloneValidHeaderSomeCoupledExtends second third) :
    StandaloneValidHeaderSomeCoupledExtends first third :=
  ⟨fun key member => after.1 key (before.1 key member),
    standalone_valid_header_assembly_caches_extends_trans first.snd second.snd third.snd before.2 after.2⟩

theorem standalone_valid_header_some_coupled_rows_extends (query : StandaloneValidHeaderSomeCoupledQuery)
    (keeps : ∀ word current, StandaloneValidHeaderSomeCoupledExtends current (query word current).snd)
    (weights : List Nat) (rows : FiniteWeightedTable (List Nat)) (total : Int)
    (caches : StandaloneValidHeaderSomeCoupledCaches) :
    StandaloneValidHeaderSomeCoupledExtends caches (standaloneValidHeaderSomeCoupledRows query weights rows total caches).snd := by
  induction rows generalizing total caches with
  | nil => exact standalone_valid_header_some_coupled_extends_refl caches
  | cons entry rows ih =>
    by_cases full : entry.fst.length = weights.length
    · rw [standaloneValidHeaderSomeCoupledRows, ite_eq_left full]
      by_cases assertion : entry.fst = weights ∧ entry.snd = 1
      · rw [ite_eq_left assertion]; exact ih total caches
      · rw [ite_eq_right assertion]; exact standalone_valid_header_some_coupled_extends_refl caches
    · rw [standaloneValidHeaderSomeCoupledRows, ite_eq_right full]
      dsimp only
      cases found : (query entry.fst caches).fst with
      | none => exact keeps entry.fst caches
      | some value => exact standalone_valid_header_some_coupled_extends_trans caches _ _ (keeps entry.fst caches) (ih _ _)

theorem standalone_valid_header_some_coupled_fresh_extends (query : StandaloneValidHeaderSomeCoupledQuery)
    (keeps : ∀ word current, StandaloneValidHeaderSomeCoupledExtends current (query word current).snd)
    (weights : List Nat) (caches : StandaloneValidHeaderSomeCoupledCaches) :
    StandaloneValidHeaderSomeCoupledExtends caches (standaloneValidHeaderSomeCoupledFresh query weights caches).snd := by
  unfold standaloneValidHeaderSomeCoupledFresh
  split
  · exact standalone_valid_header_some_coupled_extends_refl caches
  · split
    · exact standalone_valid_header_some_coupled_extends_refl caches
    · have assembly : StandaloneValidHeaderSomeCoupledExtends caches
          (caches.fst, (standaloneValidHeaderAssemblySourceQuery weights caches.snd).snd) :=
        ⟨fun _ member => member, standalone_valid_header_assembly_memo_query_extends (weights.length + 1) weights caches.snd⟩
      have rows := standalone_valid_header_some_coupled_rows_extends query keeps weights
        (standaloneValidHeaderAssemblySourceQuery weights caches.snd).fst (standaloneValidHeaderSomeCycle weights)
        (caches.fst, (standaloneValidHeaderAssemblySourceQuery weights caches.snd).snd)
      have both := standalone_valid_header_some_coupled_extends_trans caches _ _ assembly rows
      dsimp only
      cases result : (standaloneValidHeaderSomeCoupledRows query weights
        (standaloneValidHeaderAssemblySourceQuery weights caches.snd).fst (standaloneValidHeaderSomeCycle weights)
        (caches.fst, (standaloneValidHeaderAssemblySourceQuery weights caches.snd).snd)).fst with
      | none => exact both
      | some value => dsimp only; split <;> exact both

theorem standalone_valid_header_some_coupled_fuel_extends (fuel : Nat) (weights : List Nat)
    (caches : StandaloneValidHeaderSomeCoupledCaches) :
    StandaloneValidHeaderSomeCoupledExtends caches (standaloneValidHeaderSomeCoupledFuel fuel weights caches).snd := by
  induction fuel generalizing weights caches with
  | zero => exact standalone_valid_header_some_coupled_extends_refl caches
  | succ fuel ih =>
    cases found : caches.fst.lookup weights with
    | some value => simp only [standaloneValidHeaderSomeCoupledFuel, found]; exact standalone_valid_header_some_coupled_extends_refl caches
    | none =>
      have fresh := standalone_valid_header_some_coupled_fresh_extends (standaloneValidHeaderSomeCoupledFuel fuel) ih weights caches
      rw [standaloneValidHeaderSomeCoupledFuel, found]
      dsimp only
      cases result : (standaloneValidHeaderSomeCoupledFresh (standaloneValidHeaderSomeCoupledFuel fuel) weights caches).fst with
      | none => exact fresh
      | some value =>
        exact ⟨fun key member => standalone_valid_header_some_memo_store_keeps_key _ weights key value (fresh.1 key member), fresh.2⟩

def standaloneValidHeaderSomeCoupledSourceRequests : List (List Nat) → StandaloneValidHeaderSomeCoupledCaches →
    List (Option Int) × StandaloneValidHeaderSomeCoupledCaches
  | [], caches => ([], caches)
  | word :: words, caches =>
    let first := standaloneValidHeaderSomeCoupledSourceQuery word caches
    let later := standaloneValidHeaderSomeCoupledSourceRequests words first.snd
    (first.fst :: later.fst, later.snd)

theorem standalone_valid_header_some_coupled_source_requests_models (words : List (List Nat))
    (domain : ∀ word ∈ words, 0 < word.length ∧ sortedMassList word = word)
    (caches : StandaloneValidHeaderSomeCoupledCaches) (models : StandaloneValidHeaderSomeCoupledModels caches) :
    (standaloneValidHeaderSomeCoupledSourceRequests words caches).fst = words.map (fun word => some (listHeaderMass word : Int)) ∧
      StandaloneValidHeaderSomeCoupledModels (standaloneValidHeaderSomeCoupledSourceRequests words caches).snd := by
  induction words generalizing caches with
  | nil => exact ⟨rfl, models⟩
  | cons word words ih =>
    have allowed := domain word (List.mem_cons_self)
    have first := standalone_valid_header_some_coupled_source_query_models word allowed.1 allowed.2 caches models
    have later := ih (fun key member => domain key (List.mem_cons_of_mem word member)) _ first.2
    constructor
    · change (standaloneValidHeaderSomeCoupledSourceQuery word caches).fst ::
        (standaloneValidHeaderSomeCoupledSourceRequests words _).fst = _
      rw [first.1, later.1]
      rfl
    · exact later.2

theorem standalone_valid_header_some_coupled_source_cold_requests (words : List (List Nat))
    (domain : ∀ word ∈ words, 0 < word.length ∧ sortedMassList word = word) :
    (standaloneValidHeaderSomeCoupledSourceRequests words ([], [], [])).fst = words.map (fun word => some (listHeaderMass word : Int)) ∧
      StandaloneValidHeaderSomeCoupledModels (standaloneValidHeaderSomeCoupledSourceRequests words ([], [], [])).snd :=
  standalone_valid_header_some_coupled_source_requests_models words domain ([], [], []) standalone_valid_header_some_coupled_empty_models

theorem standalone_valid_header_some_coupled_source_requests_extends (words : List (List Nat))
    (caches : StandaloneValidHeaderSomeCoupledCaches) :
    StandaloneValidHeaderSomeCoupledExtends caches (standaloneValidHeaderSomeCoupledSourceRequests words caches).snd := by
  induction words generalizing caches with
  | nil => exact standalone_valid_header_some_coupled_extends_refl caches
  | cons word words ih =>
    exact standalone_valid_header_some_coupled_extends_trans caches _ _
      (standalone_valid_header_some_coupled_fuel_extends (word.length + 1) word caches) (ih _)

theorem standalone_valid_header_some_coupled_source_requests_all_present (words : List (List Nat))
    (domain : ∀ word ∈ words, 0 < word.length ∧ sortedMassList word = word)
    (caches : StandaloneValidHeaderSomeCoupledCaches) (models : StandaloneValidHeaderSomeCoupledModels caches)
    (key : List Nat) (member : key ∈ words) :
    key ∈ (standaloneValidHeaderSomeCoupledSourceRequests words caches).snd.fst.map Prod.fst := by
  induction words generalizing caches with
  | nil => cases member
  | cons word words ih =>
    have allowed := domain word (List.mem_cons_self)
    have first := standalone_valid_header_some_coupled_source_query_models word allowed.1 allowed.2 caches models
    have tailDomain : ∀ next ∈ words, 0 < next.length ∧ sortedMassList next = next :=
      fun next inside => domain next (List.mem_cons_of_mem word inside)
    rcases List.mem_cons.mp member with same | later
    · subst key
      have present := standalone_valid_header_some_coupled_parent_present (word.length + 1) word caches _ first.1
      have inside : word ∈ (standaloneValidHeaderSomeCoupledSourceQuery word caches).snd.fst.map Prod.fst := by
        obtain ⟨before, after, equal, _⟩ := List.lookup_eq_some_iff.mp present
        apply List.mem_map.mpr
        refine ⟨(word, (listHeaderMass word : Int)), ?_, rfl⟩
        change (word, (listHeaderMass word : Int)) ∈ (standaloneValidHeaderSomeCoupledFuel (word.length + 1) word caches).snd.fst
        rw [equal]
        simp
      exact (standalone_valid_header_some_coupled_source_requests_extends words _).1 word inside
    · exact ih tailDomain _ first.2 later

theorem standalone_valid_header_some_coupled_source_history_lookup (words : List (List Nat))
    (domain : ∀ word ∈ words, 0 < word.length ∧ sortedMassList word = word)
    (caches : StandaloneValidHeaderSomeCoupledCaches) (models : StandaloneValidHeaderSomeCoupledModels caches)
    (key : List Nat) (member : key ∈ words) :
    (standaloneValidHeaderSomeCoupledSourceRequests words caches).snd.fst.lookup key = some (listHeaderMass key : Int) :=
  standalone_valid_header_some_memo_present_lookup _
    (standalone_valid_header_some_coupled_source_requests_models words domain caches models).2.1 key
    (standalone_valid_header_some_coupled_source_requests_all_present words domain caches models key member)

theorem standalone_valid_header_some_coupled_source_cold_history_lookup (words : List (List Nat))
    (domain : ∀ word ∈ words, 0 < word.length ∧ sortedMassList word = word)
    (key : List Nat) (member : key ∈ words) :
    (standaloneValidHeaderSomeCoupledSourceRequests words ([], [], [])).snd.fst.lookup key = some (listHeaderMass key : Int) :=
  standalone_valid_header_some_coupled_source_history_lookup words domain ([], [], []) standalone_valid_header_some_coupled_empty_models key member

end ReducibleFlow.Formal

