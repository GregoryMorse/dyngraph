module
public import StandaloneValidHeaderTwoCoupledEvaluator

@[expose] public section

/-! ALL SIX key sets retained through actual queries, failures and
valid cold-warm histories. No cache is replaced by an assumed oracle. -/
namespace ReducibleFlow.Formal

def StandaloneValidHeaderTwoCoupledExtends (before after : StandaloneValidHeaderTwoCoupledCaches) : Prop :=
  (∀ key ∈ before.fst.map Prod.fst, key ∈ after.fst.map Prod.fst) ∧
  (∀ key ∈ before.snd.fst.map Prod.fst, key ∈ after.snd.fst.map Prod.fst) ∧
    StandaloneValidHeaderTwoAssemblyCachesExtends before.snd.snd after.snd.snd

theorem standalone_valid_header_two_coupled_extends_refl (caches : StandaloneValidHeaderTwoCoupledCaches) :
    StandaloneValidHeaderTwoCoupledExtends caches caches :=
  ⟨fun _ member => member, fun _ member => member, fun _ member => member,
    standalone_valid_header_two_assembly_helpers_extends_refl caches.snd.snd.snd⟩

theorem standalone_valid_header_two_coupled_extends_trans (first second third : StandaloneValidHeaderTwoCoupledCaches)
    (before : StandaloneValidHeaderTwoCoupledExtends first second)
    (after : StandaloneValidHeaderTwoCoupledExtends second third) :
    StandaloneValidHeaderTwoCoupledExtends first third :=
  ⟨fun key member => after.1 key (before.1 key member), fun key member => after.2.1 key (before.2.1 key member),
    fun key member => after.2.2.1 key (before.2.2.1 key member),
    standalone_valid_header_two_assembly_helpers_extends_trans first.snd.snd.snd second.snd.snd.snd third.snd.snd.snd before.2.2.2 after.2.2.2⟩

theorem standalone_valid_header_two_coupled_rows_extends (query : StandaloneValidHeaderTwoCoupledQuery)
    (keeps : ∀ word current, StandaloneValidHeaderTwoCoupledExtends current (query word current).snd)
    (key : StandaloneValidHeaderTwoKey) (rows : FiniteWeightedTable StandaloneValidHeaderTwoKey) (total : Int)
    (caches : StandaloneValidHeaderTwoCoupledCaches) :
    StandaloneValidHeaderTwoCoupledExtends caches (standaloneValidHeaderTwoCoupledRows query key rows total caches).snd := by
  induction rows generalizing total caches with
  | nil => exact standalone_valid_header_two_coupled_extends_refl caches
  | cons entry rows ih =>
    by_cases full : entry.fst.snd.snd.length = key.snd.snd.length
    · rw [standaloneValidHeaderTwoCoupledRows, ite_eq_left full]
      by_cases assertion : entry.fst = key ∧ entry.snd = 1
      · rw [ite_eq_left assertion]; exact ih total caches
      · rw [ite_eq_right assertion]; exact standalone_valid_header_two_coupled_extends_refl caches
    · rw [standaloneValidHeaderTwoCoupledRows, ite_eq_right full]
      dsimp only
      cases found : (query entry.fst caches).fst with
      | none => exact keeps entry.fst caches
      | some value => exact standalone_valid_header_two_coupled_extends_trans caches _ _ (keeps entry.fst caches) (ih _ _)

theorem standalone_valid_header_two_coupled_fresh_extends (query : StandaloneValidHeaderTwoCoupledQuery)
    (keeps : ∀ word current, StandaloneValidHeaderTwoCoupledExtends current (query word current).snd)
    (key : StandaloneValidHeaderTwoKey) (caches : StandaloneValidHeaderTwoCoupledCaches) :
    StandaloneValidHeaderTwoCoupledExtends caches (standaloneValidHeaderTwoCoupledFresh query key caches).snd := by
  unfold standaloneValidHeaderTwoCoupledFresh
  split
  · have helpers : StandaloneValidHeaderTwoCoupledExtends caches
        (caches.fst, (standaloneValidHeaderTerminalSourceQuery key.fst key.snd.fst key.snd.snd caches.snd.fst).snd,
          (standaloneValidHeaderTwoAssemblySourceQuery key caches.snd.snd).snd) :=
      ⟨fun _ member => member, fun wanted member => standalone_valid_header_terminal_memo_query_keeps_keys
          (key.snd.snd.length + 1) key.fst key.snd.fst key.snd.snd caches.snd.fst wanted member,
        standalone_valid_header_two_assembly_source_query_extends key caches.snd.snd⟩
    have rows := standalone_valid_header_two_coupled_rows_extends query keeps key
      (standaloneValidHeaderTwoAssemblySourceQuery key caches.snd.snd).fst
      (((standaloneValidHeaderTerminalSourceQuery key.fst key.snd.fst key.snd.snd caches.snd.fst).fst).map Prod.snd).sum
      (caches.fst, (standaloneValidHeaderTerminalSourceQuery key.fst key.snd.fst key.snd.snd caches.snd.fst).snd,
        (standaloneValidHeaderTwoAssemblySourceQuery key caches.snd.snd).snd)
    have both := standalone_valid_header_two_coupled_extends_trans caches _ _ helpers rows
    dsimp only
    cases result : (standaloneValidHeaderTwoCoupledRows query key
      (standaloneValidHeaderTwoAssemblySourceQuery key caches.snd.snd).fst
      (((standaloneValidHeaderTerminalSourceQuery key.fst key.snd.fst key.snd.snd caches.snd.fst).fst).map Prod.snd).sum
      (caches.fst, (standaloneValidHeaderTerminalSourceQuery key.fst key.snd.fst key.snd.snd caches.snd.fst).snd,
        (standaloneValidHeaderTwoAssemblySourceQuery key caches.snd.snd).snd)).fst with
    | none => exact both
    | some value => dsimp only; split <;> exact both
  · exact standalone_valid_header_two_coupled_extends_refl caches

theorem standalone_valid_header_two_coupled_fuel_extends (fuel : Nat) (key : StandaloneValidHeaderTwoKey)
    (caches : StandaloneValidHeaderTwoCoupledCaches) :
    StandaloneValidHeaderTwoCoupledExtends caches (standaloneValidHeaderTwoCoupledFuel fuel key caches).snd := by
  induction fuel generalizing key caches with
  | zero => exact standalone_valid_header_two_coupled_extends_refl caches
  | succ fuel ih =>
    cases found : caches.fst.lookup key with
    | some value => simp only [standaloneValidHeaderTwoCoupledFuel, found]; exact standalone_valid_header_two_coupled_extends_refl caches
    | none =>
      have fresh := standalone_valid_header_two_coupled_fresh_extends (standaloneValidHeaderTwoCoupledFuel fuel) ih key caches
      rw [standaloneValidHeaderTwoCoupledFuel, found]
      dsimp only
      cases result : (standaloneValidHeaderTwoCoupledFresh (standaloneValidHeaderTwoCoupledFuel fuel) key caches).fst with
      | none => exact fresh
      | some value =>
        exact ⟨fun wanted member => standalone_valid_header_two_memo_store_keeps_key _ key wanted value (fresh.1 wanted member), fresh.2⟩

def standaloneValidHeaderTwoCoupledSourceRequests : List StandaloneValidHeaderTwoKey → StandaloneValidHeaderTwoCoupledCaches →
    List (Option Int) × StandaloneValidHeaderTwoCoupledCaches
  | [], caches => ([], caches)
  | key :: keys, caches =>
    let first := standaloneValidHeaderTwoCoupledSourceQuery key caches
    let later := standaloneValidHeaderTwoCoupledSourceRequests keys first.snd
    (first.fst :: later.fst, later.snd)

theorem standalone_valid_header_two_coupled_source_requests_models (keys : List StandaloneValidHeaderTwoKey)
    (domain : ∀ key ∈ keys, 0 < key.fst ∧ key.fst ≤ key.snd.fst ∧ sortedMassList key.snd.snd = key.snd.snd)
    (caches : StandaloneValidHeaderTwoCoupledCaches) (models : StandaloneValidHeaderTwoCoupledModels caches) :
    (standaloneValidHeaderTwoCoupledSourceRequests keys caches).fst = keys.map (fun key => some (listTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int)) ∧
      StandaloneValidHeaderTwoCoupledModels (standaloneValidHeaderTwoCoupledSourceRequests keys caches).snd := by
  induction keys generalizing caches with
  | nil => exact ⟨rfl, models⟩
  | cons key keys ih =>
    have allowed := domain key (List.mem_cons_self)
    have first := standalone_valid_header_two_coupled_source_query_models key allowed.1 allowed.2.1 allowed.2.2 caches models
    have later := ih (fun next member => domain next (List.mem_cons_of_mem key member)) _ first.2
    constructor
    · change (standaloneValidHeaderTwoCoupledSourceQuery key caches).fst ::
        (standaloneValidHeaderTwoCoupledSourceRequests keys _).fst = _
      rw [first.1, later.1]
      rfl
    · exact later.2

theorem standalone_valid_header_two_coupled_source_cold_requests (keys : List StandaloneValidHeaderTwoKey)
    (domain : ∀ key ∈ keys, 0 < key.fst ∧ key.fst ≤ key.snd.fst ∧ sortedMassList key.snd.snd = key.snd.snd) :
    (standaloneValidHeaderTwoCoupledSourceRequests keys ([], [], [], [], [], [])).fst = keys.map (fun key => some (listTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int)) ∧
      StandaloneValidHeaderTwoCoupledModels (standaloneValidHeaderTwoCoupledSourceRequests keys ([], [], [], [], [], [])).snd :=
  standalone_valid_header_two_coupled_source_requests_models keys domain ([], [], [], [], [], []) standalone_valid_header_two_coupled_empty_models

theorem standalone_valid_header_two_coupled_source_requests_extends (keys : List StandaloneValidHeaderTwoKey)
    (caches : StandaloneValidHeaderTwoCoupledCaches) :
    StandaloneValidHeaderTwoCoupledExtends caches (standaloneValidHeaderTwoCoupledSourceRequests keys caches).snd := by
  induction keys generalizing caches with
  | nil => exact standalone_valid_header_two_coupled_extends_refl caches
  | cons key keys ih =>
    exact standalone_valid_header_two_coupled_extends_trans caches _ _
      (standalone_valid_header_two_coupled_fuel_extends (key.snd.snd.length + 1) key caches) (ih _)

theorem standalone_valid_header_two_coupled_source_requests_all_present (keys : List StandaloneValidHeaderTwoKey)
    (domain : ∀ key ∈ keys, 0 < key.fst ∧ key.fst ≤ key.snd.fst ∧ sortedMassList key.snd.snd = key.snd.snd)
    (caches : StandaloneValidHeaderTwoCoupledCaches) (models : StandaloneValidHeaderTwoCoupledModels caches)
    (key : StandaloneValidHeaderTwoKey) (member : key ∈ keys) :
    key ∈ (standaloneValidHeaderTwoCoupledSourceRequests keys caches).snd.fst.map Prod.fst := by
  induction keys generalizing caches with
  | nil => cases member
  | cons head keys ih =>
    have allowed := domain head (List.mem_cons_self)
    have first := standalone_valid_header_two_coupled_source_query_models head allowed.1 allowed.2.1 allowed.2.2 caches models
    have tailDomain : ∀ next ∈ keys, 0 < next.fst ∧ next.fst ≤ next.snd.fst ∧ sortedMassList next.snd.snd = next.snd.snd :=
      fun next inside => domain next (List.mem_cons_of_mem head inside)
    rcases List.mem_cons.mp member with same | later
    · subst key
      have present := standalone_valid_header_two_coupled_parent_present (head.snd.snd.length + 1) head caches _ first.1
      have inside : head ∈ (standaloneValidHeaderTwoCoupledSourceQuery head caches).snd.fst.map Prod.fst := by
        obtain ⟨before, after, equal, _⟩ := List.lookup_eq_some_iff.mp present
        apply List.mem_map.mpr
        refine ⟨(head, (listTwoHeaderMass head.fst head.snd.fst head.snd.snd : Int)), ?_, rfl⟩
        change (head, (listTwoHeaderMass head.fst head.snd.fst head.snd.snd : Int)) ∈
          (standaloneValidHeaderTwoCoupledFuel (head.snd.snd.length + 1) head caches).snd.fst
        rw [equal]
        simp
      exact (standalone_valid_header_two_coupled_source_requests_extends keys _).1 head inside
    · exact ih tailDomain _ first.2 later

theorem standalone_valid_header_two_coupled_source_history_lookup (keys : List StandaloneValidHeaderTwoKey)
    (domain : ∀ key ∈ keys, 0 < key.fst ∧ key.fst ≤ key.snd.fst ∧ sortedMassList key.snd.snd = key.snd.snd)
    (caches : StandaloneValidHeaderTwoCoupledCaches) (models : StandaloneValidHeaderTwoCoupledModels caches)
    (key : StandaloneValidHeaderTwoKey) (member : key ∈ keys) :
    (standaloneValidHeaderTwoCoupledSourceRequests keys caches).snd.fst.lookup key = some (listTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int) :=
  standalone_valid_header_two_memo_present_lookup _
    (standalone_valid_header_two_coupled_source_requests_models keys domain caches models).2.1 key
    (standalone_valid_header_two_coupled_source_requests_all_present keys domain caches models key member)

theorem standalone_valid_header_two_coupled_source_cold_history_lookup (keys : List StandaloneValidHeaderTwoKey)
    (domain : ∀ key ∈ keys, 0 < key.fst ∧ key.fst ≤ key.snd.fst ∧ sortedMassList key.snd.snd = key.snd.snd)
    (key : StandaloneValidHeaderTwoKey) (member : key ∈ keys) :
    (standaloneValidHeaderTwoCoupledSourceRequests keys ([], [], [], [], [], [])).snd.fst.lookup key = some (listTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int) :=
  standalone_valid_header_two_coupled_source_history_lookup keys domain ([], [], [], [], [], []) standalone_valid_header_two_coupled_empty_models key member

end ReducibleFlow.Formal

