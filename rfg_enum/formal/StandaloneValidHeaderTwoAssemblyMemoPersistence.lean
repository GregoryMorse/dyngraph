module
public import StandaloneValidHeaderTwoAssemblyMemoEvaluator

@[expose] public section

/-! Shared root-block and both ordinary helper caches, plus own-cache,
retain all earlier keys through actual nested execution and histories. -/
namespace ReducibleFlow.Formal

def StandaloneValidHeaderTwoAssemblyHelpersExtends (before after : StandaloneValidHeaderTwoAssemblyHelpers) : Prop :=
  (∀ key ∈ before.fst.map Prod.fst, key ∈ after.fst.map Prod.fst) ∧
    StandaloneValidHeaderAssemblyCachesExtends before.snd after.snd

theorem standalone_valid_header_two_assembly_helpers_extends_refl (helpers : StandaloneValidHeaderTwoAssemblyHelpers) :
    StandaloneValidHeaderTwoAssemblyHelpersExtends helpers helpers :=
  ⟨fun _ member => member, standalone_valid_header_assembly_caches_extends_refl helpers.snd⟩

theorem standalone_valid_header_two_assembly_helpers_extends_trans (first second third : StandaloneValidHeaderTwoAssemblyHelpers)
    (before : StandaloneValidHeaderTwoAssemblyHelpersExtends first second)
    (after : StandaloneValidHeaderTwoAssemblyHelpersExtends second third) :
    StandaloneValidHeaderTwoAssemblyHelpersExtends first third :=
  ⟨fun key member => after.1 key (before.1 key member),
    standalone_valid_header_assembly_caches_extends_trans first.snd second.snd third.snd before.2 after.2⟩

theorem standalone_valid_header_two_assembly_memo_right_blocks_extends (first : Nat × Int) (multiplicity : Int) (rest : List Nat)
    (blocks : FiniteWeightedTable Nat) (entries : FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey)
    (helpers : StandaloneValidHeaderTwoAssemblyHelpers) :
    StandaloneValidHeaderTwoAssemblyHelpersExtends helpers
      (standaloneValidHeaderTwoAssemblyMemoRightBlocks first multiplicity rest blocks entries helpers).snd := by
  induction blocks generalizing entries helpers with
  | nil => exact standalone_valid_header_two_assembly_helpers_extends_refl helpers
  | cons second blocks ih =>
    have child : StandaloneValidHeaderTwoAssemblyHelpersExtends helpers
        (helpers.fst, (standaloneValidHeaderAssemblySourceQuery rest helpers.snd).snd) :=
      ⟨fun _ member => member, standalone_valid_header_assembly_memo_query_extends (rest.length + 1) rest helpers.snd⟩
    exact standalone_valid_header_two_assembly_helpers_extends_trans helpers _ _ child (ih _ _)

theorem standalone_valid_header_two_assembly_memo_left_blocks_extends (b : Nat) (right rest : List Nat) (multiplicity : Int)
    (blocks : FiniteWeightedTable Nat) (entries : FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey)
    (helpers : StandaloneValidHeaderTwoAssemblyHelpers) :
    StandaloneValidHeaderTwoAssemblyHelpersExtends helpers
      (standaloneValidHeaderTwoAssemblyMemoLeftBlocks b right rest multiplicity blocks entries helpers).snd := by
  induction blocks generalizing entries helpers with
  | nil => exact standalone_valid_header_two_assembly_helpers_extends_refl helpers
  | cons first blocks ih =>
    have queried : StandaloneValidHeaderTwoAssemblyHelpersExtends helpers
        ((standaloneValidHeaderRootBlockSourceQuery b right helpers.fst).snd, helpers.snd) :=
      ⟨fun key member => standalone_valid_header_leaf_query_keep_keys
        (fun word : Nat × List Nat => standaloneValidHeaderRootBlockRow word.fst word.snd) (b, right) key helpers.fst member,
        standalone_valid_header_assembly_caches_extends_refl helpers.snd⟩
    have inner := standalone_valid_header_two_assembly_memo_right_blocks_extends first multiplicity rest
      (standaloneValidHeaderRootBlockSourceQuery b right helpers.fst).fst entries
      ((standaloneValidHeaderRootBlockSourceQuery b right helpers.fst).snd, helpers.snd)
    exact standalone_valid_header_two_assembly_helpers_extends_trans helpers _ _
      (standalone_valid_header_two_assembly_helpers_extends_trans helpers _ _ queried inner) (ih _ _)

theorem standalone_valid_header_two_assembly_memo_right_choices_extends (a b : Nat) (left : List Nat × List Nat × Nat)
    (choices : List (List Nat × List Nat × Nat)) (entries : FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey)
    (helpers : StandaloneValidHeaderTwoAssemblyHelpers) :
    StandaloneValidHeaderTwoAssemblyHelpersExtends helpers
      (standaloneValidHeaderTwoAssemblyMemoRightChoices a b left choices entries helpers).snd := by
  induction choices generalizing entries helpers with
  | nil => exact standalone_valid_header_two_assembly_helpers_extends_refl helpers
  | cons right choices ih =>
    have queried : StandaloneValidHeaderTwoAssemblyHelpersExtends helpers
        ((standaloneValidHeaderRootBlockSourceQuery a left.fst helpers.fst).snd, helpers.snd) :=
      ⟨fun key member => standalone_valid_header_leaf_query_keep_keys
        (fun word : Nat × List Nat => standaloneValidHeaderRootBlockRow word.fst word.snd) (a, left.fst) key helpers.fst member,
        standalone_valid_header_assembly_caches_extends_refl helpers.snd⟩
    have inner := standalone_valid_header_two_assembly_memo_left_blocks_extends b right.fst right.snd.fst
      ((left.snd.snd : Int) * (right.snd.snd : Int)) (standaloneValidHeaderRootBlockSourceQuery a left.fst helpers.fst).fst entries
      ((standaloneValidHeaderRootBlockSourceQuery a left.fst helpers.fst).snd, helpers.snd)
    exact standalone_valid_header_two_assembly_helpers_extends_trans helpers _ _
      (standalone_valid_header_two_assembly_helpers_extends_trans helpers _ _ queried inner) (ih _ _)

theorem standalone_valid_header_two_assembly_memo_left_choices_extends (a b : Nat)
    (choices : List (List Nat × List Nat × Nat)) (entries : FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey)
    (helpers : StandaloneValidHeaderTwoAssemblyHelpers) :
    StandaloneValidHeaderTwoAssemblyHelpersExtends helpers
      (standaloneValidHeaderTwoAssemblyMemoLeftChoices a b choices entries helpers).snd := by
  induction choices generalizing entries helpers with
  | nil => exact standalone_valid_header_two_assembly_helpers_extends_refl helpers
  | cons left choices ih =>
    exact standalone_valid_header_two_assembly_helpers_extends_trans helpers _ _
      (standalone_valid_header_two_assembly_memo_right_choices_extends a b left (standaloneValidHeaderSubsetPairs left.snd.fst) entries helpers) (ih _ _)

theorem standalone_valid_header_two_assembly_memo_fresh_extends (key : StandaloneValidHeaderTwoAssemblyKey)
    (helpers : StandaloneValidHeaderTwoAssemblyHelpers) :
    StandaloneValidHeaderTwoAssemblyHelpersExtends helpers (standaloneValidHeaderTwoAssemblyMemoFresh key helpers).snd :=
  standalone_valid_header_two_assembly_memo_left_choices_extends key.fst key.snd.fst _ [] helpers

def StandaloneValidHeaderTwoAssemblyCachesExtends (before after : StandaloneValidHeaderTwoAssemblyCaches) : Prop :=
  (∀ key ∈ before.fst.map Prod.fst, key ∈ after.fst.map Prod.fst) ∧
    StandaloneValidHeaderTwoAssemblyHelpersExtends before.snd after.snd

theorem standalone_valid_header_two_assembly_source_query_extends (key : StandaloneValidHeaderTwoAssemblyKey)
    (caches : StandaloneValidHeaderTwoAssemblyCaches) :
    StandaloneValidHeaderTwoAssemblyCachesExtends caches (standaloneValidHeaderTwoAssemblySourceQuery key caches).snd := by
  cases found : caches.fst.lookup key with
  | some table =>
    simp only [standaloneValidHeaderTwoAssemblySourceQuery, found]
    exact ⟨fun _ member => member, standalone_valid_header_two_assembly_helpers_extends_refl caches.snd⟩
  | none =>
    rw [standaloneValidHeaderTwoAssemblySourceQuery, found]
    exact ⟨fun wanted member => standalone_valid_header_two_assembly_memo_store_keeps_key _ key wanted _ member,
      standalone_valid_header_two_assembly_memo_fresh_extends key caches.snd⟩

def standaloneValidHeaderTwoAssemblySourceRequests : List StandaloneValidHeaderTwoAssemblyKey → StandaloneValidHeaderTwoAssemblyCaches →
    List (FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey) × StandaloneValidHeaderTwoAssemblyCaches
  | [], caches => ([], caches)
  | key :: keys, caches =>
    let first := standaloneValidHeaderTwoAssemblySourceQuery key caches
    let later := standaloneValidHeaderTwoAssemblySourceRequests keys first.snd
    (first.fst :: later.fst, later.snd)

theorem standalone_valid_header_two_assembly_source_requests_models (keys : List StandaloneValidHeaderTwoAssemblyKey)
    (caches : StandaloneValidHeaderTwoAssemblyCaches) (models : StandaloneValidHeaderTwoAssemblyCachesModels caches) :
    (standaloneValidHeaderTwoAssemblySourceRequests keys caches).fst = keys.map standaloneValidHeaderTwoAssemblyTable ∧
      StandaloneValidHeaderTwoAssemblyCachesModels (standaloneValidHeaderTwoAssemblySourceRequests keys caches).snd := by
  induction keys generalizing caches with
  | nil => exact ⟨rfl, models⟩
  | cons key keys ih =>
    have first := standalone_valid_header_two_assembly_source_query_models key caches models
    have later := ih _ first.2
    constructor
    · change (standaloneValidHeaderTwoAssemblySourceQuery key caches).fst ::
        (standaloneValidHeaderTwoAssemblySourceRequests keys _).fst = _
      rw [first.1, later.1]
      rfl
    · exact later.2

theorem standalone_valid_header_two_assembly_source_cold_requests (keys : List StandaloneValidHeaderTwoAssemblyKey) :
    (standaloneValidHeaderTwoAssemblySourceRequests keys ([], [], [], [])).fst = keys.map standaloneValidHeaderTwoAssemblyTable ∧
      StandaloneValidHeaderTwoAssemblyCachesModels (standaloneValidHeaderTwoAssemblySourceRequests keys ([], [], [], [])).snd :=
  standalone_valid_header_two_assembly_source_requests_models keys ([], [], [], []) standalone_valid_header_two_assembly_caches_empty_models

theorem standalone_valid_header_two_assembly_source_requests_extends (keys : List StandaloneValidHeaderTwoAssemblyKey)
    (caches : StandaloneValidHeaderTwoAssemblyCaches) :
    StandaloneValidHeaderTwoAssemblyCachesExtends caches (standaloneValidHeaderTwoAssemblySourceRequests keys caches).snd := by
  induction keys generalizing caches with
  | nil => exact ⟨fun _ member => member, standalone_valid_header_two_assembly_helpers_extends_refl caches.snd⟩
  | cons key keys ih =>
    have first := standalone_valid_header_two_assembly_source_query_extends key caches
    have later := ih (standaloneValidHeaderTwoAssemblySourceQuery key caches).snd
    exact ⟨fun word member => later.1 word (first.1 word member),
      standalone_valid_header_two_assembly_helpers_extends_trans caches.snd _ _ first.2 later.2⟩

theorem standalone_valid_header_two_assembly_source_requests_all_present (keys : List StandaloneValidHeaderTwoAssemblyKey)
    (caches : StandaloneValidHeaderTwoAssemblyCaches) (key : StandaloneValidHeaderTwoAssemblyKey) (member : key ∈ keys) :
    key ∈ (standaloneValidHeaderTwoAssemblySourceRequests keys caches).snd.fst.map Prod.fst := by
  induction keys generalizing caches with
  | nil => cases member
  | cons head keys ih =>
    rcases List.mem_cons.mp member with same | later
    · subst key
      have present := standalone_valid_header_two_assembly_source_parent_present head caches
      have inside : head ∈ (standaloneValidHeaderTwoAssemblySourceQuery head caches).snd.fst.map Prod.fst := by
        obtain ⟨before, after, equal, _⟩ := List.lookup_eq_some_iff.mp present
        apply List.mem_map.mpr
        refine ⟨(head, (standaloneValidHeaderTwoAssemblySourceQuery head caches).fst), ?_, rfl⟩
        rw [equal]
        simp
      exact (standalone_valid_header_two_assembly_source_requests_extends keys _).1 head inside
    · exact ih _ later

theorem standalone_valid_header_two_assembly_memo_present_lookup (memo : StandaloneValidHeaderTwoAssemblyMemo)
    (models : StandaloneValidHeaderTwoAssemblyMemoModels memo) (key : StandaloneValidHeaderTwoAssemblyKey)
    (member : key ∈ memo.map Prod.fst) : memo.lookup key = some (standaloneValidHeaderTwoAssemblyTable key) := by
  cases found : memo.lookup key with
  | some value => exact congrArg some (standalone_valid_header_two_assembly_memo_lookup memo models key value found)
  | none =>
    obtain ⟨entry, inside, same⟩ := List.mem_map.mp member
    have different := (List.lookup_eq_none_iff.mp found) entry inside
    rw [same] at different
    simp only [bne_self_eq_false] at different
    cases different

theorem standalone_valid_header_two_assembly_source_history_lookup (keys : List StandaloneValidHeaderTwoAssemblyKey)
    (caches : StandaloneValidHeaderTwoAssemblyCaches) (models : StandaloneValidHeaderTwoAssemblyCachesModels caches)
    (key : StandaloneValidHeaderTwoAssemblyKey) (member : key ∈ keys) :
    (standaloneValidHeaderTwoAssemblySourceRequests keys caches).snd.fst.lookup key =
      some (standaloneValidHeaderTwoAssemblyTable key) :=
  standalone_valid_header_two_assembly_memo_present_lookup _
    (standalone_valid_header_two_assembly_source_requests_models keys caches models).2.1 key
    (standalone_valid_header_two_assembly_source_requests_all_present keys caches key member)

theorem standalone_valid_header_two_assembly_source_cold_history_lookup (keys : List StandaloneValidHeaderTwoAssemblyKey)
    (key : StandaloneValidHeaderTwoAssemblyKey) (member : key ∈ keys) :
    (standaloneValidHeaderTwoAssemblySourceRequests keys ([], [], [], [])).snd.fst.lookup key =
      some (standaloneValidHeaderTwoAssemblyTable key) :=
  standalone_valid_header_two_assembly_source_history_lookup keys ([], [], [], []) standalone_valid_header_two_assembly_caches_empty_models key member

end ReducibleFlow.Formal

