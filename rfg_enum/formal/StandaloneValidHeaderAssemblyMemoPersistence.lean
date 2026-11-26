module
public import StandaloneValidHeaderAssemblyMemoEvaluator

@[expose] public section

/-! No eviction in EITHER component of actual coupled assembly execution.
Every key accumulated by a query remains available to later queries. -/
namespace ReducibleFlow.Formal

def StandaloneValidHeaderAssemblyCachesExtends (before after : StandaloneValidHeaderAssemblyCaches) : Prop :=
  (∀ word ∈ before.fst.map Prod.fst, word ∈ after.fst.map Prod.fst) ∧
  (∀ word ∈ before.snd.map Prod.fst, word ∈ after.snd.map Prod.fst)

theorem standalone_valid_header_assembly_caches_extends_refl (caches : StandaloneValidHeaderAssemblyCaches) :
    StandaloneValidHeaderAssemblyCachesExtends caches caches := ⟨fun _ member => member, fun _ member => member⟩

theorem standalone_valid_header_assembly_caches_extends_trans (first second third : StandaloneValidHeaderAssemblyCaches)
    (before : StandaloneValidHeaderAssemblyCachesExtends first second)
    (after : StandaloneValidHeaderAssemblyCachesExtends second third) :
    StandaloneValidHeaderAssemblyCachesExtends first third :=
  ⟨fun word member => after.1 word (before.1 word member), fun word member => after.2 word (before.2 word member)⟩

theorem standalone_valid_header_assembly_memo_blocks_extends (query : StandaloneValidHeaderAssemblyMemoQuery)
    (keeps : ∀ word caches, StandaloneValidHeaderAssemblyCachesExtends caches (query word caches).snd)
    (choice : List Nat × List Nat × Nat) (blocks : FiniteWeightedTable Nat)
    (entries : FiniteWeightedTable (List Nat)) (caches : StandaloneValidHeaderAssemblyCaches) :
    StandaloneValidHeaderAssemblyCachesExtends caches
      (standaloneValidHeaderAssemblyMemoBlocks query choice blocks entries caches).snd := by
  induction blocks generalizing entries caches with
  | nil => exact standalone_valid_header_assembly_caches_extends_refl caches
  | cons block blocks ih =>
    exact standalone_valid_header_assembly_caches_extends_trans caches (query choice.snd.fst caches).snd _
      (keeps choice.snd.fst caches) (ih _ _)

theorem standalone_valid_header_assembly_memo_choices_extends (query : StandaloneValidHeaderAssemblyMemoQuery)
    (keeps : ∀ word caches, StandaloneValidHeaderAssemblyCachesExtends caches (query word caches).snd)
    (head : Nat) (choices : List (List Nat × List Nat × Nat))
    (entries : FiniteWeightedTable (List Nat)) (caches : StandaloneValidHeaderAssemblyCaches) :
    StandaloneValidHeaderAssemblyCachesExtends caches
      (standaloneValidHeaderAssemblyMemoChoices query head choices entries caches).snd := by
  induction choices generalizing entries caches with
  | nil => exact standalone_valid_header_assembly_caches_extends_refl caches
  | cons choice choices ih =>
    have block : StandaloneValidHeaderAssemblyCachesExtends caches
        (caches.fst, (standaloneValidHeaderBlockSourceQuery (sortedMassList (head :: choice.fst)) caches.snd).snd) :=
      ⟨fun _ member => member, fun word member => standalone_valid_header_leaf_query_keep_keys
        standaloneValidHeaderBlockRow (sortedMassList (head :: choice.fst)) word caches.snd member⟩
    have selected := standalone_valid_header_assembly_memo_blocks_extends query keeps choice
      (standaloneValidHeaderBlockSourceQuery (sortedMassList (head :: choice.fst)) caches.snd).fst entries
      (caches.fst, (standaloneValidHeaderBlockSourceQuery (sortedMassList (head :: choice.fst)) caches.snd).snd)
    exact standalone_valid_header_assembly_caches_extends_trans caches _ _
      (standalone_valid_header_assembly_caches_extends_trans caches _ _ block selected) (ih _ _)

theorem standalone_valid_header_assembly_memo_fresh_extends (query : StandaloneValidHeaderAssemblyMemoQuery)
    (keeps : ∀ word caches, StandaloneValidHeaderAssemblyCachesExtends caches (query word caches).snd)
    (word : List Nat) (caches : StandaloneValidHeaderAssemblyCaches) :
    StandaloneValidHeaderAssemblyCachesExtends caches (standaloneValidHeaderAssemblyMemoFresh query word caches).snd := by
  cases word with
  | nil => exact standalone_valid_header_assembly_caches_extends_refl caches
  | cons head tail => exact standalone_valid_header_assembly_memo_choices_extends query keeps head _ [] caches

theorem standalone_valid_header_assembly_memo_query_extends (fuel : Nat) (word : List Nat)
    (caches : StandaloneValidHeaderAssemblyCaches) :
    StandaloneValidHeaderAssemblyCachesExtends caches (standaloneValidHeaderAssemblyMemoQuery fuel word caches).snd := by
  induction fuel generalizing word caches with
  | zero => exact standalone_valid_header_assembly_caches_extends_refl caches
  | succ fuel ih =>
    cases found : caches.fst.lookup word with
    | some table => simp only [standaloneValidHeaderAssemblyMemoQuery, found]; exact standalone_valid_header_assembly_caches_extends_refl caches
    | none =>
      have fresh := standalone_valid_header_assembly_memo_fresh_extends (standaloneValidHeaderAssemblyMemoQuery fuel) ih word caches
      rw [standaloneValidHeaderAssemblyMemoQuery, found]
      exact ⟨fun wanted member => standalone_valid_header_assembly_memo_store_keeps_key _ word wanted _ (fresh.1 wanted member), fresh.2⟩

def standaloneValidHeaderAssemblySourceRequests : List (List Nat) → StandaloneValidHeaderAssemblyCaches →
    List (FiniteWeightedTable (List Nat)) × StandaloneValidHeaderAssemblyCaches
  | [], caches => ([], caches)
  | word :: words, caches =>
    let first := standaloneValidHeaderAssemblySourceQuery word caches
    let later := standaloneValidHeaderAssemblySourceRequests words first.snd
    (first.fst :: later.fst, later.snd)

theorem standalone_valid_header_assembly_source_requests_models (words : List (List Nat))
    (caches : StandaloneValidHeaderAssemblyCaches) (models : StandaloneValidHeaderAssemblyCachesModels caches) :
    (standaloneValidHeaderAssemblySourceRequests words caches).fst = words.map standaloneValidHeaderAssemblies ∧
      StandaloneValidHeaderAssemblyCachesModels (standaloneValidHeaderAssemblySourceRequests words caches).snd := by
  induction words generalizing caches with
  | nil => exact ⟨rfl, models⟩
  | cons word words ih =>
    have first := standalone_valid_header_assembly_source_query_models word caches models
    have later := ih _ first.2
    constructor
    · change (standaloneValidHeaderAssemblySourceQuery word caches).fst ::
        (standaloneValidHeaderAssemblySourceRequests words _).fst = _
      rw [first.1, later.1]
      rfl
    · exact later.2

theorem standalone_valid_header_assembly_source_cold_requests (words : List (List Nat)) :
    (standaloneValidHeaderAssemblySourceRequests words ([], [])).fst = words.map standaloneValidHeaderAssemblies ∧
      StandaloneValidHeaderAssemblyCachesModels (standaloneValidHeaderAssemblySourceRequests words ([], [])).snd :=
  standalone_valid_header_assembly_source_requests_models words ([], []) standalone_valid_header_assembly_caches_empty_models

theorem standalone_valid_header_assembly_source_requests_extends (words : List (List Nat))
    (caches : StandaloneValidHeaderAssemblyCaches) :
    StandaloneValidHeaderAssemblyCachesExtends caches (standaloneValidHeaderAssemblySourceRequests words caches).snd := by
  induction words generalizing caches with
  | nil => exact standalone_valid_header_assembly_caches_extends_refl caches
  | cons word words ih =>
    exact standalone_valid_header_assembly_caches_extends_trans caches _ _
      (standalone_valid_header_assembly_memo_query_extends (word.length + 1) word caches) (ih _)

theorem standalone_valid_header_assembly_source_requests_all_present (words : List (List Nat))
    (caches : StandaloneValidHeaderAssemblyCaches) (word : List Nat) (member : word ∈ words) :
    word ∈ (standaloneValidHeaderAssemblySourceRequests words caches).snd.fst.map Prod.fst := by
  induction words generalizing caches with
  | nil => cases member
  | cons head words ih =>
    rcases List.mem_cons.mp member with same | later
    · subst word
      have present := standalone_valid_header_assembly_memo_parent_present (head.length + 1) head (by omega) caches
      have inside : head ∈ (standaloneValidHeaderAssemblySourceQuery head caches).snd.fst.map Prod.fst := by
        obtain ⟨before, after, equal, _⟩ := List.lookup_eq_some_iff.mp present
        apply List.mem_map.mpr
        refine ⟨(head, (standaloneValidHeaderAssemblySourceQuery head caches).fst), ?_, rfl⟩
        change (head, (standaloneValidHeaderAssemblyMemoQuery (head.length + 1) head caches).fst) ∈
          (standaloneValidHeaderAssemblyMemoQuery (head.length + 1) head caches).snd.fst
        rw [equal]
        simp
      exact (standalone_valid_header_assembly_source_requests_extends words _).1 head inside
    · exact ih _ later

theorem standalone_valid_header_assembly_memo_present_lookup (memo : StandaloneValidHeaderAssemblyMemo)
    (models : StandaloneValidHeaderAssemblyMemoModels memo) (word : List Nat)
    (member : word ∈ memo.map Prod.fst) : memo.lookup word = some (standaloneValidHeaderAssemblies word) := by
  cases found : memo.lookup word with
  | some value => exact congrArg some (standalone_valid_header_assembly_memo_lookup memo models word value found)
  | none =>
    obtain ⟨entry, inside, same⟩ := List.mem_map.mp member
    have different := (List.lookup_eq_none_iff.mp found) entry inside
    rw [same] at different
    simp only [bne_self_eq_false] at different
    cases different

theorem standalone_valid_header_assembly_source_history_lookup (words : List (List Nat))
    (caches : StandaloneValidHeaderAssemblyCaches) (models : StandaloneValidHeaderAssemblyCachesModels caches)
    (word : List Nat) (member : word ∈ words) :
    (standaloneValidHeaderAssemblySourceRequests words caches).snd.fst.lookup word =
      some (standaloneValidHeaderAssemblies word) :=
  standalone_valid_header_assembly_memo_present_lookup _
    (standalone_valid_header_assembly_source_requests_models words caches models).2.1 word
    (standalone_valid_header_assembly_source_requests_all_present words caches word member)

theorem standalone_valid_header_assembly_source_cold_history_lookup (words : List (List Nat))
    (word : List Nat) (member : word ∈ words) :
    (standaloneValidHeaderAssemblySourceRequests words ([], [])).snd.fst.lookup word =
      some (standaloneValidHeaderAssemblies word) :=
  standalone_valid_header_assembly_source_history_lookup words ([], []) standalone_valid_header_assembly_caches_empty_models word member

end ReducibleFlow.Formal

