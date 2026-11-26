module
public import StandaloneValidHeaderAssemblyMemoLoops

@[expose] public section

/-! Actual ordinary assembly OWN recursive cache, coupled to the block
helper cache. Whole signed mass-word tables stored after all child calls.
Length is a proved termination measure, not a finite-prefix substitute. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderAssemblyMemoQuery : Nat → StandaloneValidHeaderAssemblyMemoQuery
  | 0, word, caches => ((caches.fst.lookup word).getD [], caches)
  | fuel + 1, word, caches =>
    match caches.fst.lookup word with
    | some table => (table, caches)
    | none =>
      let fresh := standaloneValidHeaderAssemblyMemoFresh (standaloneValidHeaderAssemblyMemoQuery fuel) word caches
      (fresh.fst, (standaloneValidHeaderAssemblyMemoStore word fresh.fst fresh.snd.fst, fresh.snd.snd))

theorem standalone_valid_header_assembly_memo_query_models (fuel : Nat) (word : List Nat)
    (enough : word.length < fuel) (caches : StandaloneValidHeaderAssemblyCaches)
    (models : StandaloneValidHeaderAssemblyCachesModels caches) :
    (standaloneValidHeaderAssemblyMemoQuery fuel word caches).fst = standaloneValidHeaderAssemblies word ∧
      StandaloneValidHeaderAssemblyCachesModels (standaloneValidHeaderAssemblyMemoQuery fuel word caches).snd := by
  induction fuel generalizing word caches with
  | zero => omega
  | succ fuel ih =>
    cases found : caches.fst.lookup word with
    | some table =>
      have correct := standalone_valid_header_assembly_memo_lookup caches.fst models.1 word table found
      simp only [standaloneValidHeaderAssemblyMemoQuery, found]
      exact ⟨correct, models⟩
    | none =>
      have callback : StandaloneValidHeaderAssemblyMemoCallback word.length (standaloneValidHeaderAssemblyMemoQuery fuel) := by
        intro child smaller current valid
        exact ih child (by omega) current valid
      have fresh := standalone_valid_header_assembly_memo_fresh_models (standaloneValidHeaderAssemblyMemoQuery fuel)
        word callback caches models
      rw [standaloneValidHeaderAssemblyMemoQuery, found]
      exact ⟨fresh.1, standalone_valid_header_assembly_memo_store_models _ fresh.2.1 word _ fresh.1, fresh.2.2⟩

theorem standalone_valid_header_assembly_memo_cache_hit (fuel : Nat) (word : List Nat)
    (caches : StandaloneValidHeaderAssemblyCaches) (table : FiniteWeightedTable (List Nat))
    (found : caches.fst.lookup word = some table) :
    standaloneValidHeaderAssemblyMemoQuery fuel word caches = (table, caches) := by
  cases fuel <;> simp only [standaloneValidHeaderAssemblyMemoQuery, found, Option.getD_some]

theorem standalone_valid_header_assembly_memo_parent_present (fuel : Nat) (word : List Nat)
    (enough : 0 < fuel) (caches : StandaloneValidHeaderAssemblyCaches) :
    (standaloneValidHeaderAssemblyMemoQuery fuel word caches).snd.fst.lookup word =
      some (standaloneValidHeaderAssemblyMemoQuery fuel word caches).fst := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    cases found : caches.fst.lookup word with
    | some table => simp only [standaloneValidHeaderAssemblyMemoQuery, found]
    | none =>
      simp only [standaloneValidHeaderAssemblyMemoQuery, found]
      exact standalone_valid_header_assembly_memo_store_getter _ word _

theorem standalone_valid_header_assembly_memo_fuel_stable (fuel other : Nat) (word : List Nat)
    (enough : word.length < fuel) (otherEnough : word.length < other)
    (caches : StandaloneValidHeaderAssemblyCaches) :
    standaloneValidHeaderAssemblyMemoQuery fuel word caches = standaloneValidHeaderAssemblyMemoQuery other word caches := by
  induction fuel generalizing other word caches with
  | zero => omega
  | succ fuel ih =>
    cases other with
    | zero => omega
    | succ other =>
      cases found : caches.fst.lookup word with
      | some table => simp only [standaloneValidHeaderAssemblyMemoQuery, found]
      | none =>
        have same := standalone_valid_header_assembly_memo_fresh_congr (standaloneValidHeaderAssemblyMemoQuery fuel)
          (standaloneValidHeaderAssemblyMemoQuery other) word (by
            intro child smaller current
            exact ih other child (by omega) (by omega) current) caches
        simp only [standaloneValidHeaderAssemblyMemoQuery, found, same]

def standaloneValidHeaderAssemblySourceQuery (word : List Nat) (caches : StandaloneValidHeaderAssemblyCaches) :
    FiniteWeightedTable (List Nat) × StandaloneValidHeaderAssemblyCaches :=
  standaloneValidHeaderAssemblyMemoQuery (word.length + 1) word caches

theorem standalone_valid_header_assembly_source_query_models (word : List Nat)
    (caches : StandaloneValidHeaderAssemblyCaches) (models : StandaloneValidHeaderAssemblyCachesModels caches) :
    (standaloneValidHeaderAssemblySourceQuery word caches).fst = standaloneValidHeaderAssemblies word ∧
      StandaloneValidHeaderAssemblyCachesModels (standaloneValidHeaderAssemblySourceQuery word caches).snd :=
  standalone_valid_header_assembly_memo_query_models _ word (by omega) caches models

theorem standalone_valid_header_assembly_source_cold_entire (word : List Nat) :
    (standaloneValidHeaderAssemblySourceQuery word ([], [])).fst = standaloneValidHeaderAssemblies word ∧
      StandaloneValidHeaderAssemblyCachesModels (standaloneValidHeaderAssemblySourceQuery word ([], [])).snd :=
  standalone_valid_header_assembly_source_query_models word ([], []) standalone_valid_header_assembly_caches_empty_models

theorem standalone_valid_header_assembly_source_actual_cached_recursion (word : List Nat)
    (caches : StandaloneValidHeaderAssemblyCaches) :
    standaloneValidHeaderAssemblySourceQuery word caches =
      match caches.fst.lookup word with
      | some table => (table, caches)
      | none =>
        let fresh := standaloneValidHeaderAssemblyMemoFresh standaloneValidHeaderAssemblySourceQuery word caches
        (fresh.fst, (standaloneValidHeaderAssemblyMemoStore word fresh.fst fresh.snd.fst, fresh.snd.snd)) := by
  change standaloneValidHeaderAssemblyMemoQuery (word.length + 1) word caches = _
  rw [standaloneValidHeaderAssemblyMemoQuery]
  cases found : caches.fst.lookup word with
  | some table => rfl
  | none =>
    have same := standalone_valid_header_assembly_memo_fresh_congr (standaloneValidHeaderAssemblyMemoQuery word.length)
      standaloneValidHeaderAssemblySourceQuery word (by
        intro child smaller current
        exact standalone_valid_header_assembly_memo_fuel_stable word.length (child.length + 1) child
          smaller (by omega) current) caches
    rw [same]

theorem standalone_valid_header_assembly_source_repeat (word : List Nat)
    (caches : StandaloneValidHeaderAssemblyCaches) :
    standaloneValidHeaderAssemblySourceQuery word (standaloneValidHeaderAssemblySourceQuery word caches).snd =
      standaloneValidHeaderAssemblySourceQuery word caches := by
  have present := standalone_valid_header_assembly_memo_parent_present (word.length + 1) word (by omega) caches
  have hit := standalone_valid_header_assembly_memo_cache_hit (word.length + 1) word _ _ present
  change standaloneValidHeaderAssemblyMemoQuery (word.length + 1) word
    (standaloneValidHeaderAssemblyMemoQuery (word.length + 1) word caches).snd = _
  rw [hit]
  rfl

end ReducibleFlow.Formal

