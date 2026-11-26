module
public import StandaloneValidHeaderAssemblyMemoState

@[expose] public section

/-! Actual ordinary assembly cold-miss order: block cache query first,
then suffix cache query for EACH block row, and complete signed writes.
Both component states are threaded before the final Counter return. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderAssemblyMemoQuery := List Nat → StandaloneValidHeaderAssemblyCaches →
  FiniteWeightedTable (List Nat) × StandaloneValidHeaderAssemblyCaches

def StandaloneValidHeaderAssemblyMemoCallback (bound : Nat) (query : StandaloneValidHeaderAssemblyMemoQuery) : Prop :=
  ∀ word, word.length < bound → ∀ caches, StandaloneValidHeaderAssemblyCachesModels caches →
    (query word caches).fst = standaloneValidHeaderAssemblies word ∧
      StandaloneValidHeaderAssemblyCachesModels (query word caches).snd

def standaloneValidHeaderAssemblyMemoBlocks (query : StandaloneValidHeaderAssemblyMemoQuery)
    (choice : List Nat × List Nat × Nat) : FiniteWeightedTable Nat → FiniteWeightedTable (List Nat) →
    StandaloneValidHeaderAssemblyCaches → FiniteWeightedTable (List Nat) × StandaloneValidHeaderAssemblyCaches
  | [], entries, caches => (entries, caches)
  | block :: blocks, entries, caches =>
    let child := query choice.snd.fst caches
    let writes := child.fst.map (fun suffix => (sortedMassList (block.fst :: suffix.fst),
      (choice.snd.snd : Int) * block.snd * suffix.snd))
    standaloneValidHeaderAssemblyMemoBlocks query choice blocks (entries ++ writes) child.snd

theorem standalone_valid_header_assembly_memo_blocks_models (query : StandaloneValidHeaderAssemblyMemoQuery)
    (bound : Nat) (callback : StandaloneValidHeaderAssemblyMemoCallback bound query)
    (choice : List Nat × List Nat × Nat) (smaller : choice.snd.fst.length < bound)
    (blocks : FiniteWeightedTable Nat) (entries : FiniteWeightedTable (List Nat))
    (caches : StandaloneValidHeaderAssemblyCaches) (models : StandaloneValidHeaderAssemblyCachesModels caches) :
    (standaloneValidHeaderAssemblyMemoBlocks query choice blocks entries caches).fst = entries ++
      blocks.flatMap (fun block => (standaloneValidHeaderAssemblies choice.snd.fst).map (fun suffix =>
        (sortedMassList (block.fst :: suffix.fst), (choice.snd.snd : Int) * block.snd * suffix.snd))) ∧
      StandaloneValidHeaderAssemblyCachesModels (standaloneValidHeaderAssemblyMemoBlocks query choice blocks entries caches).snd := by
  induction blocks generalizing entries caches with
  | nil => exact ⟨(List.append_nil entries).symm, models⟩
  | cons block blocks ih =>
    have child := callback choice.snd.fst smaller caches models
    have later := ih (entries ++ (query choice.snd.fst caches).fst.map (fun suffix =>
      (sortedMassList (block.fst :: suffix.fst), (choice.snd.snd : Int) * block.snd * suffix.snd)))
      (query choice.snd.fst caches).snd child.2
    constructor
    · change (standaloneValidHeaderAssemblyMemoBlocks query choice blocks _ _).fst = _
      rw [later.1, child.1, List.flatMap_cons, List.append_assoc]
    · exact later.2

def standaloneValidHeaderAssemblyMemoChoices (query : StandaloneValidHeaderAssemblyMemoQuery) (head : Nat) :
    List (List Nat × List Nat × Nat) → FiniteWeightedTable (List Nat) → StandaloneValidHeaderAssemblyCaches →
    FiniteWeightedTable (List Nat) × StandaloneValidHeaderAssemblyCaches
  | [], entries, caches => (entries, caches)
  | choice :: choices, entries, caches =>
    let block := standaloneValidHeaderBlockSourceQuery (sortedMassList (head :: choice.fst)) caches.snd
    let selected := standaloneValidHeaderAssemblyMemoBlocks query choice block.fst entries (caches.fst, block.snd)
    standaloneValidHeaderAssemblyMemoChoices query head choices selected.fst selected.snd

theorem standalone_valid_header_assembly_memo_choices_models (query : StandaloneValidHeaderAssemblyMemoQuery)
    (head : Nat) (tail : List Nat) (callback : StandaloneValidHeaderAssemblyMemoCallback (head :: tail).length query)
    (choices : List (List Nat × List Nat × Nat))
    (actual : ∀ choice ∈ choices, choice ∈ standaloneValidHeaderSubsetPairs tail)
    (entries : FiniteWeightedTable (List Nat)) (caches : StandaloneValidHeaderAssemblyCaches)
    (models : StandaloneValidHeaderAssemblyCachesModels caches) :
    (standaloneValidHeaderAssemblyMemoChoices query head choices entries caches).fst = entries ++ choices.flatMap (fun choice =>
      (standaloneValidHeaderBlockRow (sortedMassList (head :: choice.fst))).flatMap (fun block =>
        (standaloneValidHeaderAssemblies choice.snd.fst).map (fun suffix =>
          (sortedMassList (block.fst :: suffix.fst), (choice.snd.snd : Int) * block.snd * suffix.snd)))) ∧
      StandaloneValidHeaderAssemblyCachesModels (standaloneValidHeaderAssemblyMemoChoices query head choices entries caches).snd := by
  induction choices generalizing entries caches with
  | nil => exact ⟨(List.append_nil entries).symm, models⟩
  | cons choice choices ih =>
    have block := standalone_valid_header_block_source_query_models (sortedMassList (head :: choice.fst)) caches.snd models.2
    have selected := standalone_valid_header_assembly_memo_blocks_models query (head :: tail).length callback choice
      (standalone_valid_header_assembly_child_strict head tail choice (actual choice (List.mem_cons_self)))
      (standaloneValidHeaderBlockSourceQuery (sortedMassList (head :: choice.fst)) caches.snd).fst entries
      (caches.fst, (standaloneValidHeaderBlockSourceQuery (sortedMassList (head :: choice.fst)) caches.snd).snd)
      ⟨models.1, block.2⟩
    have later := ih (fun next member => actual next (List.mem_cons_of_mem choice member))
      (standaloneValidHeaderAssemblyMemoBlocks query choice
        (standaloneValidHeaderBlockSourceQuery (sortedMassList (head :: choice.fst)) caches.snd).fst entries
        (caches.fst, (standaloneValidHeaderBlockSourceQuery (sortedMassList (head :: choice.fst)) caches.snd).snd)).fst
      (standaloneValidHeaderAssemblyMemoBlocks query choice
        (standaloneValidHeaderBlockSourceQuery (sortedMassList (head :: choice.fst)) caches.snd).fst entries
        (caches.fst, (standaloneValidHeaderBlockSourceQuery (sortedMassList (head :: choice.fst)) caches.snd).snd)).snd selected.2
    constructor
    · change (standaloneValidHeaderAssemblyMemoChoices query head choices _ _).fst = _
      rw [later.1, selected.1, block.1, List.flatMap_cons, List.append_assoc]
    · exact later.2

def standaloneValidHeaderAssemblyMemoFresh (query : StandaloneValidHeaderAssemblyMemoQuery) : List Nat →
    StandaloneValidHeaderAssemblyCaches → FiniteWeightedTable (List Nat) × StandaloneValidHeaderAssemblyCaches
  | [], caches => ([([], 1)], caches)
  | head :: tail, caches =>
    let result := standaloneValidHeaderAssemblyMemoChoices query head (standaloneValidHeaderSubsetPairs tail) [] caches
    (standaloneValidHeaderCounterFinish (fun a b => compare a b != .gt) result.fst, result.snd)

theorem standalone_valid_header_assembly_memo_fresh_models (query : StandaloneValidHeaderAssemblyMemoQuery)
    (weights : List Nat) (callback : StandaloneValidHeaderAssemblyMemoCallback weights.length query)
    (caches : StandaloneValidHeaderAssemblyCaches) (models : StandaloneValidHeaderAssemblyCachesModels caches) :
    (standaloneValidHeaderAssemblyMemoFresh query weights caches).fst = standaloneValidHeaderAssemblies weights ∧
      StandaloneValidHeaderAssemblyCachesModels (standaloneValidHeaderAssemblyMemoFresh query weights caches).snd := by
  cases weights with
  | nil => exact ⟨rfl, models⟩
  | cons head tail =>
    have selected := standalone_valid_header_assembly_memo_choices_models query head tail callback
      (standaloneValidHeaderSubsetPairs tail) (fun _ member => member) [] caches models
    constructor
    · change standaloneValidHeaderCounterFinish (fun a b : List Nat => compare a b != .gt) _ = _
      rw [selected.1, List.nil_append, standalone_valid_header_assemblies_actual_recursion]
      rfl
    · exact selected.2

theorem standalone_valid_header_assembly_memo_blocks_congr (first second : StandaloneValidHeaderAssemblyMemoQuery)
    (choice : List Nat × List Nat × Nat) (same : ∀ caches, first choice.snd.fst caches = second choice.snd.fst caches)
    (blocks : FiniteWeightedTable Nat) (entries : FiniteWeightedTable (List Nat)) (caches : StandaloneValidHeaderAssemblyCaches) :
    standaloneValidHeaderAssemblyMemoBlocks first choice blocks entries caches =
      standaloneValidHeaderAssemblyMemoBlocks second choice blocks entries caches := by
  induction blocks generalizing entries caches with
  | nil => rfl
  | cons block blocks ih =>
    rw [standaloneValidHeaderAssemblyMemoBlocks, standaloneValidHeaderAssemblyMemoBlocks, same caches]
    exact ih _ _

theorem standalone_valid_header_assembly_memo_choices_congr (first second : StandaloneValidHeaderAssemblyMemoQuery)
    (head : Nat) (choices : List (List Nat × List Nat × Nat))
    (same : ∀ choice ∈ choices, ∀ caches, first choice.snd.fst caches = second choice.snd.fst caches)
    (entries : FiniteWeightedTable (List Nat)) (caches : StandaloneValidHeaderAssemblyCaches) :
    standaloneValidHeaderAssemblyMemoChoices first head choices entries caches =
      standaloneValidHeaderAssemblyMemoChoices second head choices entries caches := by
  induction choices generalizing entries caches with
  | nil => rfl
  | cons choice choices ih =>
    have block := standalone_valid_header_assembly_memo_blocks_congr first second choice
      (same choice (List.mem_cons_self))
      (standaloneValidHeaderBlockSourceQuery (sortedMassList (head :: choice.fst)) caches.snd).fst entries
      (caches.fst, (standaloneValidHeaderBlockSourceQuery (sortedMassList (head :: choice.fst)) caches.snd).snd)
    rw [standaloneValidHeaderAssemblyMemoChoices, standaloneValidHeaderAssemblyMemoChoices]
    rw [block]
    exact ih (fun next member => same next (List.mem_cons_of_mem choice member)) _ _

theorem standalone_valid_header_assembly_memo_fresh_congr (first second : StandaloneValidHeaderAssemblyMemoQuery)
    (weights : List Nat)
    (same : ∀ word, word.length < weights.length → ∀ caches, first word caches = second word caches)
    (caches : StandaloneValidHeaderAssemblyCaches) :
    standaloneValidHeaderAssemblyMemoFresh first weights caches = standaloneValidHeaderAssemblyMemoFresh second weights caches := by
  cases weights with
  | nil => rfl
  | cons head tail =>
    have choices := standalone_valid_header_assembly_memo_choices_congr first second head
      (standaloneValidHeaderSubsetPairs tail)
      (fun choice member => same choice.snd.fst (standalone_valid_header_assembly_child_strict head tail choice member)) [] caches
    rw [standaloneValidHeaderAssemblyMemoFresh, standaloneValidHeaderAssemblyMemoFresh]
    rw [choices]

end ReducibleFlow.Formal

