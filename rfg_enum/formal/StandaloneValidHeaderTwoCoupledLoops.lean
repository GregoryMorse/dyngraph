module
public import StandaloneValidHeaderTwoCoupledState

@[expose] public section

/-! Actual terminal cached query BEFORE its sum, actual assembler query
BEFORE rows, recursively cached TWO BEFORE += with ALL SIX states. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderTwoCoupledQuery  := StandaloneValidHeaderTwoKey → StandaloneValidHeaderTwoCoupledCaches →
  Option Int × StandaloneValidHeaderTwoCoupledCaches

def StandaloneValidHeaderTwoCoupledCallback (bound : Nat) (query : StandaloneValidHeaderTwoCoupledQuery) : Prop :=
  ∀ word, word.snd.snd.length < bound → 0 < word.fst → word.fst ≤ word.snd.fst → sortedMassList word.snd.snd = word.snd.snd →
    ∀ caches, StandaloneValidHeaderTwoCoupledModels caches →
      (query word caches).fst = some (listTwoHeaderMass word.fst word.snd.fst word.snd.snd : Int) ∧ StandaloneValidHeaderTwoCoupledModels (query word caches).snd

def standaloneValidHeaderTwoCoupledRows (query : StandaloneValidHeaderTwoCoupledQuery) (key : StandaloneValidHeaderTwoKey) :
    FiniteWeightedTable StandaloneValidHeaderTwoKey → Int → StandaloneValidHeaderTwoCoupledCaches →
    Option Int × StandaloneValidHeaderTwoCoupledCaches
  | [], total, caches => (some total, caches)
  | entry :: rows, total, caches =>
    if entry.fst.snd.snd.length = key.snd.snd.length then
      if entry.fst = key ∧ entry.snd = 1 then
        standaloneValidHeaderTwoCoupledRows query key rows total caches
      else (none, caches)
    else
      let child := query entry.fst caches
      match child.fst with
      | none => (none, child.snd)
      | some value => standaloneValidHeaderTwoCoupledRows query key rows
          (total + standaloneValidHeaderSomeSign ((key.snd.snd.length + 2) - (entry.fst.snd.snd.length + 2)) * entry.snd * value) child.snd

theorem standalone_valid_header_two_coupled_written_row_step (query : StandaloneValidHeaderTwoCoupledQuery)
    (key : StandaloneValidHeaderTwoKey) (entry : StandaloneValidHeaderTwoKey × Int)
    (rows : FiniteWeightedTable StandaloneValidHeaderTwoKey) (total : Int) (caches : StandaloneValidHeaderTwoCoupledCaches) :
    standaloneValidHeaderTwoCoupledRows query key (entry :: rows) total caches =
      if entry.fst.snd.snd.length + 2 = key.snd.snd.length + 2 then
        if entry.fst = key ∧ entry.snd = 1 then standaloneValidHeaderTwoCoupledRows query key rows total caches
        else (none, caches)
      else
        let child := query entry.fst caches
        match child.fst with
        | none => (none, child.snd)
        | some value => standaloneValidHeaderTwoCoupledRows query key rows
            (total + standaloneValidHeaderSomeSign ((key.snd.snd.length + 2) - (entry.fst.snd.snd.length + 2)) *
              entry.snd * value) child.snd := by
  rw [standaloneValidHeaderTwoCoupledRows]
  simp only [Nat.add_right_cancel_iff]

theorem standalone_valid_header_two_coupled_rows_models (query : StandaloneValidHeaderTwoCoupledQuery)
    (key : StandaloneValidHeaderTwoKey) (positive : 0 < key.fst) (orderedRoots : key.fst ≤ key.snd.fst) (ordered : sortedMassList key.snd.snd = key.snd.snd)
    (callback : StandaloneValidHeaderTwoCoupledCallback key.snd.snd.length query)
    (rows : FiniteWeightedTable StandaloneValidHeaderTwoKey)
    (support : ∀ entry ∈ rows, entry ∈ standaloneValidHeaderTwoAssemblies key.fst key.snd.fst key.snd.snd)
    (total : Int) (caches : StandaloneValidHeaderTwoCoupledCaches) (models : StandaloneValidHeaderTwoCoupledModels caches) :
    (standaloneValidHeaderTwoCoupledRows query key rows total caches).fst =
      some (standaloneValidHeaderTwoRows key.snd.snd (fun first second word => (listTwoHeaderMass first second word : Int)) rows total) ∧
      StandaloneValidHeaderTwoCoupledModels (standaloneValidHeaderTwoCoupledRows query key rows total caches).snd := by
  induction rows generalizing total caches with
  | nil => exact ⟨rfl, models⟩
  | cons entry rows ih =>
    have member := support entry (List.mem_cons_self)
    have tailSupport : ∀ row ∈ rows, row ∈ standaloneValidHeaderTwoAssemblies key.fst key.snd.fst key.snd.snd :=
      fun row inside => support row (List.mem_cons_of_mem entry inside)
    by_cases full : entry.fst.snd.snd.length = key.snd.snd.length
    · have assertion := standalone_valid_header_two_full_size_assertion key.fst key.snd.fst key.snd.snd orderedRoots ordered entry member full
      rw [standaloneValidHeaderTwoCoupledRows, ite_eq_left full, ite_eq_left assertion,
        standaloneValidHeaderTwoRows, ite_eq_left full]
      exact ih tailSupport total caches models
    · have roots := standalone_valid_header_two_child_positive_ordered key.fst key.snd.fst key.snd.snd positive (by omega) entry member
      have child := callback entry.fst
        (standalone_valid_header_two_proper_child_strict key.fst key.snd.fst key.snd.snd entry member full) roots.1 roots.2
        (standalone_valid_header_two_child_sorted key.fst key.snd.fst key.snd.snd entry member) caches models
      rw [standaloneValidHeaderTwoCoupledRows, ite_eq_right full]
      dsimp only
      rw [child.1, standaloneValidHeaderTwoRows, ite_eq_right full]
      exact ih tailSupport _ _ child.2

def standaloneValidHeaderTwoCoupledFresh (query : StandaloneValidHeaderTwoCoupledQuery)
    (key : StandaloneValidHeaderTwoKey) (caches : StandaloneValidHeaderTwoCoupledCaches) : Option Int × StandaloneValidHeaderTwoCoupledCaches :=
  if 0 < key.fst ∧ key.fst ≤ key.snd.fst ∧ key.snd.snd = sortedMassList key.snd.snd then
    let terminal := standaloneValidHeaderTerminalSourceQuery key.fst key.snd.fst key.snd.snd caches.snd.fst
    let total := (terminal.fst.map Prod.snd).sum
    let assembly := standaloneValidHeaderTwoAssemblySourceQuery key caches.snd.snd
    let result := standaloneValidHeaderTwoCoupledRows query key assembly.fst total (caches.fst, terminal.snd, assembly.snd)
    match result.fst with
    | none => (none, result.snd)
    | some total => if 0 ≤ total then (some total, result.snd) else (none, result.snd)
  else (none, caches)

theorem standalone_valid_header_two_coupled_fresh_models (query : StandaloneValidHeaderTwoCoupledQuery)
    (key : StandaloneValidHeaderTwoKey) (positive : 0 < key.fst) (orderedRoots : key.fst ≤ key.snd.fst)
    (ordered : sortedMassList key.snd.snd = key.snd.snd)
    (callback : StandaloneValidHeaderTwoCoupledCallback key.snd.snd.length query)
    (caches : StandaloneValidHeaderTwoCoupledCaches) (models : StandaloneValidHeaderTwoCoupledModels caches) :
    (standaloneValidHeaderTwoCoupledFresh query key caches).fst = some (listTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int) ∧
      StandaloneValidHeaderTwoCoupledModels (standaloneValidHeaderTwoCoupledFresh query key caches).snd := by
  have terminal := standalone_valid_header_terminal_source_query_models key.fst key.snd.fst key.snd.snd caches.snd.fst models.2.1
  have assembly := standalone_valid_header_two_assembly_source_query_models key caches.snd.snd models.2.2
  have rows := standalone_valid_header_two_coupled_rows_models query key positive orderedRoots ordered callback
    (standaloneValidHeaderTwoAssemblies key.fst key.snd.fst key.snd.snd) (fun _ member => member)
    ((standaloneValidHeaderTerminal key.fst key.snd.fst key.snd.snd).map Prod.snd).sum
    (caches.fst, (standaloneValidHeaderTerminalSourceQuery key.fst key.snd.fst key.snd.snd caches.snd.fst).snd,
      (standaloneValidHeaderTwoAssemblySourceQuery key caches.snd.snd).snd) ⟨models.1, terminal.2, assembly.2⟩
  have scalar := standalone_valid_header_two_step_count key.fst key.snd.fst key.snd.snd
    (fun first second word => (listTwoHeaderMass first second word : Int)) (fun _ _ _ => rfl)
  obtain ⟨value, valid⟩ := rows
  change (standaloneValidHeaderTwoCoupledRows query key
    (standaloneValidHeaderTwoAssemblies key.fst key.snd.fst key.snd.snd)
    ((standaloneValidHeaderTerminal key.fst key.snd.fst key.snd.snd).map Prod.snd).sum _).fst =
      some (standaloneValidHeaderTwoStep key.fst key.snd.fst key.snd.snd
        (fun first second word => (listTwoHeaderMass first second word : Int))) at value
  rw [scalar] at value
  rw [standaloneValidHeaderTwoCoupledFresh, ite_eq_left ⟨positive, orderedRoots, ordered.symm⟩]
  dsimp only
  rw [terminal.1, assembly.1]
  dsimp only [standaloneValidHeaderTwoAssemblyTable]
  rw [value]
  dsimp only
  rw [ite_eq_left (Int.natCast_nonneg _)]
  exact ⟨rfl, valid⟩

end ReducibleFlow.Formal

