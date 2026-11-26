module
public import StandaloneValidHeaderTwoCoupledLoops

@[expose] public section

/-! Entire scalar AND SIX states under identical proper child queries.
Derived helper models bind actual cached rows to original support/descent. -/
namespace ReducibleFlow.Formal

theorem standalone_valid_header_two_coupled_rows_congr (first second : StandaloneValidHeaderTwoCoupledQuery)
    (key : StandaloneValidHeaderTwoKey) (positive : 0 < key.fst) (orderedRoots : key.fst ≤ key.snd.fst)
    (ordered : sortedMassList key.snd.snd = key.snd.snd)
    (callback : StandaloneValidHeaderTwoCoupledCallback key.snd.snd.length first)
    (rows : FiniteWeightedTable StandaloneValidHeaderTwoKey)
    (support : ∀ entry ∈ rows, entry ∈ standaloneValidHeaderTwoAssemblies key.fst key.snd.fst key.snd.snd)
    (same : ∀ entry ∈ rows, entry.fst.snd.snd.length ≠ key.snd.snd.length → ∀ current,
      StandaloneValidHeaderTwoCoupledModels current → first entry.fst current = second entry.fst current)
    (total : Int) (caches : StandaloneValidHeaderTwoCoupledCaches) (models : StandaloneValidHeaderTwoCoupledModels caches) :
    standaloneValidHeaderTwoCoupledRows first key rows total caches = standaloneValidHeaderTwoCoupledRows second key rows total caches := by
  induction rows generalizing total caches with
  | nil => rfl
  | cons entry rows ih =>
    have member := support entry (List.mem_cons_self)
    have tailSupport : ∀ row ∈ rows, row ∈ standaloneValidHeaderTwoAssemblies key.fst key.snd.fst key.snd.snd :=
      fun row inside => support row (List.mem_cons_of_mem entry inside)
    have later : ∀ row ∈ rows, row.fst.snd.snd.length ≠ key.snd.snd.length → ∀ current,
        StandaloneValidHeaderTwoCoupledModels current → first row.fst current = second row.fst current :=
      fun row inside => same row (List.mem_cons_of_mem entry inside)
    by_cases full : entry.fst.snd.snd.length = key.snd.snd.length
    · have assertion := standalone_valid_header_two_full_size_assertion key.fst key.snd.fst key.snd.snd orderedRoots ordered entry member full
      rw [standaloneValidHeaderTwoCoupledRows, standaloneValidHeaderTwoCoupledRows,
        ite_eq_left full, ite_eq_left full, ite_eq_left assertion, ite_eq_left assertion]
      exact ih tailSupport later total caches models
    · have roots := standalone_valid_header_two_child_positive_ordered key.fst key.snd.fst key.snd.snd positive (by omega) entry member
      have child := callback entry.fst
        (standalone_valid_header_two_proper_child_strict key.fst key.snd.fst key.snd.snd entry member full) roots.1 roots.2
        (standalone_valid_header_two_child_sorted key.fst key.snd.fst key.snd.snd entry member) caches models
      rw [standaloneValidHeaderTwoCoupledRows, standaloneValidHeaderTwoCoupledRows,
        ite_eq_right full, ite_eq_right full, ← same entry (List.mem_cons_self) full caches models]
      dsimp only
      rw [child.1]
      exact ih tailSupport later _ _ child.2

theorem standalone_valid_header_two_coupled_fresh_congr (first second : StandaloneValidHeaderTwoCoupledQuery)
    (key : StandaloneValidHeaderTwoKey) (positive : 0 < key.fst) (orderedRoots : key.fst ≤ key.snd.fst)
    (ordered : sortedMassList key.snd.snd = key.snd.snd)
    (callback : StandaloneValidHeaderTwoCoupledCallback key.snd.snd.length first)
    (same : ∀ entry ∈ standaloneValidHeaderTwoAssemblies key.fst key.snd.fst key.snd.snd,
      entry.fst.snd.snd.length ≠ key.snd.snd.length → ∀ current,
      StandaloneValidHeaderTwoCoupledModels current → first entry.fst current = second entry.fst current)
    (caches : StandaloneValidHeaderTwoCoupledCaches) (models : StandaloneValidHeaderTwoCoupledModels caches) :
    standaloneValidHeaderTwoCoupledFresh first key caches = standaloneValidHeaderTwoCoupledFresh second key caches := by
  unfold standaloneValidHeaderTwoCoupledFresh
  rw [ite_eq_left ⟨positive, orderedRoots, ordered.symm⟩, ite_eq_left ⟨positive, orderedRoots, ordered.symm⟩]
  dsimp only
  have terminal := standalone_valid_header_terminal_source_query_models key.fst key.snd.fst key.snd.snd caches.snd.fst models.2.1
  have assembly := standalone_valid_header_two_assembly_source_query_models key caches.snd.snd models.2.2
  rw [terminal.1, assembly.1]
  dsimp only [standaloneValidHeaderTwoAssemblyTable]
  have rows := standalone_valid_header_two_coupled_rows_congr first second key positive orderedRoots ordered callback
    (standaloneValidHeaderTwoAssemblies key.fst key.snd.fst key.snd.snd) (fun _ member => member) same
    ((standaloneValidHeaderTerminal key.fst key.snd.fst key.snd.snd).map Prod.snd).sum
    (caches.fst, (standaloneValidHeaderTerminalSourceQuery key.fst key.snd.fst key.snd.snd caches.snd.fst).snd,
      (standaloneValidHeaderTwoAssemblySourceQuery key caches.snd.snd).snd) ⟨models.1, terminal.2, assembly.2⟩
  rw [rows]

end ReducibleFlow.Formal

