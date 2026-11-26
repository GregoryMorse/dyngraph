module
public import StandaloneValidHeaderSomeCoupledLoops

@[expose] public section

/-! Entire result AND all component states under identical recursive
child queries. Valid helper models are derived invariants, used to bind
actual cached assembly rows to their proved original support/descent. -/
namespace ReducibleFlow.Formal

theorem standalone_valid_header_some_coupled_rows_congr (first second : StandaloneValidHeaderSomeCoupledQuery)
    (weights : List Nat) (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights)
    (callback : StandaloneValidHeaderSomeCoupledCallback weights.length first)
    (rows : FiniteWeightedTable (List Nat)) (support : ∀ entry ∈ rows, entry ∈ standaloneValidHeaderAssemblies weights)
    (same : ∀ entry ∈ rows, entry.fst.length ≠ weights.length → ∀ current,
      StandaloneValidHeaderSomeCoupledModels current → first entry.fst current = second entry.fst current)
    (total : Int) (caches : StandaloneValidHeaderSomeCoupledCaches) (models : StandaloneValidHeaderSomeCoupledModels caches) :
    standaloneValidHeaderSomeCoupledRows first weights rows total caches =
      standaloneValidHeaderSomeCoupledRows second weights rows total caches := by
  induction rows generalizing total caches with
  | nil => rfl
  | cons entry rows ih =>
    have member := support entry (List.mem_cons_self)
    have tailSupport : ∀ row ∈ rows, row ∈ standaloneValidHeaderAssemblies weights :=
      fun row inside => support row (List.mem_cons_of_mem entry inside)
    have later : ∀ row ∈ rows, row.fst.length ≠ weights.length → ∀ current,
        StandaloneValidHeaderSomeCoupledModels current → first row.fst current = second row.fst current :=
      fun row inside => same row (List.mem_cons_of_mem entry inside)
    by_cases full : entry.fst.length = weights.length
    · have assertion := standalone_valid_header_some_full_size_assertion weights ordered entry member full
      rw [standaloneValidHeaderSomeCoupledRows, standaloneValidHeaderSomeCoupledRows,
        ite_eq_left full, ite_eq_left full, ite_eq_left assertion, ite_eq_left assertion]
      exact ih tailSupport later total caches models
    · have child := callback entry.fst
        (standalone_valid_header_some_proper_child_strict weights entry member full)
        (standalone_valid_header_some_child_nonempty weights nonempty entry member)
        (standalone_valid_header_some_child_sorted weights entry member) caches models
      rw [standaloneValidHeaderSomeCoupledRows, standaloneValidHeaderSomeCoupledRows,
        ite_eq_right full, ite_eq_right full, ← same entry (List.mem_cons_self) full caches models]
      dsimp only
      rw [child.1]
      exact ih tailSupport later _ _ child.2

theorem standalone_valid_header_some_coupled_fresh_congr (first second : StandaloneValidHeaderSomeCoupledQuery)
    (weights : List Nat) (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights)
    (callback : StandaloneValidHeaderSomeCoupledCallback weights.length first)
    (same : ∀ entry ∈ standaloneValidHeaderAssemblies weights, entry.fst.length ≠ weights.length → ∀ current,
      StandaloneValidHeaderSomeCoupledModels current → first entry.fst current = second entry.fst current)
    (caches : StandaloneValidHeaderSomeCoupledCaches) (models : StandaloneValidHeaderSomeCoupledModels caches) :
    standaloneValidHeaderSomeCoupledFresh first weights caches = standaloneValidHeaderSomeCoupledFresh second weights caches := by
  have notEmpty : weights ≠ [] := by intro empty; rw [empty] at nonempty; simp only [List.length_nil] at nonempty; omega
  unfold standaloneValidHeaderSomeCoupledFresh
  rw [ite_eq_right notEmpty, ite_eq_right notEmpty]
  by_cases singleton : weights.length = 1
  · rw [ite_eq_left singleton, ite_eq_left singleton]
  · rw [ite_eq_right singleton, ite_eq_right singleton]
    dsimp only
    have assembly := standalone_valid_header_assembly_source_query_models weights caches.snd models.2
    rw [assembly.1]
    have rows := standalone_valid_header_some_coupled_rows_congr first second weights nonempty ordered callback
      (standaloneValidHeaderAssemblies weights) (fun _ member => member) same (standaloneValidHeaderSomeCycle weights)
      (caches.fst, (standaloneValidHeaderAssemblySourceQuery weights caches.snd).snd) ⟨models.1, assembly.2⟩
    rw [rows]

end ReducibleFlow.Formal

