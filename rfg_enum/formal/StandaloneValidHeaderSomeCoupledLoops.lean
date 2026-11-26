module
public import StandaloneValidHeaderSomeCoupledState

@[expose] public section

/-! Actual SOME rows with recursive coupled-cache calls before +=;
assembly source query ONCE before rows, singleton skips it entirely. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderSomeCoupledQuery := List Nat → StandaloneValidHeaderSomeCoupledCaches →
  Option Int × StandaloneValidHeaderSomeCoupledCaches

def StandaloneValidHeaderSomeCoupledCallback (bound : Nat) (query : StandaloneValidHeaderSomeCoupledQuery) : Prop :=
  ∀ word, word.length < bound → 0 < word.length → sortedMassList word = word →
    ∀ caches, StandaloneValidHeaderSomeCoupledModels caches →
      (query word caches).fst = some (listHeaderMass word : Int) ∧ StandaloneValidHeaderSomeCoupledModels (query word caches).snd

def standaloneValidHeaderSomeCoupledRows (query : StandaloneValidHeaderSomeCoupledQuery) (weights : List Nat) :
    FiniteWeightedTable (List Nat) → Int → StandaloneValidHeaderSomeCoupledCaches →
    Option Int × StandaloneValidHeaderSomeCoupledCaches
  | [], total, caches => (some total, caches)
  | entry :: rows, total, caches =>
    if entry.fst.length = weights.length then
      if entry.fst = weights ∧ entry.snd = 1 then
        standaloneValidHeaderSomeCoupledRows query weights rows total caches
      else (none, caches)
    else
      let child := query entry.fst caches
      match child.fst with
      | none => (none, child.snd)
      | some value => standaloneValidHeaderSomeCoupledRows query weights rows
          (total + standaloneValidHeaderSomeSign (weights.length - entry.fst.length) * entry.snd * value) child.snd

theorem standalone_valid_header_some_coupled_rows_models (query : StandaloneValidHeaderSomeCoupledQuery)
    (weights : List Nat) (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights)
    (callback : StandaloneValidHeaderSomeCoupledCallback weights.length query)
    (rows : FiniteWeightedTable (List Nat))
    (support : ∀ entry ∈ rows, entry ∈ standaloneValidHeaderAssemblies weights)
    (total : Int) (caches : StandaloneValidHeaderSomeCoupledCaches) (models : StandaloneValidHeaderSomeCoupledModels caches) :
    (standaloneValidHeaderSomeCoupledRows query weights rows total caches).fst =
      some (standaloneValidHeaderSomeRows weights (fun word => (listHeaderMass word : Int)) rows total) ∧
      StandaloneValidHeaderSomeCoupledModels (standaloneValidHeaderSomeCoupledRows query weights rows total caches).snd := by
  induction rows generalizing total caches with
  | nil => exact ⟨rfl, models⟩
  | cons entry rows ih =>
    have member := support entry (List.mem_cons_self)
    have tailSupport : ∀ row ∈ rows, row ∈ standaloneValidHeaderAssemblies weights :=
      fun row inside => support row (List.mem_cons_of_mem entry inside)
    by_cases full : entry.fst.length = weights.length
    · have assertion := standalone_valid_header_some_full_size_assertion weights ordered entry member full
      rw [standaloneValidHeaderSomeCoupledRows, ite_eq_left full, ite_eq_left assertion,
        standaloneValidHeaderSomeRows, ite_eq_left full]
      exact ih tailSupport total caches models
    · have child := callback entry.fst
        (standalone_valid_header_some_proper_child_strict weights entry member full)
        (standalone_valid_header_some_child_nonempty weights nonempty entry member)
        (standalone_valid_header_some_child_sorted weights entry member) caches models
      rw [standaloneValidHeaderSomeCoupledRows, ite_eq_right full]
      dsimp only
      rw [child.1, standaloneValidHeaderSomeRows, ite_eq_right full]
      exact ih tailSupport _ _ child.2

def standaloneValidHeaderSomeCoupledFresh (query : StandaloneValidHeaderSomeCoupledQuery)
    (weights : List Nat) (caches : StandaloneValidHeaderSomeCoupledCaches) : Option Int × StandaloneValidHeaderSomeCoupledCaches :=
  if weights = [] then (none, caches) else
    if weights.length = 1 then (some 1, caches) else
      let assembly := standaloneValidHeaderAssemblySourceQuery weights caches.snd
      let result := standaloneValidHeaderSomeCoupledRows query weights assembly.fst
        (standaloneValidHeaderSomeCycle weights) (caches.fst, assembly.snd)
      match result.fst with
      | none => (none, result.snd)
      | some total => if 0 ≤ total then (some total, result.snd) else (none, result.snd)

theorem standalone_valid_header_some_coupled_fresh_models (query : StandaloneValidHeaderSomeCoupledQuery)
    (weights : List Nat) (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights)
    (callback : StandaloneValidHeaderSomeCoupledCallback weights.length query)
    (caches : StandaloneValidHeaderSomeCoupledCaches) (models : StandaloneValidHeaderSomeCoupledModels caches) :
    (standaloneValidHeaderSomeCoupledFresh query weights caches).fst = some (listHeaderMass weights : Int) ∧
      StandaloneValidHeaderSomeCoupledModels (standaloneValidHeaderSomeCoupledFresh query weights caches).snd := by
  have notEmpty : weights ≠ [] := by
    intro empty
    rw [empty] at nonempty
    simp only [List.length_nil] at nonempty
    omega
  by_cases singleton : weights.length = 1
  · obtain ⟨mass, same⟩ := List.length_eq_one_iff.mp singleton
    rw [standaloneValidHeaderSomeCoupledFresh, ite_eq_right notEmpty, ite_eq_left singleton, same,
      list_header_mass_singleton]
    exact ⟨rfl, models⟩
  · have assembly := standalone_valid_header_assembly_source_query_models weights caches.snd models.2
    have rows := standalone_valid_header_some_coupled_rows_models query weights nonempty ordered callback
      (standaloneValidHeaderAssemblies weights) (fun _ member => member) (standaloneValidHeaderSomeCycle weights)
      (caches.fst, (standaloneValidHeaderAssemblySourceQuery weights caches.snd).snd) ⟨models.1, assembly.2⟩
    have scalar := standalone_valid_header_some_step_count weights (by omega)
      (fun word => (listHeaderMass word : Int)) (fun _ _ _ => rfl)
    obtain ⟨value, valid⟩ := rows
    change (standaloneValidHeaderSomeCoupledRows query weights (standaloneValidHeaderAssemblies weights)
      (standaloneValidHeaderSomeCycle weights) _).fst = some (standaloneValidHeaderSomeStep weights
        (fun word => (listHeaderMass word : Int))) at value
    rw [scalar] at value
    rw [standaloneValidHeaderSomeCoupledFresh, ite_eq_right notEmpty, ite_eq_right singleton]
    dsimp only
    rw [assembly.1]
    rw [value]
    dsimp only
    rw [ite_eq_left (Int.natCast_nonneg _)]
    exact ⟨rfl, valid⟩

end ReducibleFlow.Formal

