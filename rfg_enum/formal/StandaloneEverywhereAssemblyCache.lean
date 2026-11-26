module
public import StandaloneEverywhereForest

@[expose] public section

/-! Actual Wtab larger-table reuse and the finite W dictionary. Every
cache invariant is derived from the literal empty initialization and
preserved by arbitrary source query sequences, including max(j,8). -/
namespace ReducibleFlow.Formal

def StandaloneEverywhereWtopCacheModels (cache : Option (List Nat)) : Prop :=
  match cache with
  | none => True
  | some values => ∀ n, n < values.length → values.getD n 0 = FocusTopNumber n

def standaloneEverywhereWtopQuery (bound : Nat) (cache : Option (List Nat)) :
    List Nat × Option (List Nat) :=
  match cache with
  | some values =>
    if bound < values.length then (values, cache) else
      let fresh := standaloneEverywhereWtopFreshTable bound
      (fresh, some fresh)
  | none =>
    let fresh := standaloneEverywhereWtopFreshTable bound
    (fresh, some fresh)

theorem standalone_everywhere_wtop_fresh_cache_models (bound : Nat) :
    StandaloneEverywhereWtopCacheModels (some (standaloneEverywhereWtopFreshTable bound)) := by
  intro n bounded
  rw [standalone_everywhere_wtop_fresh_length] at bounded
  exact standalone_everywhere_wtop_fresh_getter bound n (by omega)

theorem standalone_everywhere_wtop_query_models (bound : Nat) (cache : Option (List Nat))
    (model : StandaloneEverywhereWtopCacheModels cache) :
    bound < (standaloneEverywhereWtopQuery bound cache).1.length ∧
      (∀ n, n ≤ bound → (standaloneEverywhereWtopQuery bound cache).1.getD n 0 = FocusTopNumber n) ∧
      StandaloneEverywhereWtopCacheModels (standaloneEverywhereWtopQuery bound cache).2 := by
  have fresh : bound < (standaloneEverywhereWtopFreshTable bound).length ∧
      (∀ n, n ≤ bound → (standaloneEverywhereWtopFreshTable bound).getD n 0 = FocusTopNumber n) ∧
      StandaloneEverywhereWtopCacheModels (some (standaloneEverywhereWtopFreshTable bound)) :=
    ⟨by rw [standalone_everywhere_wtop_fresh_length]; omega,
      standalone_everywhere_wtop_fresh_getter bound,
      standalone_everywhere_wtop_fresh_cache_models bound⟩
  cases cache with
  | none => exact fresh
  | some values =>
    by_cases enough : bound < values.length
    · simp only [standaloneEverywhereWtopQuery, ite_eq_left enough]
      exact ⟨enough, (fun n bounded => model n (by omega)), model⟩
    · simpa only [standaloneEverywhereWtopQuery, enough, ite_false] using fresh

theorem standalone_everywhere_wtop_cache_hit (bound : Nat) (values : List Nat)
    (enough : bound < values.length) :
    standaloneEverywhereWtopQuery bound (some values) = (values, some values) := by
  simp only [standaloneEverywhereWtopQuery, enough, ite_true]

theorem standalone_everywhere_wtop_query_complete (bound : Nat) (cache : Option (List Nat))
    (model : StandaloneEverywhereWtopCacheModels cache) :
    (standaloneEverywhereWtopQuery bound cache).2 = some (standaloneEverywhereWtopQuery bound cache).1 ∧
      (∀ n, n < (standaloneEverywhereWtopQuery bound cache).1.length →
        (standaloneEverywhereWtopQuery bound cache).1.getD n 0 = FocusTopNumber n) := by
  have linked : (standaloneEverywhereWtopQuery bound cache).2 =
      some (standaloneEverywhereWtopQuery bound cache).1 := by
    cases cache with
    | none => rfl
    | some values =>
      by_cases enough : bound < values.length
      · rw [standalone_everywhere_wtop_cache_hit bound values enough]
      · simp only [standaloneEverywhereWtopQuery, enough, ite_false]
  have entire := (standalone_everywhere_wtop_query_models bound cache model).2.2
  rw [linked] at entire
  exact ⟨linked, entire⟩

abbrev StandaloneEverywhereAssemblyState := List (Nat × Nat) × Option (List Nat)

def StandaloneEverywhereAssemblyModels (state : StandaloneEverywhereAssemblyState) : Prop :=
  (state.1.map Prod.fst).Nodup ∧
    (∀ pair ∈ state.1, pair.2 = FocusTopNumber pair.1) ∧
    StandaloneEverywhereWtopCacheModels state.2

def standaloneEverywhereAssemblyQuery (j : Nat) (state : StandaloneEverywhereAssemblyState) :
    Nat × StandaloneEverywhereAssemblyState :=
  match state.1.lookup j with
  | some value => (value, state)
  | none =>
    let table := standaloneEverywhereWtopQuery (max j 8) state.2
    let value := table.1.getD j 0
    (value, ((j, value) :: state.1, table.2))

theorem standalone_everywhere_assembly_empty_models :
    StandaloneEverywhereAssemblyModels ([], none) := by
  constructor
  · exact List.nodup_nil
  · constructor
    · intro pair member
      cases member
    · trivial

theorem standalone_everywhere_assembly_query_models (j : Nat)
    (state : StandaloneEverywhereAssemblyState) (model : StandaloneEverywhereAssemblyModels state) :
    (standaloneEverywhereAssemblyQuery j state).1 = FocusTopNumber j ∧
      StandaloneEverywhereAssemblyModels (standaloneEverywhereAssemblyQuery j state).2 := by
  cases found : state.1.lookup j with
  | some value =>
    simp only [standaloneEverywhereAssemblyQuery, found]
    obtain ⟨before, after, equation, _⟩ := List.lookup_eq_some_iff.mp found
    have member : (j, value) ∈ state.1 := by rw [equation]; simp
    exact ⟨model.2.1 (j, value) member, model⟩
  | none =>
    have table := standalone_everywhere_wtop_query_models (max j 8) state.2 model.2.2
    have value := table.2.1 j (Nat.le_max_left j 8)
    have freshKey : j ∉ state.1.map Prod.fst := by
      intro member
      obtain ⟨pair, pairMember, same⟩ := List.mem_map.mp member
      have present : (state.1.lookup j).isSome := List.lookup_isSome_iff.mpr
        ⟨pair, pairMember, by simp only [same, beq_self_eq_true]⟩
      simp only [found, Option.isSome_none] at present
      cases present
    simp only [standaloneEverywhereAssemblyQuery, found]
    constructor
    · exact value
    · constructor
      · exact List.nodup_cons.mpr ⟨freshKey, model.1⟩
      · constructor
        · intro pair member
          rcases List.mem_cons.mp member with same | old
          · subst pair
            exact value
          · exact model.2.1 pair old
        · exact table.2.2

def standaloneEverywhereAssemblyRun : List Nat → StandaloneEverywhereAssemblyState →
    List Nat × StandaloneEverywhereAssemblyState
  | [], state => ([], state)
  | j :: queries, state =>
    let first := standaloneEverywhereAssemblyQuery j state
    let later := standaloneEverywhereAssemblyRun queries first.2
    (first.1 :: later.1, later.2)

theorem standalone_everywhere_assembly_run_models (queries : List Nat)
    (state : StandaloneEverywhereAssemblyState) (model : StandaloneEverywhereAssemblyModels state) :
    (standaloneEverywhereAssemblyRun queries state).1 = queries.map FocusTopNumber ∧
      StandaloneEverywhereAssemblyModels (standaloneEverywhereAssemblyRun queries state).2 := by
  induction queries generalizing state with
  | nil => exact ⟨rfl, model⟩
  | cons j queries ih =>
    have first := standalone_everywhere_assembly_query_models j state model
    have later := ih (standaloneEverywhereAssemblyQuery j state).2 first.2
    constructor
    · change (standaloneEverywhereAssemblyQuery j state).1 ::
        (standaloneEverywhereAssemblyRun queries (standaloneEverywhereAssemblyQuery j state).2).1 =
        FocusTopNumber j :: queries.map FocusTopNumber
      rw [first.1, later.1]
    · exact later.2

theorem standalone_everywhere_assembly_source_queries (queries : List Nat) :
    (standaloneEverywhereAssemblyRun queries ([], none)).1 = queries.map FocusTopNumber ∧
      StandaloneEverywhereAssemblyModels (standaloneEverywhereAssemblyRun queries ([], none)).2 :=
  standalone_everywhere_assembly_run_models queries ([], none) standalone_everywhere_assembly_empty_models

end ReducibleFlow.Formal

