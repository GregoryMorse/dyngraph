module
public import StandaloneValidHeaderFMMMarkedSparseSupport

@[expose] public section

/-! Actual projected m3 memo and genuine DAG callback. The public n+1 fuel
is sufficient by strict size descent at every n, not a finite-prefix bound.
The shared heterogeneous dictionary adapter remains separate. -/
namespace ReducibleFlow.Formal

structure StandaloneValidHeaderFMMMarkedState where
  dag : StandaloneEverywhereDAGState
  marked : List (Nat × StandaloneValidHeaderFMMMarkedTable)

def StandaloneValidHeaderFMMMarkedCacheModels (state : StandaloneValidHeaderFMMMarkedState) : Prop :=
  StandaloneEverywhereDAGCacheModels state.dag ∧ (state.marked.map Prod.fst).Nodup ∧
    ∀ entry ∈ state.marked, StandaloneValidHeaderFMMMarkedStored entry.2 ∧
      StandaloneValidHeaderFMMMarkedCountModels entry.1 entry.2

def standaloneValidHeaderFMMMarkedDagQuery (n : Nat) (state : StandaloneValidHeaderFMMMarkedState) :
    StandaloneEverywhereDAGTable × StandaloneValidHeaderFMMMarkedState :=
  let child := standaloneEverywhereDAGSourceQuery n state.dag
  (child.1, ⟨child.2, state.marked⟩)

theorem standalone_valid_header_fmm_marked_dag_query_models (n : Nat)
    (state : StandaloneValidHeaderFMMMarkedState) (valid : StandaloneValidHeaderFMMMarkedCacheModels state) :
    StandaloneEverywhereDAGStored n (standaloneValidHeaderFMMMarkedDagQuery n state).1 ∧
      StandaloneEverywhereDAGCountModels n (standaloneValidHeaderFMMMarkedDagQuery n state).1 ∧
      StandaloneValidHeaderFMMMarkedCacheModels (standaloneValidHeaderFMMMarkedDagQuery n state).2 := by
  have stored := standalone_everywhere_dag_query_stored (n + 1) n (by omega) state.dag valid.1.1
  have counted := standalone_everywhere_dag_source_query_count_models n state.dag valid.1
  exact ⟨stored.1, counted.1, counted.2, valid.2⟩

def standaloneValidHeaderFMMMarkedStore (n : Nat) (table : StandaloneValidHeaderFMMMarkedTable)
    (state : StandaloneValidHeaderFMMMarkedState) : StandaloneValidHeaderFMMMarkedState :=
  ⟨state.dag, (n, table) :: state.marked.filter (fun entry => entry.1 != n)⟩

theorem standalone_valid_header_fmm_marked_store_models (n : Nat)
    (table : StandaloneValidHeaderFMMMarkedTable) (stored : StandaloneValidHeaderFMMMarkedStored table)
    (counted : StandaloneValidHeaderFMMMarkedCountModels n table)
    (state : StandaloneValidHeaderFMMMarkedState) (valid : StandaloneValidHeaderFMMMarkedCacheModels state) :
    StandaloneValidHeaderFMMMarkedCacheModels (standaloneValidHeaderFMMMarkedStore n table state) := by
  refine ⟨valid.1, ?_, ?_⟩
  · apply List.nodup_cons.mpr
    constructor
    · intro member
      obtain ⟨entry, filtered, same⟩ := List.mem_map.mp member
      have different := (List.mem_filter.mp filtered).2
      simp only [same, bne_self_eq_false] at different
      cases different
    · exact List.Nodup.sublist (List.filter_sublist.map Prod.fst) valid.2.1
  · intro entry member
    rcases List.mem_cons.mp member with same | previous
    · subst entry
      exact ⟨stored, counted⟩
    · exact valid.2.2 entry (List.mem_filter.mp previous).1

def standaloneValidHeaderFMMMarkedMemoQuery : Nat → Nat → StandaloneValidHeaderFMMMarkedState →
    StandaloneValidHeaderFMMMarkedTable × StandaloneValidHeaderFMMMarkedState
  | 0, n, state => ((state.marked.lookup n).getD [], state)
  | fuel + 1, n, state =>
    match state.marked.lookup n with
    | some table => (table, state)
    | none =>
      let fresh := standaloneValidHeaderFMMMarkedFresh standaloneValidHeaderFMMMarkedDagQuery
        (standaloneValidHeaderFMMMarkedMemoQuery fuel) n state
      (fresh.1, standaloneValidHeaderFMMMarkedStore n fresh.1 fresh.2)

theorem standalone_valid_header_fmm_marked_memo_query_models (fuel n : Nat) (enough : n < fuel)
    (state : StandaloneValidHeaderFMMMarkedState) (valid : StandaloneValidHeaderFMMMarkedCacheModels state) :
    StandaloneValidHeaderFMMMarkedStored (standaloneValidHeaderFMMMarkedMemoQuery fuel n state).1 ∧
      StandaloneValidHeaderFMMMarkedCountModels n (standaloneValidHeaderFMMMarkedMemoQuery fuel n state).1 ∧
      StandaloneValidHeaderFMMMarkedCacheModels (standaloneValidHeaderFMMMarkedMemoQuery fuel n state).2 := by
  induction fuel generalizing n state with
  | zero => omega
  | succ fuel ih =>
    cases found : state.marked.lookup n with
    | some table =>
      simp only [standaloneValidHeaderFMMMarkedMemoQuery, found]
      obtain ⟨before, after, equation, _⟩ := List.lookup_eq_some_iff.mp found
      have model := valid.2.2 (n, table) (by rw [equation]; simp)
      exact ⟨model.1, model.2, valid⟩
    | none =>
      have fresh := standalone_valid_header_fmm_marked_fresh_complete_models
        StandaloneValidHeaderFMMMarkedCacheModels standaloneValidHeaderFMMMarkedDagQuery
        (standaloneValidHeaderFMMMarkedMemoQuery fuel) n
        (fun m _ current currentValid => standalone_valid_header_fmm_marked_dag_query_models m current currentValid)
        (fun m smaller current currentValid => ih m (by omega) current currentValid) state valid
      simp only [standaloneValidHeaderFMMMarkedMemoQuery, found]
      exact ⟨fresh.1, fresh.2.1,
        standalone_valid_header_fmm_marked_store_models n _ fresh.1 fresh.2.1 _ fresh.2.2⟩

def standaloneValidHeaderFMMMarkedSourceQuery (n : Nat) (state : StandaloneValidHeaderFMMMarkedState) :
    StandaloneValidHeaderFMMMarkedTable × StandaloneValidHeaderFMMMarkedState :=
  standaloneValidHeaderFMMMarkedMemoQuery (n + 1) n state

theorem standalone_valid_header_fmm_marked_source_query_models (n : Nat)
    (state : StandaloneValidHeaderFMMMarkedState) (valid : StandaloneValidHeaderFMMMarkedCacheModels state) :
    StandaloneValidHeaderFMMMarkedStored (standaloneValidHeaderFMMMarkedSourceQuery n state).1 ∧
      StandaloneValidHeaderFMMMarkedCountModels n (standaloneValidHeaderFMMMarkedSourceQuery n state).1 ∧
      StandaloneValidHeaderFMMMarkedCacheModels (standaloneValidHeaderFMMMarkedSourceQuery n state).2 :=
  standalone_valid_header_fmm_marked_memo_query_models (n + 1) n (by omega) state valid

theorem standalone_valid_header_fmm_marked_empty_cache_models :
    StandaloneValidHeaderFMMMarkedCacheModels ⟨[], []⟩ :=
  ⟨standalone_everywhere_dag_empty_cache_models, List.nodup_nil, fun _ member => by cases member⟩

theorem standalone_valid_header_fmm_marked_source_dictionary_native (n : Nat)
    (state : StandaloneValidHeaderFMMMarkedState) (valid : StandaloneValidHeaderFMMMarkedCacheModels state)
    (key : StandaloneValidHeaderFMMMarkedKey) :
    ((standaloneValidHeaderFMMMarkedSourceQuery n state).1.lookup key).getD 0 =
      markedDAGSourceSinkTable n key.1 key.2.1 key.2.2.1 key.2.2.2 := by
  have models := standalone_valid_header_fmm_marked_source_query_models n state valid
  exact standalone_valid_header_fmm_marked_dictionary_native n _ models.1 models.2.1.1 key

theorem standalone_valid_header_fmm_marked_source_literal_count (n : Nat)
    (state : StandaloneValidHeaderFMMMarkedState) (valid : StandaloneValidHeaderFMMMarkedCacheModels state)
    (key : StandaloneValidHeaderFMMMarkedKey) :
    ((standaloneValidHeaderFMMMarkedSourceQuery n state).1.lookup key).getD 0 =
      (MarkedDAGSourceSinkNumber n key.1 key.2.1 key.2.2.1 key.2.2.2 : Int) := by
  rw [standalone_valid_header_fmm_marked_source_dictionary_native n state valid key,
    marked_dag_source_sink_table_exact]

theorem standalone_valid_header_fmm_marked_cache_hit (fuel n : Nat)
    (state : StandaloneValidHeaderFMMMarkedState) (table : StandaloneValidHeaderFMMMarkedTable)
    (found : state.marked.lookup n = some table) :
    standaloneValidHeaderFMMMarkedMemoQuery fuel n state = (table, state) := by
  cases fuel <;> simp only [standaloneValidHeaderFMMMarkedMemoQuery, found, Option.getD_some]

def standaloneValidHeaderFMMMarkedRequests : List Nat → StandaloneValidHeaderFMMMarkedState →
    List (Nat × StandaloneValidHeaderFMMMarkedTable) × StandaloneValidHeaderFMMMarkedState
  | [], state => ([], state)
  | n :: rest, state =>
    let first := standaloneValidHeaderFMMMarkedSourceQuery n state
    let later := standaloneValidHeaderFMMMarkedRequests rest first.2
    ((n, first.1) :: later.1, later.2)

theorem standalone_valid_header_fmm_marked_requests_models (requests : List Nat)
    (state : StandaloneValidHeaderFMMMarkedState) (valid : StandaloneValidHeaderFMMMarkedCacheModels state) :
    ((standaloneValidHeaderFMMMarkedRequests requests state).1.map Prod.fst = requests) ∧
      (∀ entry ∈ (standaloneValidHeaderFMMMarkedRequests requests state).1,
        StandaloneValidHeaderFMMMarkedStored entry.2 ∧ StandaloneValidHeaderFMMMarkedCountModels entry.1 entry.2) ∧
      StandaloneValidHeaderFMMMarkedCacheModels (standaloneValidHeaderFMMMarkedRequests requests state).2 := by
  induction requests generalizing state with
  | nil => exact ⟨rfl, ⟨(fun _ member => by cases member), valid⟩⟩
  | cons n rest ih =>
    have first := standalone_valid_header_fmm_marked_source_query_models n state valid
    have later := ih (standaloneValidHeaderFMMMarkedSourceQuery n state).2 first.2.2
    simp only [standaloneValidHeaderFMMMarkedRequests]
    refine ⟨?_, ?_, later.2.2⟩
    · simp only [List.map_cons, later.1]
    · intro entry member
      rcases List.mem_cons.mp member with same | old
      · subst entry
        exact ⟨first.1, first.2.1⟩
      · exact later.2.1 entry old

theorem standalone_valid_header_fmm_marked_source_zero :
    standaloneValidHeaderFMMMarkedSourceQuery 0 ⟨[], []⟩ =
      ([], ⟨[], [(0, [])]⟩) := rfl

theorem standalone_valid_header_fmm_marked_source_one :
    standaloneValidHeaderFMMMarkedSourceQuery 1 ⟨[], []⟩ =
      ([((1, 1, 0, 0), 1)], ⟨[], [(1, [((1, 1, 0, 0), 1)])]⟩) := rfl

end ReducibleFlow.Formal

