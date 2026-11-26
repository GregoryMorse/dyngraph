module
public import StandaloneEverywhereDAGRows

@[expose] public section

/-! Actual _fmm_dagss ordered k/i/item execution and finite ("d",n)
cache. The source's skipped pairs bypass the child call. All key bounds,
positive stored counts and unique dictionary keys follow from empty state.
Whole DAG cardinality correspondence remains a separate table bridge. -/
namespace ReducibleFlow.Formal

abbrev StandaloneEverywhereDAGState := List ((String × Nat) × StandaloneEverywhereDAGTable)

def StandaloneEverywhereDAGCacheStored (state : StandaloneEverywhereDAGState) : Prop :=
  (state.map Prod.fst).Nodup ∧ ∀ entry ∈ state,
    entry.1.1 = "d" ∧ StandaloneEverywhereDAGStored entry.1.2 entry.2

def StandaloneEverywhereDAGCallbackStored (bound : Nat)
    (query : Nat → StandaloneEverywhereDAGState → StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState) : Prop :=
  ∀ m, m < bound → ∀ state, StandaloneEverywhereDAGCacheStored state →
    StandaloneEverywhereDAGStored m (query m state).1 ∧
      StandaloneEverywhereDAGCacheStored (query m state).2

def standaloneEverywhereDAGLayer
    (query : Nat → StandaloneEverywhereDAGState → StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState)
    (n k : Nat) : List Nat → StandaloneEverywhereDAGTable → StandaloneEverywhereDAGState →
      StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState
  | [], table, state => (table, state)
  | i :: indices, table, state =>
    if standaloneEverywhereDAGSkip n k i then standaloneEverywhereDAGLayer query n k indices table state else
      let child := query (n - k) state
      let next := standaloneEverywhereDAGRows n k i child.1 table
      standaloneEverywhereDAGLayer query n k indices next child.2

theorem standalone_everywhere_dag_layer_stored (n k : Nat) (positive : 0 < k) (bounded : k ≤ n)
    (query : Nat → StandaloneEverywhereDAGState → StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState)
    (callback : StandaloneEverywhereDAGCallbackStored n query) (indices : List Nat)
    (indexBounds : ∀ i ∈ indices, i ≤ k) (table : StandaloneEverywhereDAGTable)
    (stored : StandaloneEverywhereDAGStored n table) (state : StandaloneEverywhereDAGState)
    (valid : StandaloneEverywhereDAGCacheStored state) :
    StandaloneEverywhereDAGStored n (standaloneEverywhereDAGLayer query n k indices table state).1 ∧
      StandaloneEverywhereDAGCacheStored (standaloneEverywhereDAGLayer query n k indices table state).2 := by
  induction indices generalizing table state with
  | nil => exact ⟨stored, valid⟩
  | cons i indices ih =>
    have laterBounds : ∀ j ∈ indices, j ≤ k := fun j member => indexBounds j (by simp [member])
    by_cases skipped : standaloneEverywhereDAGSkip n k i
    · simp only [standaloneEverywhereDAGLayer, skipped, ite_true]
      exact ih laterBounds table stored state valid
    · have child := callback (n - k) (by omega) state valid
      have next := standalone_everywhere_dag_rows_stored n k i bounded (indexBounds i (by simp))
        (query (n - k) state).1 table child.1 stored
      simp only [standaloneEverywhereDAGLayer, skipped, ite_false]
      exact ih laterBounds (standaloneEverywhereDAGRows n k i (query (n - k) state).1 table)
        next (query (n - k) state).2 child.2

def standaloneEverywhereDAGLayers
    (query : Nat → StandaloneEverywhereDAGState → StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState)
    (n : Nat) : List Nat → StandaloneEverywhereDAGTable → StandaloneEverywhereDAGState →
      StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState
  | [], table, state => (table, state)
  | k :: sizes, table, state =>
    let layer := standaloneEverywhereDAGLayer query n k (List.range (k + 1)) table state
    standaloneEverywhereDAGLayers query n sizes layer.1 layer.2

theorem standalone_everywhere_dag_layers_stored (n : Nat)
    (query : Nat → StandaloneEverywhereDAGState → StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState)
    (callback : StandaloneEverywhereDAGCallbackStored n query) (sizes : List Nat)
    (sizeBounds : ∀ k ∈ sizes, 0 < k ∧ k ≤ n) (table : StandaloneEverywhereDAGTable)
    (stored : StandaloneEverywhereDAGStored n table) (state : StandaloneEverywhereDAGState)
    (valid : StandaloneEverywhereDAGCacheStored state) :
    StandaloneEverywhereDAGStored n (standaloneEverywhereDAGLayers query n sizes table state).1 ∧
      StandaloneEverywhereDAGCacheStored (standaloneEverywhereDAGLayers query n sizes table state).2 := by
  induction sizes generalizing table state with
  | nil => exact ⟨stored, valid⟩
  | cons k sizes ih =>
    have bounds := sizeBounds k (by simp)
    have layer := standalone_everywhere_dag_layer_stored n k bounds.1 bounds.2 query callback
      (List.range (k + 1)) (fun i member => by have small := List.mem_range.mp member; omega)
      table stored state valid
    exact ih (fun j member => sizeBounds j (by simp [member]))
      (standaloneEverywhereDAGLayer query n k (List.range (k + 1)) table state).1 layer.1
      (standaloneEverywhereDAGLayer query n k (List.range (k + 1)) table state).2 layer.2

def standaloneEverywhereDAGFresh
    (query : Nat → StandaloneEverywhereDAGState → StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState)
    (n : Nat) (state : StandaloneEverywhereDAGState) : StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState :=
  if n = 0 then ([((0, 0), 1)], state) else
    standaloneEverywhereDAGLayers query n (List.range' 1 n) [] state

theorem standalone_everywhere_dag_fresh_stored (n : Nat)
    (query : Nat → StandaloneEverywhereDAGState → StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState)
    (callback : StandaloneEverywhereDAGCallbackStored n query) (state : StandaloneEverywhereDAGState)
    (valid : StandaloneEverywhereDAGCacheStored state) :
    StandaloneEverywhereDAGStored n (standaloneEverywhereDAGFresh query n state).1 ∧
      StandaloneEverywhereDAGCacheStored (standaloneEverywhereDAGFresh query n state).2 := by
  by_cases empty : n = 0
  · subst n
    simp only [standaloneEverywhereDAGFresh, ite_true]
    constructor
    · constructor
      · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
      · intro entry member
        have same := List.mem_singleton.mp member
        subst entry
        exact ⟨by decide, by decide, by decide⟩
    · exact valid
  · simp only [standaloneEverywhereDAGFresh, empty, ite_false]
    exact standalone_everywhere_dag_layers_stored n query callback (List.range' 1 n)
      (fun k member => by have bounds := List.mem_range'.mp member; omega) []
      ⟨List.nodup_nil, fun entry member => by cases member⟩ state valid

def standaloneEverywhereDAGStore (n : Nat) (table : StandaloneEverywhereDAGTable)
    (state : StandaloneEverywhereDAGState) : StandaloneEverywhereDAGState :=
  (("d", n), table) :: state.filter (fun entry => entry.1 != ("d", n))

theorem standalone_everywhere_dag_store_stored (n : Nat) (table : StandaloneEverywhereDAGTable)
    (stored : StandaloneEverywhereDAGStored n table) (state : StandaloneEverywhereDAGState)
    (valid : StandaloneEverywhereDAGCacheStored state) :
    StandaloneEverywhereDAGCacheStored (standaloneEverywhereDAGStore n table state) := by
  constructor
  · apply List.nodup_cons.mpr
    constructor
    · intro member
      obtain ⟨entry, filtered, same⟩ := List.mem_map.mp member
      have different := (List.mem_filter.mp filtered).2
      simp only [same, bne_self_eq_false] at different
      cases different
    · exact List.Nodup.sublist (List.filter_sublist.map Prod.fst) valid.1
  · intro entry member
    rcases List.mem_cons.mp member with same | old
    · subst entry
      exact ⟨rfl, stored⟩
    · exact valid.2 entry (List.mem_filter.mp old).1

def standaloneEverywhereDAGQuery : Nat → Nat → StandaloneEverywhereDAGState →
    StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState
  | 0, n, state => ((state.lookup ("d", n)).getD [], state)
  | fuel + 1, n, state =>
    match state.lookup ("d", n) with
    | some table => (table, state)
    | none =>
      let fresh := standaloneEverywhereDAGFresh (standaloneEverywhereDAGQuery fuel) n state
      (fresh.1, standaloneEverywhereDAGStore n fresh.1 fresh.2)

theorem standalone_everywhere_dag_query_stored (fuel n : Nat) (enough : n < fuel)
    (state : StandaloneEverywhereDAGState) (valid : StandaloneEverywhereDAGCacheStored state) :
    StandaloneEverywhereDAGStored n (standaloneEverywhereDAGQuery fuel n state).1 ∧
      StandaloneEverywhereDAGCacheStored (standaloneEverywhereDAGQuery fuel n state).2 := by
  induction fuel generalizing n state with
  | zero => omega
  | succ fuel ih =>
    cases found : state.lookup ("d", n) with
    | some table =>
      simp only [standaloneEverywhereDAGQuery, found]
      obtain ⟨before, after, equation, _⟩ := List.lookup_eq_some_iff.mp found
      have stored := (valid.2 (("d", n), table) (by rw [equation]; simp)).2
      exact ⟨stored, valid⟩
    | none =>
      have callback : StandaloneEverywhereDAGCallbackStored n (standaloneEverywhereDAGQuery fuel) := by
        intro m smaller current currentValid
        exact ih m (by omega) current currentValid
      have fresh := standalone_everywhere_dag_fresh_stored n (standaloneEverywhereDAGQuery fuel)
        callback state valid
      simp only [standaloneEverywhereDAGQuery, found]
      exact ⟨fresh.1, standalone_everywhere_dag_store_stored n _ fresh.1 _ fresh.2⟩

theorem standalone_everywhere_dag_cache_hit (fuel n : Nat) (table : StandaloneEverywhereDAGTable)
    (state : StandaloneEverywhereDAGState) (found : state.lookup ("d", n) = some table) :
    standaloneEverywhereDAGQuery fuel n state = (table, state) := by
  cases fuel <;> simp only [standaloneEverywhereDAGQuery, found, Option.getD_some]

def standaloneEverywhereDAGSourceQuery (n : Nat) (state : StandaloneEverywhereDAGState) :
    StandaloneEverywhereDAGTable × StandaloneEverywhereDAGState := standaloneEverywhereDAGQuery (n + 1) n state

theorem standalone_everywhere_dag_empty_cache_stored : StandaloneEverywhereDAGCacheStored [] :=
  ⟨List.nodup_nil, fun entry member => by cases member⟩

theorem standalone_everywhere_dag_source_support (n : Nat) :
    StandaloneEverywhereDAGStored n (standaloneEverywhereDAGSourceQuery n []).1 ∧
      StandaloneEverywhereDAGCacheStored (standaloneEverywhereDAGSourceQuery n []).2 :=
  standalone_everywhere_dag_query_stored (n + 1) n (by omega) [] standalone_everywhere_dag_empty_cache_stored

theorem standalone_everywhere_dag_source_zero :
    standaloneEverywhereDAGSourceQuery 0 [] =
      ([((0, 0), 1)], [(("d", 0), [((0, 0), 1)])]) := rfl

end ReducibleFlow.Formal

