module
public import StandaloneValidHeaderSelfcorePhysicalBudgets

@[expose] public section

/-! Literal root/child context keys, previous-row g payload and hit-before-
allocation interning. Prefix traversal/recovery and packed cache correctness
remain separate obligations; no imported evaluator correctness assumption. -/
namespace ReducibleFlow.Formal

inductive StandaloneValidHeaderSelfcoreContextKey where
  | root (base : Nat)
  | child (parent : Nat) (qgt : List Nat) (t : Nat)
  deriving DecidableEq

structure StandaloneValidHeaderSelfcoreContextRow where
  depth : Nat
  q : Nat
  previousShot : Option Nat
  t : Nat
  parent : Int
  base : Nat
  deriving DecidableEq

structure StandaloneValidHeaderSelfcoreContextState where
  ids : List (StandaloneValidHeaderSelfcoreContextKey × Nat)
  contexts : List StandaloneValidHeaderSelfcoreContextRow
  caches : List (FiniteWeightedTable Nat)

def standaloneValidHeaderSelfcoreContextRootRow (base : Nat) : StandaloneValidHeaderSelfcoreContextRow :=
  ⟨0,0,none,0,-1,base⟩

def standaloneValidHeaderSelfcoreContextPreviousShot (previous : Option (List Nat)) : Option Nat :=
  previous.bind (fun row => if 1<row.length then row[1]? else none)

def standaloneValidHeaderSelfcoreContextChildRow (z parent : Nat) (qgt : List Nat) (t base : Nat)
    (previous : Option (List Nat)) : StandaloneValidHeaderSelfcoreContextRow :=
  ⟨z+1,qgt.headD 0,standaloneValidHeaderSelfcoreContextPreviousShot previous,t,(parent : Int),base⟩

def standaloneValidHeaderSelfcoreContextIntern (key : StandaloneValidHeaderSelfcoreContextKey)
    (row : StandaloneValidHeaderSelfcoreContextRow) (state : StandaloneValidHeaderSelfcoreContextState) :
    Nat × StandaloneValidHeaderSelfcoreContextState :=
  match state.ids.lookup key with
  | some id => (id,state)
  | none => (state.contexts.length,
      ⟨(key,state.contexts.length)::state.ids,state.contexts++[row],state.caches++[[]]⟩)

def standaloneValidHeaderSelfcoreContextRootQuery (base : Nat) (state : StandaloneValidHeaderSelfcoreContextState) :=
  standaloneValidHeaderSelfcoreContextIntern (.root base) (standaloneValidHeaderSelfcoreContextRootRow base) state

def standaloneValidHeaderSelfcoreContextChildQuery (z parent : Nat) (qgt : List Nat) (t base : Nat)
    (previous : Option (List Nat)) (state : StandaloneValidHeaderSelfcoreContextState) :=
  standaloneValidHeaderSelfcoreContextIntern (.child parent qgt t)
    (standaloneValidHeaderSelfcoreContextChildRow z parent qgt t base previous) state

theorem standalone_valid_header_selfcore_context_intern_hit_before_allocation
    (key : StandaloneValidHeaderSelfcoreContextKey) (row : StandaloneValidHeaderSelfcoreContextRow)
    (state : StandaloneValidHeaderSelfcoreContextState) (id : Nat) (hit : state.ids.lookup key=some id) :
    standaloneValidHeaderSelfcoreContextIntern key row state=(id,state) := by
  simp only [standaloneValidHeaderSelfcoreContextIntern,hit]

theorem standalone_valid_header_selfcore_context_intern_miss_exact_allocation
    (key : StandaloneValidHeaderSelfcoreContextKey) (row : StandaloneValidHeaderSelfcoreContextRow)
    (state : StandaloneValidHeaderSelfcoreContextState) (miss : state.ids.lookup key=none) :
    let result := standaloneValidHeaderSelfcoreContextIntern key row state
    result.1=state.contexts.length ∧ result.2.ids.lookup key=some result.1 ∧
      result.2.contexts[result.1]?=some row ∧
      result.2.caches=state.caches++[[]] := by
  simp [standaloneValidHeaderSelfcoreContextIntern,miss]

theorem standalone_valid_header_selfcore_context_intern_array_alignment
    (key : StandaloneValidHeaderSelfcoreContextKey) (row : StandaloneValidHeaderSelfcoreContextRow)
    (state : StandaloneValidHeaderSelfcoreContextState) (aligned : state.caches.length=state.contexts.length) :
    (standaloneValidHeaderSelfcoreContextIntern key row state).2.caches.length=
      (standaloneValidHeaderSelfcoreContextIntern key row state).2.contexts.length := by
  unfold standaloneValidHeaderSelfcoreContextIntern
  split
  · exact aligned
  · simp only [List.length_append,List.length_singleton,aligned]

theorem standalone_valid_header_selfcore_context_child_previous_g_exact
    (z parent q g t base : Nat) (tail : List Nat) :
    (standaloneValidHeaderSelfcoreContextChildRow z parent [q] t base (some (q::g::tail))).previousShot=some g ∧
      (standaloneValidHeaderSelfcoreContextChildRow z parent [q,g] t base none).previousShot=none := by
  simp [standaloneValidHeaderSelfcoreContextChildRow,standaloneValidHeaderSelfcoreContextPreviousShot]

theorem standalone_valid_header_selfcore_context_child_allocated_parent_id_descends
    (z parent : Nat) (qgt : List Nat) (t base : Nat) (previous : Option (List Nat))
    (state : StandaloneValidHeaderSelfcoreContextState) (parentExists : parent<state.contexts.length)
    (miss : state.ids.lookup (.child parent qgt t)=none) :
    parent<(standaloneValidHeaderSelfcoreContextChildQuery z parent qgt t base previous state).1 := by
  simp only [standaloneValidHeaderSelfcoreContextChildQuery,standaloneValidHeaderSelfcoreContextIntern,miss]
  exact parentExists

theorem standalone_valid_header_selfcore_context_intern_old_contexts_preserved
    (key : StandaloneValidHeaderSelfcoreContextKey) (row : StandaloneValidHeaderSelfcoreContextRow)
    (state : StandaloneValidHeaderSelfcoreContextState) (id : Nat) (old : id<state.contexts.length) :
    (standaloneValidHeaderSelfcoreContextIntern key row state).2.contexts[id]?=state.contexts[id]? := by
  unfold standaloneValidHeaderSelfcoreContextIntern
  split
  · rfl
  · simp only [List.getElem?_append_left old]

def standaloneValidHeaderSelfcoreContextWalk : List (List Nat × Nat) → Nat → Option (List Nat) → Nat → Nat →
    StandaloneValidHeaderSelfcoreContextState → Nat × StandaloneValidHeaderSelfcoreContextState
  | [],_z,_previous,parent,_base,state => (parent,state)
  | entry::rest,z,previous,parent,base,state =>
    let current := standaloneValidHeaderSelfcoreContextChildQuery z parent entry.1 entry.2 base previous state
    standaloneValidHeaderSelfcoreContextWalk rest (z+1) (some entry.1) current.1 base current.2

def standaloneValidHeaderSelfcoreContextQuery (qgts : List (List Nat)) (degrees : List Nat) (base : Nat)
    (state : StandaloneValidHeaderSelfcoreContextState) : Nat × StandaloneValidHeaderSelfcoreContextState :=
  let root := standaloneValidHeaderSelfcoreContextRootQuery base state
  standaloneValidHeaderSelfcoreContextWalk (qgts.zip degrees) 0 none root.1 base root.2

theorem standalone_valid_header_selfcore_context_walk_preserves_array_alignment
    (rows : List (List Nat × Nat)) (z : Nat) (previous : Option (List Nat)) (parent base : Nat)
    (state : StandaloneValidHeaderSelfcoreContextState) (aligned : state.caches.length=state.contexts.length) :
    (standaloneValidHeaderSelfcoreContextWalk rows z previous parent base state).2.caches.length=
      (standaloneValidHeaderSelfcoreContextWalk rows z previous parent base state).2.contexts.length := by
  induction rows generalizing z previous parent state with
  | nil => exact aligned
  | cons entry rest ih =>
    exact ih (z+1) (some entry.1) _ _
      (standalone_valid_header_selfcore_context_intern_array_alignment _ _ state aligned)

theorem standalone_valid_header_selfcore_context_query_preserves_array_alignment
    (qgts : List (List Nat)) (degrees : List Nat) (base : Nat)
    (state : StandaloneValidHeaderSelfcoreContextState) (aligned : state.caches.length=state.contexts.length) :
    (standaloneValidHeaderSelfcoreContextQuery qgts degrees base state).2.caches.length=
      (standaloneValidHeaderSelfcoreContextQuery qgts degrees base state).2.contexts.length :=
  standalone_valid_header_selfcore_context_walk_preserves_array_alignment _ 0 none _ base _
    (standalone_valid_header_selfcore_context_intern_array_alignment _ _ state aligned)

theorem standalone_valid_header_selfcore_context_allocated_cache_initially_empty
    (key : StandaloneValidHeaderSelfcoreContextKey) (row : StandaloneValidHeaderSelfcoreContextRow)
    (state : StandaloneValidHeaderSelfcoreContextState) (aligned : state.caches.length=state.contexts.length)
    (miss : state.ids.lookup key=none) :
    (standaloneValidHeaderSelfcoreContextIntern key row state).2.caches[
      (standaloneValidHeaderSelfcoreContextIntern key row state).1]?=some [] := by
  simp only [standaloneValidHeaderSelfcoreContextIntern,miss]
  rw [← aligned]
  simp

end ReducibleFlow.Formal

