module
public import StandaloneValidHeaderSelfcoreContextIntern

@[expose] public section

/-! Concrete ownership of context payloads by intern keys and earlier parent
rows. This invariant is checked against the actual arrays, not a status flag. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderSelfcoreContextOwner : Nat → List (StandaloneValidHeaderSelfcoreContextKey × Nat) →
    Option StandaloneValidHeaderSelfcoreContextKey
  | _id,[] => none
  | id,(key,index)::rest => if index=id then some key else standaloneValidHeaderSelfcoreContextOwner id rest

def standaloneValidHeaderSelfcoreContextOwnerQgt : StandaloneValidHeaderSelfcoreContextKey → Option (List Nat)
  | .root _ => none
  | .child _ qgt _ => some qgt

def standaloneValidHeaderSelfcoreContextExpected (state : StandaloneValidHeaderSelfcoreContextState) :
    StandaloneValidHeaderSelfcoreContextKey → Option StandaloneValidHeaderSelfcoreContextRow
  | .root base => some (standaloneValidHeaderSelfcoreContextRootRow base)
  | .child parent qgt t => (state.contexts[parent]?).bind (fun parentRow =>
      (standaloneValidHeaderSelfcoreContextOwner parent state.ids).map (fun parentKey =>
        standaloneValidHeaderSelfcoreContextChildRow parentRow.depth parent qgt t parentRow.base
          (standaloneValidHeaderSelfcoreContextOwnerQgt parentKey)))

def StandaloneValidHeaderSelfcoreContextParentsBounded (state : StandaloneValidHeaderSelfcoreContextState) :
    StandaloneValidHeaderSelfcoreContextKey → Prop
  | .root _ => True
  | .child parent _ _ => parent<state.contexts.length

def StandaloneValidHeaderSelfcoreContextOwned (state : StandaloneValidHeaderSelfcoreContextState) : Prop :=
  state.caches.length=state.contexts.length ∧ ∀ entry∈state.ids,
    entry.2<state.contexts.length ∧
    state.contexts[entry.2]?=standaloneValidHeaderSelfcoreContextExpected state entry.1 ∧
    match entry.1 with
    | .root _ => True
    | .child parent _ _ => parent<entry.2

public theorem expectedAfterAppend (state : StandaloneValidHeaderSelfcoreContextState)
    (key : StandaloneValidHeaderSelfcoreContextKey) (row : StandaloneValidHeaderSelfcoreContextRow)
    (other : StandaloneValidHeaderSelfcoreContextKey)
    (bounded : StandaloneValidHeaderSelfcoreContextParentsBounded state other) :
    standaloneValidHeaderSelfcoreContextExpected
      ⟨(key,state.contexts.length)::state.ids,state.contexts++[row],state.caches++[[]]⟩ other=
      standaloneValidHeaderSelfcoreContextExpected state other := by
  cases other with
  | root base => rfl
  | child parent qgt t =>
    change parent<state.contexts.length at bounded
    simp only [standaloneValidHeaderSelfcoreContextExpected,List.getElem?_append_left bounded,
      standaloneValidHeaderSelfcoreContextOwner,ite_eq_right (by omega : state.contexts.length≠parent)]

theorem standalone_valid_header_selfcore_context_intern_owned_preservation
    (key : StandaloneValidHeaderSelfcoreContextKey) (row : StandaloneValidHeaderSelfcoreContextRow)
    (state : StandaloneValidHeaderSelfcoreContextState) (valid : StandaloneValidHeaderSelfcoreContextOwned state)
    (expected : standaloneValidHeaderSelfcoreContextExpected state key=some row)
    (parentBound : StandaloneValidHeaderSelfcoreContextParentsBounded state key) :
    StandaloneValidHeaderSelfcoreContextOwned (standaloneValidHeaderSelfcoreContextIntern key row state).2 := by
  unfold standaloneValidHeaderSelfcoreContextIntern
  split
  · exact valid
  · refine ⟨by simp only [List.length_append,List.length_singleton,valid.1],?_⟩
    intro entry inside
    simp only [List.mem_cons] at inside
    rcases inside with same | old
    · subst entry
      refine ⟨by simp,?_,?_⟩
      · rw [expectedAfterAppend state key row key parentBound,expected]
        simp
      · cases key with
        | root base => trivial
        | child parent qgt t => exact parentBound
    · have previous := valid.2 entry old
      refine ⟨by simp only [List.length_append,List.length_singleton]; omega,?_,previous.2.2⟩
      have bounded : StandaloneValidHeaderSelfcoreContextParentsBounded state entry.1 := by
        cases kind : entry.1 with
        | root base => trivial
        | child parent qgt t =>
          have less := previous.2.2
          rw [kind] at less
          exact Nat.lt_trans less previous.1
      rw [expectedAfterAppend state key row entry.1 bounded,List.getElem?_append_left previous.1]
      exact previous.2.1

theorem standalone_valid_header_selfcore_context_root_owned_preservation
    (base : Nat) (state : StandaloneValidHeaderSelfcoreContextState)
    (valid : StandaloneValidHeaderSelfcoreContextOwned state) :
    StandaloneValidHeaderSelfcoreContextOwned (standaloneValidHeaderSelfcoreContextRootQuery base state).2 :=
  standalone_valid_header_selfcore_context_intern_owned_preservation (.root base) _ state valid rfl True.intro

theorem standalone_valid_header_selfcore_context_empty_owned :
    StandaloneValidHeaderSelfcoreContextOwned ⟨[],[],[]⟩ := by
  refine ⟨rfl,?_⟩
  intro entry impossible
  cases impossible

public theorem portPrivate_StandaloneValidHeaderSelfcoreContextOwnership_lookupMember (ids : List (StandaloneValidHeaderSelfcoreContextKey × Nat))
    (key : StandaloneValidHeaderSelfcoreContextKey) (id : Nat) (hit : ids.lookup key=some id) : (key,id)∈ids := by
  induction ids with
  | nil => simp at hit
  | cons entry rest ih =>
    rcases entry with ⟨other,index⟩
    by_cases same : key=other
    · subst other
      simp only [List.lookup_cons,beq_self_eq_true] at hit
      cases hit
      exact List.mem_cons_self
    · have later : rest.lookup key=some id := by
        simpa only [List.lookup_cons,beq_eq_false_iff_ne.mpr same] using hit
      exact List.mem_cons_of_mem _ (ih later)

theorem standalone_valid_header_selfcore_context_owned_hit_recovers_payload
    (state : StandaloneValidHeaderSelfcoreContextState) (valid : StandaloneValidHeaderSelfcoreContextOwned state)
    (key : StandaloneValidHeaderSelfcoreContextKey) (id : Nat) (hit : state.ids.lookup key=some id) :
    id<state.contexts.length ∧ state.contexts[id]?=standaloneValidHeaderSelfcoreContextExpected state key := by
  have owned := valid.2 (key,id) (portPrivate_StandaloneValidHeaderSelfcoreContextOwnership_lookupMember state.ids key id hit)
  exact ⟨owned.1,owned.2.1⟩

theorem standalone_valid_header_selfcore_context_root_actual_query_recovers_row
    (base : Nat) (state : StandaloneValidHeaderSelfcoreContextState)
    (valid : StandaloneValidHeaderSelfcoreContextOwned state) :
    let result := standaloneValidHeaderSelfcoreContextRootQuery base state
    result.2.contexts[result.1]?=some (standaloneValidHeaderSelfcoreContextRootRow base) ∧
      StandaloneValidHeaderSelfcoreContextOwned result.2 := by
  refine ⟨?_,standalone_valid_header_selfcore_context_root_owned_preservation base state valid⟩
  cases found : state.ids.lookup (.root base) with
  | some id =>
    have recovered := (standalone_valid_header_selfcore_context_owned_hit_recovers_payload state valid (.root base) id found).2
    simpa only [standaloneValidHeaderSelfcoreContextRootQuery,
      standalone_valid_header_selfcore_context_intern_hit_before_allocation _ _ state id found,
      standaloneValidHeaderSelfcoreContextExpected] using recovered
  | none =>
    simp [standaloneValidHeaderSelfcoreContextRootQuery,standaloneValidHeaderSelfcoreContextIntern,found]

end ReducibleFlow.Formal

