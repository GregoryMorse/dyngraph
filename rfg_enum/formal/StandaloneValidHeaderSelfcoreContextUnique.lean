module
public import StandaloneValidHeaderSelfcoreContextOwnership

@[expose] public section

/-! Unique context ID ownership and actual child hit/miss payload recovery.
This joins source child parameters to the stored parent row and owner key. -/
namespace ReducibleFlow.Formal

def StandaloneValidHeaderSelfcoreContextUniqueIds (state : StandaloneValidHeaderSelfcoreContextState) : Prop :=
  ∀ first∈state.ids, ∀ second∈state.ids, first.2=second.2 → first.1=second.1

theorem standalone_valid_header_selfcore_context_intern_unique_ids
    (key : StandaloneValidHeaderSelfcoreContextKey) (row : StandaloneValidHeaderSelfcoreContextRow)
    (state : StandaloneValidHeaderSelfcoreContextState) (owned : StandaloneValidHeaderSelfcoreContextOwned state)
    (unique : StandaloneValidHeaderSelfcoreContextUniqueIds state) :
    StandaloneValidHeaderSelfcoreContextUniqueIds (standaloneValidHeaderSelfcoreContextIntern key row state).2 := by
  unfold standaloneValidHeaderSelfcoreContextIntern
  split
  · exact unique
  · intro first memberFirst second memberSecond same
    simp only [List.mem_cons] at memberFirst memberSecond
    rcases memberFirst with eqFirst | oldFirst <;> rcases memberSecond with eqSecond | oldSecond
    · subst first; subst second; rfl
    · subst first
      have small := (owned.2 second oldSecond).1
      change state.contexts.length=second.2 at same
      omega
    · subst second
      have small := (owned.2 first oldFirst).1
      change first.2=state.contexts.length at same
      omega
    · exact unique first oldFirst second oldSecond same

public theorem ownerMember (ids : List (StandaloneValidHeaderSelfcoreContextKey × Nat))
    (unique : ∀ first∈ids, ∀ second∈ids, first.2=second.2 → first.1=second.1)
    (entry : StandaloneValidHeaderSelfcoreContextKey × Nat) (member : entry∈ids) :
    standaloneValidHeaderSelfcoreContextOwner entry.2 ids=some entry.1 := by
  induction ids with
  | nil => cases member
  | cons head rest ih =>
    by_cases same : head.2=entry.2
    · have keys := unique head List.mem_cons_self entry member same
      simp only [standaloneValidHeaderSelfcoreContextOwner,ite_eq_left same,keys]
    · have tail : entry∈rest := by
        rcases List.mem_cons.mp member with eq | inside
        · subst entry; exact False.elim (same rfl)
        · exact inside
      have tailUnique : ∀ first∈rest, ∀ second∈rest, first.2=second.2 → first.1=second.1 :=
        fun first firstIn second secondIn equal => unique first (List.mem_cons_of_mem _ firstIn)
          second (List.mem_cons_of_mem _ secondIn) equal
      simp only [standaloneValidHeaderSelfcoreContextOwner,ite_eq_right same]
      exact ih tailUnique tail

public theorem portPrivate_StandaloneValidHeaderSelfcoreContextUnique_lookupMember (ids : List (StandaloneValidHeaderSelfcoreContextKey × Nat))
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

theorem standalone_valid_header_selfcore_context_lookup_owner_key_exact
    (state : StandaloneValidHeaderSelfcoreContextState) (unique : StandaloneValidHeaderSelfcoreContextUniqueIds state)
    (key : StandaloneValidHeaderSelfcoreContextKey) (id : Nat) (hit : state.ids.lookup key=some id) :
    standaloneValidHeaderSelfcoreContextOwner id state.ids=some key :=
  ownerMember state.ids unique (key,id) (portPrivate_StandaloneValidHeaderSelfcoreContextUnique_lookupMember state.ids key id hit)

theorem standalone_valid_header_selfcore_context_empty_unique_ids :
    StandaloneValidHeaderSelfcoreContextUniqueIds ⟨[],[],[]⟩ := by
  intro first impossible
  cases impossible

theorem standalone_valid_header_selfcore_context_actual_child_recovers_parent_payload
    (state : StandaloneValidHeaderSelfcoreContextState) (owned : StandaloneValidHeaderSelfcoreContextOwned state)
    (unique : StandaloneValidHeaderSelfcoreContextUniqueIds state)
    (parentKey : StandaloneValidHeaderSelfcoreContextKey) (parent : Nat)
    (parentHit : state.ids.lookup parentKey=some parent)
    (parentRow : StandaloneValidHeaderSelfcoreContextRow) (parentRead : state.contexts[parent]?=some parentRow)
    (qgt : List Nat) (t : Nat) :
    let row := standaloneValidHeaderSelfcoreContextChildRow parentRow.depth parent qgt t parentRow.base
      (standaloneValidHeaderSelfcoreContextOwnerQgt parentKey)
    let result := standaloneValidHeaderSelfcoreContextChildQuery parentRow.depth parent qgt t parentRow.base
      (standaloneValidHeaderSelfcoreContextOwnerQgt parentKey) state
    result.2.contexts[result.1]?=some row ∧ StandaloneValidHeaderSelfcoreContextOwned result.2 ∧
      StandaloneValidHeaderSelfcoreContextUniqueIds result.2 := by
  have parentExists := (standalone_valid_header_selfcore_context_owned_hit_recovers_payload state owned parentKey parent parentHit).1
  have expected : standaloneValidHeaderSelfcoreContextExpected state (.child parent qgt t)=some
      (standaloneValidHeaderSelfcoreContextChildRow parentRow.depth parent qgt t parentRow.base
        (standaloneValidHeaderSelfcoreContextOwnerQgt parentKey)) := by
    simp only [standaloneValidHeaderSelfcoreContextExpected,parentRead,
      standalone_valid_header_selfcore_context_lookup_owner_key_exact state unique parentKey parent parentHit,
      Option.bind_some,Option.map_some]
  refine ⟨?_,standalone_valid_header_selfcore_context_intern_owned_preservation _ _ state owned expected parentExists,
    standalone_valid_header_selfcore_context_intern_unique_ids _ _ state owned unique⟩
  cases found : state.ids.lookup (.child parent qgt t) with
  | some id =>
    have recovered := (standalone_valid_header_selfcore_context_owned_hit_recovers_payload state owned (.child parent qgt t) id found).2
    rw [expected] at recovered
    simpa only [standaloneValidHeaderSelfcoreContextChildQuery,
      standalone_valid_header_selfcore_context_intern_hit_before_allocation _ _ state id found] using recovered
  | none =>
    simp [standaloneValidHeaderSelfcoreContextChildQuery,standaloneValidHeaderSelfcoreContextIntern,found]

theorem standalone_valid_header_selfcore_context_intern_returned_key_lookup
    (key : StandaloneValidHeaderSelfcoreContextKey) (row : StandaloneValidHeaderSelfcoreContextRow)
    (state : StandaloneValidHeaderSelfcoreContextState) :
    (standaloneValidHeaderSelfcoreContextIntern key row state).2.ids.lookup key=
      some (standaloneValidHeaderSelfcoreContextIntern key row state).1 := by
  cases found : state.ids.lookup key with
  | some id => simp only [standaloneValidHeaderSelfcoreContextIntern,found]
  | none => simp [standaloneValidHeaderSelfcoreContextIntern,found]

theorem standalone_valid_header_selfcore_context_actual_child_parent_id_descends
    (state : StandaloneValidHeaderSelfcoreContextState) (owned : StandaloneValidHeaderSelfcoreContextOwned state)
    (parentKey : StandaloneValidHeaderSelfcoreContextKey) (parent : Nat)
    (parentHit : state.ids.lookup parentKey=some parent)
    (z : Nat) (qgt : List Nat) (t base : Nat) (previous : Option (List Nat)) :
    parent<(standaloneValidHeaderSelfcoreContextChildQuery z parent qgt t base previous state).1 := by
  cases found : state.ids.lookup (.child parent qgt t) with
  | some id =>
    have entry := owned.2 (.child parent qgt t,id) (portPrivate_StandaloneValidHeaderSelfcoreContextUnique_lookupMember state.ids _ id found)
    simpa only [standaloneValidHeaderSelfcoreContextChildQuery,
      standalone_valid_header_selfcore_context_intern_hit_before_allocation _ _ state id found] using entry.2.2
  | none =>
    exact standalone_valid_header_selfcore_context_child_allocated_parent_id_descends z parent qgt t base previous state
      (standalone_valid_header_selfcore_context_owned_hit_recovers_payload state owned parentKey parent parentHit).1 found

end ReducibleFlow.Formal

