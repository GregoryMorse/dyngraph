module
public import StandaloneValidHeaderSelfcoreContextUnique

@[expose] public section

/-! Whole context frames links in the actual interned arrays. Each link
retains its literal key, payload and strictly earlier parent ID. -/
namespace ReducibleFlow.Formal

inductive StandaloneValidHeaderSelfcoreContextPrefix (state : StandaloneValidHeaderSelfcoreContextState) (base : Nat) :
    List (List Nat × Nat) → Nat → Prop where
  | root (id : Nat) (hit : state.ids.lookup (.root base)=some id)
      (read : state.contexts[id]?=some (standaloneValidHeaderSelfcoreContextRootRow base)) :
      StandaloneValidHeaderSelfcoreContextPrefix state base [] id
  | child (frames : List (List Nat × Nat)) (parent id : Nat) (qgt : List Nat) (t : Nat)
      (previous : StandaloneValidHeaderSelfcoreContextPrefix state base frames parent)
      (hit : state.ids.lookup (.child parent qgt t)=some id)
      (read : state.contexts[id]?=some (standaloneValidHeaderSelfcoreContextChildRow frames.length parent qgt t base
        (frames.getLast?.map Prod.fst))) (earlier : parent<id) :
      StandaloneValidHeaderSelfcoreContextPrefix state base (frames++[(qgt,t)]) id

public theorem foreignLookup (key other : StandaloneValidHeaderSelfcoreContextKey)
    (row : StandaloneValidHeaderSelfcoreContextRow) (state : StandaloneValidHeaderSelfcoreContextState)
    (different : other≠key) :
    (standaloneValidHeaderSelfcoreContextIntern key row state).2.ids.lookup other=state.ids.lookup other := by
  cases found : state.ids.lookup key with
  | some id => simp only [standaloneValidHeaderSelfcoreContextIntern,found]
  | none => simp [standaloneValidHeaderSelfcoreContextIntern,found,List.lookup_cons,beq_eq_false_iff_ne.mpr different]

theorem standalone_valid_header_selfcore_context_prefix_leaf_payload
    (state : StandaloneValidHeaderSelfcoreContextState) (base : Nat) (frames : List (List Nat × Nat)) (id : Nat)
    (represented : StandaloneValidHeaderSelfcoreContextPrefix state base frames id) :
    ∃ key row, state.ids.lookup key=some id ∧ state.contexts[id]?=some row ∧
      row.depth=frames.length ∧ row.base=base ∧
      standaloneValidHeaderSelfcoreContextOwnerQgt key=frames.getLast?.map Prod.fst := by
  cases represented with
  | root id hit read => exact ⟨_,_,hit,read,rfl,rfl,rfl⟩
  | child previous parent id qgt t prior hit read earlier =>
    refine ⟨_,_,hit,read,?_,rfl,?_⟩
    · simp only [standaloneValidHeaderSelfcoreContextChildRow,List.length_append,List.length_singleton]
    · simp [standaloneValidHeaderSelfcoreContextOwnerQgt]

theorem standalone_valid_header_selfcore_context_child_preserves_earlier_prefix
    (state : StandaloneValidHeaderSelfcoreContextState) (owned : StandaloneValidHeaderSelfcoreContextOwned state)
    (base : Nat) (frames : List (List Nat × Nat)) (id boundary : Nat)
    (represented : StandaloneValidHeaderSelfcoreContextPrefix state base frames id) (before : id≤boundary)
    (qgt : List Nat) (t : Nat) (row : StandaloneValidHeaderSelfcoreContextRow) :
    StandaloneValidHeaderSelfcoreContextPrefix
      (standaloneValidHeaderSelfcoreContextIntern (.child boundary qgt t) row state).2 base frames id := by
  induction represented with
  | root id hit read =>
    have small := (standalone_valid_header_selfcore_context_owned_hit_recovers_payload state owned (.root base) id hit).1
    refine .root id ?_ ?_
    · rw [foreignLookup _ _ row state (by intro same; cases same)]
      exact hit
    · rw [standalone_valid_header_selfcore_context_intern_old_contexts_preserved _ row state id small]
      exact read
  | child previous parent id oldQgt oldT prior hit read earlier ih =>
    have different : StandaloneValidHeaderSelfcoreContextKey.child parent oldQgt oldT≠.child boundary qgt t := by
      intro same
      have equal := StandaloneValidHeaderSelfcoreContextKey.child.inj same
      omega
    have small := (standalone_valid_header_selfcore_context_owned_hit_recovers_payload state owned (.child parent oldQgt oldT) id hit).1
    refine .child previous parent id oldQgt oldT (ih (by omega)) ?_ ?_ earlier
    · rw [foreignLookup _ _ row state different]
      exact hit
    · rw [standalone_valid_header_selfcore_context_intern_old_contexts_preserved _ row state id small]
      exact read

theorem standalone_valid_header_selfcore_context_WHOLE_walk_prefix_recovery
    (rows frames : List (List Nat × Nat)) (base parent : Nat)
    (state : StandaloneValidHeaderSelfcoreContextState) (owned : StandaloneValidHeaderSelfcoreContextOwned state)
    (unique : StandaloneValidHeaderSelfcoreContextUniqueIds state)
    (represented : StandaloneValidHeaderSelfcoreContextPrefix state base frames parent) :
    let result := standaloneValidHeaderSelfcoreContextWalk rows frames.length (frames.getLast?.map Prod.fst) parent base state
    StandaloneValidHeaderSelfcoreContextPrefix result.2 base (frames++rows) result.1 ∧
      StandaloneValidHeaderSelfcoreContextOwned result.2 ∧ StandaloneValidHeaderSelfcoreContextUniqueIds result.2 := by
  induction rows generalizing frames parent state with
  | nil => simpa only [standaloneValidHeaderSelfcoreContextWalk,List.append_nil] using ⟨represented,owned,unique⟩
  | cons entry rest ih =>
    obtain ⟨parentKey,parentRow,parentHit,parentRead,depth,baseEq,ownerEq⟩ :=
      standalone_valid_header_selfcore_context_prefix_leaf_payload state base frames parent represented
    let current := standaloneValidHeaderSelfcoreContextChildQuery frames.length parent entry.1 entry.2 base
      (frames.getLast?.map Prod.fst) state
    have recovered := standalone_valid_header_selfcore_context_actual_child_recovers_parent_payload state owned unique
      parentKey parent parentHit parentRow parentRead entry.1 entry.2
    rw [depth,baseEq,ownerEq] at recovered
    have earlier := standalone_valid_header_selfcore_context_actual_child_parent_id_descends state owned parentKey parent parentHit
      frames.length entry.1 entry.2 base (frames.getLast?.map Prod.fst)
    have prior : StandaloneValidHeaderSelfcoreContextPrefix current.2 base frames parent :=
      standalone_valid_header_selfcore_context_child_preserves_earlier_prefix state owned base frames parent parent represented
        (Nat.le_refl _) entry.1 entry.2 _
    have currentPrefix : StandaloneValidHeaderSelfcoreContextPrefix current.2 base (frames++[entry]) current.1 :=
      .child frames parent current.1 entry.1 entry.2 prior
        (standalone_valid_header_selfcore_context_intern_returned_key_lookup _ _ state) recovered.1 earlier
    have later := ih (frames++[entry]) current.1 current.2 recovered.2.1 recovered.2.2 currentPrefix
    have latest : ((frames++[entry]).getLast?).map Prod.fst=some entry.1 := by simp
    simp only [List.length_append,List.length_singleton,latest,List.append_assoc,List.singleton_append] at later
    exact later

theorem standalone_valid_header_selfcore_context_WHOLE_query_prefix_recovery
    (qgts : List (List Nat)) (degrees : List Nat) (base : Nat)
    (state : StandaloneValidHeaderSelfcoreContextState) (owned : StandaloneValidHeaderSelfcoreContextOwned state)
    (unique : StandaloneValidHeaderSelfcoreContextUniqueIds state) :
    let result := standaloneValidHeaderSelfcoreContextQuery qgts degrees base state
    StandaloneValidHeaderSelfcoreContextPrefix result.2 base (qgts.zip degrees) result.1 ∧
      StandaloneValidHeaderSelfcoreContextOwned result.2 ∧ StandaloneValidHeaderSelfcoreContextUniqueIds result.2 := by
  let root := standaloneValidHeaderSelfcoreContextRootQuery base state
  have rootModel := standalone_valid_header_selfcore_context_root_actual_query_recovers_row base state owned
  have rootUnique := standalone_valid_header_selfcore_context_intern_unique_ids (.root base)
    (standaloneValidHeaderSelfcoreContextRootRow base) state owned unique
  have represented : StandaloneValidHeaderSelfcoreContextPrefix root.2 base [] root.1 :=
    .root root.1 (standalone_valid_header_selfcore_context_intern_returned_key_lookup _ _ state) rootModel.1
  exact standalone_valid_header_selfcore_context_WHOLE_walk_prefix_recovery (qgts.zip degrees) [] base root.1 root.2
    rootModel.2 rootUnique represented

theorem standalone_valid_header_selfcore_context_WHOLE_cold_query_prefix_recovery
    (qgts : List (List Nat)) (degrees : List Nat) (base : Nat) :
    let result := standaloneValidHeaderSelfcoreContextQuery qgts degrees base ⟨[],[],[]⟩
    StandaloneValidHeaderSelfcoreContextPrefix result.2 base (qgts.zip degrees) result.1 ∧
      StandaloneValidHeaderSelfcoreContextOwned result.2 ∧ StandaloneValidHeaderSelfcoreContextUniqueIds result.2 :=
  standalone_valid_header_selfcore_context_WHOLE_query_prefix_recovery qgts degrees base _
    standalone_valid_header_selfcore_context_empty_owned standalone_valid_header_selfcore_context_empty_unique_ids

public theorem sameOwnerKeys (state : StandaloneValidHeaderSelfcoreContextState)
    (unique : StandaloneValidHeaderSelfcoreContextUniqueIds state)
    (first second : StandaloneValidHeaderSelfcoreContextKey) (id : Nat)
    (left : state.ids.lookup first=some id) (right : state.ids.lookup second=some id) : first=second := by
  have a := standalone_valid_header_selfcore_context_lookup_owner_key_exact state unique first id left
  have b := standalone_valid_header_selfcore_context_lookup_owner_key_exact state unique second id right
  exact Option.some.inj (a.symm.trans b)

theorem standalone_valid_header_selfcore_context_prefix_extraction_unique
    (state : StandaloneValidHeaderSelfcoreContextState) (unique : StandaloneValidHeaderSelfcoreContextUniqueIds state)
    (base : Nat) (frames : List (List Nat × Nat)) (id : Nat)
    (represented : StandaloneValidHeaderSelfcoreContextPrefix state base frames id)
    (otherBase : Nat) (otherFrames : List (List Nat × Nat))
    (other : StandaloneValidHeaderSelfcoreContextPrefix state otherBase otherFrames id) :
    base=otherBase ∧ frames=otherFrames := by
  induction represented generalizing otherBase otherFrames with
  | root id hit read =>
    cases other with
    | root otherId otherHit otherRead =>
      have keys := sameOwnerKeys state unique (.root base) (.root otherBase) id hit otherHit
      exact ⟨StandaloneValidHeaderSelfcoreContextKey.root.inj keys,rfl⟩
    | child previous parent otherId qgt t prior otherHit otherRead earlier =>
      have keys := sameOwnerKeys state unique (.root base) (.child parent qgt t) id hit otherHit
      cases keys
  | child previous parent id qgt t prior hit read earlier ih =>
    cases other with
    | root otherId otherHit otherRead =>
      have keys := sameOwnerKeys state unique (.child parent qgt t) (.root otherBase) id hit otherHit
      cases keys
    | child otherPrevious otherParent otherId otherQgt otherT otherPrior otherHit otherRead otherEarlier =>
      have keys := sameOwnerKeys state unique (.child parent qgt t) (.child otherParent otherQgt otherT) id hit otherHit
      obtain ⟨parentEq,qgtEq,tEq⟩ := StandaloneValidHeaderSelfcoreContextKey.child.inj keys
      subst otherParent
      subst otherQgt
      subst otherT
      have recovered := ih otherBase otherPrevious otherPrior
      exact ⟨recovered.1,congrArg (fun rows => rows++[(qgt,t)]) recovered.2⟩

end ReducibleFlow.Formal

