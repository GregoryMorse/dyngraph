module
public import StandaloneValidHeaderSelfcoreCidValue

@[expose] public section

/-! Literal per-context code dictionary read/assignment. Cached values carry
actual prefix witnesses; a cache write preserves the interned metadata. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderSelfcoreCidCacheRead (state : StandaloneValidHeaderSelfcoreContextState) (cid code : Nat) : Option Int :=
  ((state.caches[cid]?).getD []).lookup code

def standaloneValidHeaderSelfcoreCidCodeAssign (table : FiniteWeightedTable Nat) (code : Nat) (value : Int) :=
  (code,value)::table.filter (fun entry => entry.1 != code)

def standaloneValidHeaderSelfcoreCidCacheStore (state : StandaloneValidHeaderSelfcoreContextState)
    (cid code : Nat) (value : Int) : StandaloneValidHeaderSelfcoreContextState :=
  ⟨state.ids,state.contexts,state.caches.set cid
    (standaloneValidHeaderSelfcoreCidCodeAssign ((state.caches[cid]?).getD []) code value)⟩

def StandaloneValidHeaderSelfcoreCidCacheModels (state : StandaloneValidHeaderSelfcoreContextState) : Prop :=
  ∀ cid code value, standaloneValidHeaderSelfcoreCidCacheRead state cid code=some value →
    ∃ base frames, StandaloneValidHeaderSelfcoreContextPrefix state base frames cid ∧
      value=standaloneValidHeaderSelfcorePackedReverse base frames.reverse code

theorem standalone_valid_header_selfcore_prefix_metadata_transport
    (first second : StandaloneValidHeaderSelfcoreContextState) (ids : second.ids=first.ids)
    (contexts : second.contexts=first.contexts) (base : Nat) (frames : List (List Nat × Nat)) (cid : Nat)
    (represented : StandaloneValidHeaderSelfcoreContextPrefix first base frames cid) :
    StandaloneValidHeaderSelfcoreContextPrefix second base frames cid := by
  induction represented with
  | root id hit read => exact .root id (ids ▸ hit) (contexts ▸ read)
  | child previous parent id qgt t prior hit read earlier ih =>
    exact .child previous parent id qgt t ih (ids ▸ hit) (contexts ▸ read) earlier

public theorem codeForeign (table : FiniteWeightedTable Nat) (code key : Nat) (value : Int) (different : key≠code) :
    (standaloneValidHeaderSelfcoreCidCodeAssign table code value).lookup key=table.lookup key := by
  have filtered : (table.filter (fun entry => entry.1 != code)).lookup key=table.lookup key := by
    induction table with
    | nil => rfl
    | cons entry rest ih =>
      rcases entry with ⟨entryCode,weight⟩
      by_cases removed : entryCode=code
      · simp [removed,List.lookup_cons,beq_eq_false_iff_ne.mpr different,ih]
      · simp [removed,List.lookup_cons,ih]
  simp [standaloneValidHeaderSelfcoreCidCodeAssign,List.lookup_cons,beq_eq_false_iff_ne.mpr different,filtered]

theorem standalone_valid_header_selfcore_cid_cache_store_same_read
    (state : StandaloneValidHeaderSelfcoreContextState) (cid code : Nat) (value : Int) (inRange : cid<state.caches.length) :
    standaloneValidHeaderSelfcoreCidCacheRead (standaloneValidHeaderSelfcoreCidCacheStore state cid code value) cid code=some value := by
  simp [standaloneValidHeaderSelfcoreCidCacheRead,standaloneValidHeaderSelfcoreCidCacheStore,
    inRange,standaloneValidHeaderSelfcoreCidCodeAssign]

theorem standalone_valid_header_selfcore_cid_cache_store_foreign_read
    (state : StandaloneValidHeaderSelfcoreContextState) (cid code : Nat) (value : Int) (other key : Nat)
    (different : other≠cid ∨ key≠code) :
    standaloneValidHeaderSelfcoreCidCacheRead (standaloneValidHeaderSelfcoreCidCacheStore state cid code value) other key=
      standaloneValidHeaderSelfcoreCidCacheRead state other key := by
  by_cases same : other=cid
  · subst other
    have away : key≠code := different.elim (fun impossible => False.elim (impossible rfl)) id
    by_cases inRange : cid<state.caches.length
    · simp only [standaloneValidHeaderSelfcoreCidCacheRead,standaloneValidHeaderSelfcoreCidCacheStore,
        List.getElem?_set,ite_true,ite_eq_left inRange,Option.getD_some]
      exact codeForeign _ code key value away
    · simp [standaloneValidHeaderSelfcoreCidCacheRead,standaloneValidHeaderSelfcoreCidCacheStore,inRange]
  · simp only [standaloneValidHeaderSelfcoreCidCacheRead,standaloneValidHeaderSelfcoreCidCacheStore,
      List.getElem?_set,ite_eq_right (Ne.symm same)]

theorem standalone_valid_header_selfcore_cid_cache_store_context_invariants
    (state : StandaloneValidHeaderSelfcoreContextState) (cid code : Nat) (value : Int)
    (owned : StandaloneValidHeaderSelfcoreContextOwned state) (unique : StandaloneValidHeaderSelfcoreContextUniqueIds state) :
    StandaloneValidHeaderSelfcoreContextOwned (standaloneValidHeaderSelfcoreCidCacheStore state cid code value) ∧
      StandaloneValidHeaderSelfcoreContextUniqueIds (standaloneValidHeaderSelfcoreCidCacheStore state cid code value) := by
  refine ⟨⟨?_,owned.2⟩,unique⟩
  simp only [standaloneValidHeaderSelfcoreCidCacheStore,List.length_set,owned.1]

theorem standalone_valid_header_selfcore_cid_cache_hit_packed_value
    (state : StandaloneValidHeaderSelfcoreContextState) (valid : StandaloneValidHeaderSelfcoreCidCacheModels state)
    (unique : StandaloneValidHeaderSelfcoreContextUniqueIds state) (base : Nat) (frames : List (List Nat × Nat)) (cid code : Nat)
    (represented : StandaloneValidHeaderSelfcoreContextPrefix state base frames cid) (value : Int)
    (hit : standaloneValidHeaderSelfcoreCidCacheRead state cid code=some value) :
    value=standaloneValidHeaderSelfcorePackedReverse base frames.reverse code := by
  obtain ⟨otherBase,otherFrames,other,correct⟩ := valid cid code value hit
  have recovered := standalone_valid_header_selfcore_context_prefix_extraction_unique state unique base frames cid represented otherBase otherFrames other
  rw [← recovered.1,← recovered.2] at correct
  exact correct

theorem standalone_valid_header_selfcore_cid_cache_store_models
    (state : StandaloneValidHeaderSelfcoreContextState) (owned : StandaloneValidHeaderSelfcoreContextOwned state)
    (valid : StandaloneValidHeaderSelfcoreCidCacheModels state) (base : Nat) (frames : List (List Nat × Nat))
    (cid code : Nat) (represented : StandaloneValidHeaderSelfcoreContextPrefix state base frames cid)
    (value : Int) (correct : value=standaloneValidHeaderSelfcorePackedReverse base frames.reverse code) :
    StandaloneValidHeaderSelfcoreCidCacheModels (standaloneValidHeaderSelfcoreCidCacheStore state cid code value) := by
  obtain ⟨owner,row,ownerHit,read,depth,baseEq,history⟩ :=
    standalone_valid_header_selfcore_context_prefix_leaf_payload state base frames cid represented
  have slot : cid<state.caches.length := by
    rw [owned.1]
    exact (standalone_valid_header_selfcore_context_owned_hit_recovers_payload state owned owner cid ownerHit).1
  intro other key result hit
  by_cases same : other=cid ∧ key=code
  · obtain ⟨sameCid,sameCode⟩ := same
    subst other
    subst key
    rw [standalone_valid_header_selfcore_cid_cache_store_same_read state cid code value slot] at hit
    cases hit
    exact ⟨base,frames,standalone_valid_header_selfcore_prefix_metadata_transport state (standaloneValidHeaderSelfcoreCidCacheStore state cid code value) rfl rfl base frames cid represented,correct⟩
  · have foreign : other≠cid ∨ key≠code := by
      by_cases first : other=cid
      · exact Or.inr (fun second => same ⟨first,second⟩)
      · exact Or.inl first
    rw [standalone_valid_header_selfcore_cid_cache_store_foreign_read state cid code value other key foreign] at hit
    obtain ⟨oldBase,oldFrames,old,oldValue⟩ := valid other key result hit
    exact ⟨oldBase,oldFrames,standalone_valid_header_selfcore_prefix_metadata_transport state (standaloneValidHeaderSelfcoreCidCacheStore state cid code value) rfl rfl oldBase oldFrames other old,oldValue⟩

theorem standalone_valid_header_selfcore_all_empty_context_caches_models
    (state : StandaloneValidHeaderSelfcoreContextState) (empty : ∀ table∈state.caches, table=[]) :
    StandaloneValidHeaderSelfcoreCidCacheModels state := by
  intro cid code value hit
  cases found : state.caches[cid]? with
  | none => simp [standaloneValidHeaderSelfcoreCidCacheRead,found] at hit
  | some table =>
    obtain ⟨bound,equal⟩ := List.getElem?_eq_some_iff.mp found
    have member : table∈state.caches := equal ▸ List.getElem_mem bound
    have zero := empty table member
    simp [standaloneValidHeaderSelfcoreCidCacheRead,found,zero] at hit

theorem standalone_valid_header_selfcore_cold_context_caches_models :
    StandaloneValidHeaderSelfcoreCidCacheModels ⟨[],[],[]⟩ :=
  standalone_valid_header_selfcore_all_empty_context_caches_models _ (fun table impossible => by cases impossible)

public theorem internEmpty (key : StandaloneValidHeaderSelfcoreContextKey) (row : StandaloneValidHeaderSelfcoreContextRow)
    (state : StandaloneValidHeaderSelfcoreContextState) (empty : ∀ table∈state.caches,table=[]) :
    ∀ table∈(standaloneValidHeaderSelfcoreContextIntern key row state).2.caches,table=[] := by
  unfold standaloneValidHeaderSelfcoreContextIntern
  split
  · exact empty
  · intro table member
    rcases List.mem_append.mp member with old | fresh
    · exact empty table old
    · exact List.mem_singleton.mp fresh

public theorem walkEmpty (rows : List (List Nat × Nat)) (z : Nat) (previous : Option (List Nat)) (parent base : Nat)
    (state : StandaloneValidHeaderSelfcoreContextState) (empty : ∀ table∈state.caches,table=[]) :
    ∀ table∈(standaloneValidHeaderSelfcoreContextWalk rows z previous parent base state).2.caches,table=[] := by
  induction rows generalizing z previous parent state with
  | nil => exact empty
  | cons entry rest ih => exact ih (z+1) (some entry.1) _ _ (internEmpty _ _ state empty)

theorem standalone_valid_header_selfcore_actual_cold_context_query_cache_models
    (qgts : List (List Nat)) (degrees : List Nat) (base : Nat) :
    StandaloneValidHeaderSelfcoreCidCacheModels
      (standaloneValidHeaderSelfcoreContextQuery qgts degrees base ⟨[],[],[]⟩).2 := by
  apply standalone_valid_header_selfcore_all_empty_context_caches_models
  exact walkEmpty (qgts.zip degrees) 0 none _ base _
    (internEmpty (.root base) (standaloneValidHeaderSelfcoreContextRootRow base) _
      (fun table impossible => by cases impossible))

end ReducibleFlow.Formal

