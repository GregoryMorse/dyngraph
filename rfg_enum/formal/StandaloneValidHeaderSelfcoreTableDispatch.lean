module
public import StandaloneValidHeaderSelfcoreAlphabetCache

@[expose] public section

/-! Actual five-kind closed selfcore alphabet: exact producer dispatch and
literal closed/kind/size memo, with proved native counts and cache models. -/
namespace ReducibleFlow.Formal
open Classical

theorem standalone_valid_header_selfcore_Is_zero_actual_no_writes {Other : Type}
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    standaloneValidHeaderFMMIsBranchesQuery 0 table cache=(table,cache) := by
  simp [standaloneValidHeaderFMMIsBranchesQuery,flatMarkedShapes,flatMarkedShapeTails,
    standaloneValidHeaderFMMIsShapesQuery,standaloneValidHeaderFMMIsShapeQuery,
    standaloneValidHeaderFMMIsCoreShapeQuery,standaloneValidHeaderFMMIsLastShapeQuery]

theorem standalone_valid_header_selfcore_Is_ALL_sizes_complete_SM_models {Other : Type} (s : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMIsBranchesQuery s [] cache).2 := by
  cases s with
  | zero => rw [standalone_valid_header_selfcore_Is_zero_actual_no_writes]; exact valid
  | succ s =>
    let vertices := finListing (s+1+2)
    let h : Fin (s+1+2) := ⟨0,by omega⟩
    let x : Fin (s+1+2) := ⟨1,by omega⟩
    let r : Fin (s+1+2) := ⟨2,by omega⟩
    exact (standalone_valid_header_fmm_Is_WHOLE_original_graph_native_models (s+1) vertices
      (fin_listing_length _) h x r
      (by intro same; have := congrArg Fin.val same; dsimp [h,x] at this; omega)
      (by intro same; have := congrArg Fin.val same; dsimp [h,r] at this; omega)
      (by intro same; have := congrArg Fin.val same; dsimp [x,r] at this; omega)
      [] cache valid (fun _ => 0)).2

abbrev StandaloneValidHeaderSelfcoreAlphabetValue :=
  Sum (FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (Sum (FiniteWeightedTable Nat) Int)
abbrev StandaloneValidHeaderSelfcoreAlphabetState :=
  List (StandaloneValidHeaderSelfcoreTableKey × StandaloneValidHeaderSelfcoreAlphabetValue)

def StandaloneValidHeaderSelfcoreIsTableModels (s : Nat) (table : FiniteWeightedTable Nat) : Prop :=
  (table.map Prod.fst).Nodup ∧ ∀ (V : Type) (vertices : FiniteListing V), vertices.elements.length=s+2 →
    ∀ (h x r : V), x≠h → h≠r → x≠r → ∀ q,
    (table.lookup q).getD 0=(selectionSize (flatMarkedWholeIsGraphListing vertices h x r).elements
      (fun graph => graphInDegree vertices graph.val.val.val r=q) : Int)

def StandaloneValidHeaderSelfcoreAlphabetValueModels (kind : String) (s : Nat)
    (value : StandaloneValidHeaderSelfcoreAlphabetValue) : Prop :=
  if kind="A" then ∃ table, value=Sum.inr (Sum.inl table) ∧
    (table.map Prod.fst).Nodup ∧ ∀ j, (table.lookup j).getD 0=(flatMarkedWholeDegreeShapeNative (s+2) j : Int)
  else if kind="M" then ∃ table, value=Sum.inl table ∧ StandaloneValidHeaderSelfcoreMTableModels s table
  else if kind="Is" then ∃ table, value=Sum.inr (Sum.inl table) ∧ StandaloneValidHeaderSelfcoreIsTableModels s table
  else if kind="FS" then value=Sum.inr (Sum.inr (FlatStrongNumber (s+1) : Int))
  else if kind="FL" then value=Sum.inr (Sum.inr (flatMarkedWholeShapeNative s : Int))
  else False

def standaloneValidHeaderSelfcoreAlphabetBody {Other : Type} (kind : String) (s : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    Option (StandaloneValidHeaderSelfcoreAlphabetValue × StandaloneValidHeaderFMMSMSharedCache Other) :=
  if kind="A" then let result := standaloneValidHeaderFMMASharedQuery s cache
    some (Sum.inr (Sum.inl result.1),result.2)
  else if kind="M" then let result := standaloneValidHeaderFMMMQuery s cache
    some (Sum.inl result.1,result.2)
  else if kind="Is" then let result := standaloneValidHeaderFMMIsBranchesQuery s [] cache
    some (Sum.inr (Sum.inl result.1),result.2)
  else if kind="FS" then let result := standaloneValidHeaderSelfcoreFSSharedQuery s cache
    some (Sum.inr (Sum.inr result.1),result.2)
  else if kind="FL" then let result := standaloneValidHeaderFMMSharedMarkedQuery s cache
    some (Sum.inr (Sum.inr (result.1 : Int)),result.2)
  else none

theorem standalone_valid_header_selfcore_alphabet_actual_five_body_count_cache_models
    {Other : Type} (kind : String) (s : Nat) (known : kind ∈ ["A","M","Is","FS","FL"])
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    ∃ value updated, standaloneValidHeaderSelfcoreAlphabetBody kind s cache=some (value,updated) ∧
      StandaloneValidHeaderSelfcoreAlphabetValueModels kind s value ∧ StandaloneValidHeaderFMMSMCacheModels updated := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl
  · refine ⟨_,_,rfl,?_,standalone_valid_header_selfcore_A_complete_SM_models s cache valid⟩
    simp only [StandaloneValidHeaderSelfcoreAlphabetValueModels,ite_true]
    refine ⟨_,rfl,?_,?_⟩
    · exact standalone_valid_header_fmm_A_rows_query_unique (s+2) (flatMarkedShapes (s+2)) [] List.nodup_nil
        (standaloneValidHeaderFMMSharedProject cache)
    · intro j
      exact (standalone_valid_header_fmm_A_shared_models s j cache valid.1.1).1
  · have memo := standalone_valid_header_selfcore_M_actual_memo_WHOLE_count_cache_models
      (Other := Sum (FiniteWeightedTable Nat) Int) s [] cache
      standalone_valid_header_selfcore_M_cold_state_models valid
    obtain ⟨table,typed,counted,stateValid,cacheValid⟩ := memo
    rw [standalone_valid_header_selfcore_M_actual_miss_compute_then_store s [] cache rfl] at cacheValid
    refine ⟨_,_,rfl,?_,cacheValid⟩
    simp only [StandaloneValidHeaderSelfcoreAlphabetValueModels,show ("M":String)≠"A" from by decide,ite_false,ite_true]
    exact ⟨_,rfl,standalone_valid_header_selfcore_M_actual_body_table_models s cache valid⟩
  · refine ⟨_,_,rfl,?_,standalone_valid_header_selfcore_Is_ALL_sizes_complete_SM_models s cache valid⟩
    simp only [StandaloneValidHeaderSelfcoreAlphabetValueModels,show ("Is":String)≠"A" from by decide,
      show ("Is":String)≠"M" from by decide,ite_false,ite_true]
    refine ⟨_,rfl,standalone_valid_header_fmm_Is_shapes_unique (s+2) (flatMarkedShapes (s+2)) [] cache List.nodup_nil,?_⟩
    intro V vertices size h x r hx hr xr q
    have actual := standalone_valid_header_fmm_Is_WHOLE_original_ALL_q_native_default0_getters
      s vertices size h x r hx hr xr [] List.nodup_nil cache valid q
    simpa only [List.lookup_nil,Option.getD_none,Int.zero_add] using actual
  · have actual := standalone_valid_header_selfcore_FS_WHOLE_count_and_SM_models s cache valid
    refine ⟨_,_,rfl,?_,actual.2⟩
    simp only [StandaloneValidHeaderSelfcoreAlphabetValueModels,show ("FS":String)≠"A" from by decide,
      show ("FS":String)≠"M" from by decide,show ("FS":String)≠"Is" from by decide,ite_false,ite_true]
    exact congrArg (fun n : Int => (Sum.inr (Sum.inr n) : StandaloneValidHeaderSelfcoreAlphabetValue)) actual.1
  · have actual := standalone_valid_header_fmm_shared_marked_models s cache valid.1.1
    refine ⟨_,_,rfl,?_,standalone_valid_header_selfcore_FL_complete_SM_models s cache valid⟩
    simp only [StandaloneValidHeaderSelfcoreAlphabetValueModels,show ("FL":String)≠"A" from by decide,
      show ("FL":String)≠"M" from by decide,show ("FL":String)≠"Is" from by decide,
      show ("FL":String)≠"FS" from by decide,ite_false,ite_true]
    exact congrArg (fun n : Nat => (Sum.inr (Sum.inr (n : Int)) : StandaloneValidHeaderSelfcoreAlphabetValue)) actual.1

def StandaloneValidHeaderSelfcoreAlphabetStateModels
    (state : StandaloneValidHeaderSelfcoreAlphabetState) : Prop :=
  ∀ kind s value, kind ∈ ["A","M","Is","FS","FL"] → state.lookup ("closed",kind,s)=some value →
    StandaloneValidHeaderSelfcoreAlphabetValueModels kind s value

def standaloneValidHeaderSelfcoreAlphabetStore (kind : String) (s : Nat)
    (value : StandaloneValidHeaderSelfcoreAlphabetValue) (state : StandaloneValidHeaderSelfcoreAlphabetState) :
    StandaloneValidHeaderSelfcoreAlphabetState :=
  (("closed",kind,s),value)::state.filter (fun entry => entry.1 != ("closed",kind,s))

def standaloneValidHeaderSelfcoreTableQuery {Other : Type} (kind : String) (s : Nat)
    (state : StandaloneValidHeaderSelfcoreAlphabetState) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    Option (StandaloneValidHeaderSelfcoreAlphabetValue × StandaloneValidHeaderSelfcoreAlphabetState ×
      StandaloneValidHeaderFMMSMSharedCache Other) :=
  match state.lookup ("closed",kind,s) with
  | some value => some (value,state,cache)
  | none => (standaloneValidHeaderSelfcoreAlphabetBody kind s cache).map (fun computed =>
      (computed.1,standaloneValidHeaderSelfcoreAlphabetStore kind s computed.1 state,computed.2))

theorem standalone_valid_header_selfcore_alphabet_store_foreign_lookup
    (kind : String) (s : Nat) (value : StandaloneValidHeaderSelfcoreAlphabetValue)
    (state : StandaloneValidHeaderSelfcoreAlphabetState) (key : StandaloneValidHeaderSelfcoreTableKey)
    (different : key≠("closed",kind,s)) :
    (standaloneValidHeaderSelfcoreAlphabetStore kind s value state).lookup key=state.lookup key := by
  have filtered : (state.filter (fun entry => entry.1 != ("closed",kind,s))).lookup key=state.lookup key := by
    induction state with
    | nil => rfl
    | cons entry rest ih =>
      rcases entry with ⟨entryKey,payload⟩
      by_cases removed : entryKey=("closed",kind,s)
      · simp [removed,List.lookup_cons,beq_eq_false_iff_ne.mpr different,ih]
      · simp [removed,List.lookup_cons,ih]
  simp [standaloneValidHeaderSelfcoreAlphabetStore,List.lookup_cons,beq_eq_false_iff_ne.mpr different,filtered]

theorem standalone_valid_header_selfcore_alphabet_store_models
    (kind : String) (s : Nat) (value : StandaloneValidHeaderSelfcoreAlphabetValue)
    (state : StandaloneValidHeaderSelfcoreAlphabetState) (valid : StandaloneValidHeaderSelfcoreAlphabetStateModels state)
    (counted : StandaloneValidHeaderSelfcoreAlphabetValueModels kind s value) :
    StandaloneValidHeaderSelfcoreAlphabetStateModels (standaloneValidHeaderSelfcoreAlphabetStore kind s value state) := by
  intro other n payload known found
  by_cases same : ("closed",other,n)=("closed",kind,s)
  · have sameKind := congrArg (fun k : StandaloneValidHeaderSelfcoreTableKey => k.2.1) same
    have sameN := congrArg (fun k : StandaloneValidHeaderSelfcoreTableKey => k.2.2) same
    change other=kind at sameKind
    change n=s at sameN
    subst other
    subst n
    have current : (standaloneValidHeaderSelfcoreAlphabetStore kind s value state).lookup ("closed",kind,s)=some value := by
      simp [standaloneValidHeaderSelfcoreAlphabetStore]
    rw [current] at found
    cases found
    exact counted
  · rw [standalone_valid_header_selfcore_alphabet_store_foreign_lookup kind s value state _ same] at found
    exact valid other n payload known found

theorem standalone_valid_header_selfcore_five_kind_actual_hit_before_dispatch
    {Other : Type} (kind : String) (s : Nat) (state : StandaloneValidHeaderSelfcoreAlphabetState)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (value : StandaloneValidHeaderSelfcoreAlphabetValue)
    (hit : state.lookup ("closed",kind,s)=some value) :
    standaloneValidHeaderSelfcoreTableQuery kind s state cache=some (value,state,cache) := by
  simp only [standaloneValidHeaderSelfcoreTableQuery,hit]

theorem standalone_valid_header_selfcore_five_kind_actual_memo_count_cache_models
    {Other : Type} (kind : String) (s : Nat) (known : kind ∈ ["A","M","Is","FS","FL"])
    (state : StandaloneValidHeaderSelfcoreAlphabetState) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (validState : StandaloneValidHeaderSelfcoreAlphabetStateModels state)
    (validCache : StandaloneValidHeaderFMMSMCacheModels cache) :
    ∃ value updatedState updatedCache,
      standaloneValidHeaderSelfcoreTableQuery kind s state cache=some (value,updatedState,updatedCache) ∧
      StandaloneValidHeaderSelfcoreAlphabetValueModels kind s value ∧
      StandaloneValidHeaderSelfcoreAlphabetStateModels updatedState ∧
      StandaloneValidHeaderFMMSMCacheModels updatedCache := by
  cases found : state.lookup ("closed",kind,s) with
  | some value =>
    exact ⟨value,state,cache,standalone_valid_header_selfcore_five_kind_actual_hit_before_dispatch
      kind s state cache value found,validState kind s value known found,validState,validCache⟩
  | none =>
    obtain ⟨value,updated,body,counted,cacheValid⟩ :=
      standalone_valid_header_selfcore_alphabet_actual_five_body_count_cache_models kind s known cache validCache
    refine ⟨value,standaloneValidHeaderSelfcoreAlphabetStore kind s value state,updated,?_,counted,
      standalone_valid_header_selfcore_alphabet_store_models kind s value state validState counted,cacheValid⟩
    simp only [standaloneValidHeaderSelfcoreTableQuery,found,body,Option.map_some]

theorem standalone_valid_header_selfcore_alphabet_empty_state_models :
    StandaloneValidHeaderSelfcoreAlphabetStateModels [] := by
  intro kind s value known impossible
  simp only [List.lookup_nil] at impossible
  cases impossible

theorem standalone_valid_header_selfcore_five_kind_actual_cold_count_cache_models
    {Other : Type} (kind : String) (s : Nat) (known : kind ∈ ["A","M","Is","FS","FL"]) :
    ∃ value updatedState updatedCache,
      standaloneValidHeaderSelfcoreTableQuery kind s [] ([] : StandaloneValidHeaderFMMSMSharedCache Other)=
        some (value,updatedState,updatedCache) ∧
      StandaloneValidHeaderSelfcoreAlphabetValueModels kind s value ∧
      StandaloneValidHeaderSelfcoreAlphabetStateModels updatedState ∧
      StandaloneValidHeaderFMMSMCacheModels updatedCache :=
  standalone_valid_header_selfcore_five_kind_actual_memo_count_cache_models kind s known [] []
    standalone_valid_header_selfcore_alphabet_empty_state_models standalone_valid_header_fmm_sm3_memo_cold_models

theorem standalone_valid_header_selfcore_five_kind_actual_memo_foreign_lookup
    {Other : Type} (kind : String) (s : Nat) (state : StandaloneValidHeaderSelfcoreAlphabetState)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (result : StandaloneValidHeaderSelfcoreAlphabetValue × StandaloneValidHeaderSelfcoreAlphabetState ×
      StandaloneValidHeaderFMMSMSharedCache Other)
    (executed : standaloneValidHeaderSelfcoreTableQuery kind s state cache=some result)
    (key : StandaloneValidHeaderSelfcoreTableKey) (different : key≠("closed",kind,s)) :
    result.2.1.lookup key=state.lookup key := by
  cases found : state.lookup ("closed",kind,s) with
  | some value =>
    rw [standalone_valid_header_selfcore_five_kind_actual_hit_before_dispatch kind s state cache value found] at executed
    cases executed
    rfl
  | none =>
    cases body : standaloneValidHeaderSelfcoreAlphabetBody kind s cache with
    | none => simp only [standaloneValidHeaderSelfcoreTableQuery,found,body,Option.map_none] at executed; cases executed
    | some computed =>
      simp only [standaloneValidHeaderSelfcoreTableQuery,found,body,Option.map_some] at executed
      cases executed
      exact standalone_valid_header_selfcore_alphabet_store_foreign_lookup kind s computed.1 state key different

end ReducibleFlow.Formal

