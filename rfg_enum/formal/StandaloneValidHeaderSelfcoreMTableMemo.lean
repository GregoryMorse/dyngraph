module
public import FlatMarkedMFullSourceConversion

@[expose] public section

/-! Actual _sc_table("M",s): hit before body, store the complete M result
under ("closed","M",s), with separate selfcore and FMM dictionaries. -/
namespace ReducibleFlow.Formal
open Classical

abbrev StandaloneValidHeaderSelfcoreTableKey := String × String × Nat
abbrev StandaloneValidHeaderSelfcoreMPayload (Other : Type) :=
  Sum (FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) Other
abbrev StandaloneValidHeaderSelfcoreMState (Other : Type) :=
  List (StandaloneValidHeaderSelfcoreTableKey × StandaloneValidHeaderSelfcoreMPayload Other)

def StandaloneValidHeaderSelfcoreMTableModels (s : Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) : Prop :=
  (table.map Prod.fst).Nodup ∧ ∀ (V : Type) (vertices : FiniteListing V), vertices.elements.length=s+3 →
    ∀ (h x r : V), x≠h → h≠r → x≠r → ∀ key,
    (table.lookup key).getD 0 =
      ((flatMarkedWholeIsGraphListing vertices h x r).elements.map
        (fun graph => if flatMarkedPhysicalMSourceKey vertices graph.val.val.val x r=key then (1:Int) else 0)).sum

def StandaloneValidHeaderSelfcoreMStateModels {Other : Type}
    (state : StandaloneValidHeaderSelfcoreMState Other) : Prop :=
  ∀ s payload, state.lookup ("closed","M",s)=some payload → ∃ table,
    payload=Sum.inl table ∧ StandaloneValidHeaderSelfcoreMTableModels s table

def standaloneValidHeaderSelfcoreMStore {Other : Type} (s : Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (state : StandaloneValidHeaderSelfcoreMState Other) : StandaloneValidHeaderSelfcoreMState Other :=
  (("closed","M",s),Sum.inl table)::state.filter (fun entry => entry.1 != ("closed","M",s))

def standaloneValidHeaderSelfcoreMTableQuery {Other CacheOther : Type} (s : Nat)
    (state : StandaloneValidHeaderSelfcoreMState Other)
    (cache : StandaloneValidHeaderFMMSMSharedCache CacheOther) :
    StandaloneValidHeaderSelfcoreMPayload Other × StandaloneValidHeaderSelfcoreMState Other ×
      StandaloneValidHeaderFMMSMSharedCache CacheOther :=
  match state.lookup ("closed","M",s) with
  | some payload => (payload,state,cache)
  | none => let computed := standaloneValidHeaderFMMMQuery s cache
            (Sum.inl computed.1,standaloneValidHeaderSelfcoreMStore s computed.1 state,computed.2)

theorem standalone_valid_header_selfcore_M_store_foreign_lookup {Other : Type} (s : Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (state : StandaloneValidHeaderSelfcoreMState Other) (key : StandaloneValidHeaderSelfcoreTableKey)
    (different : key≠("closed","M",s)) :
    (standaloneValidHeaderSelfcoreMStore s table state).lookup key=state.lookup key := by
  have filtered : (state.filter (fun entry => entry.1 != ("closed","M",s))).lookup key=state.lookup key := by
    induction state with
    | nil => rfl
    | cons entry rest ih =>
      rcases entry with ⟨entryKey,payload⟩
      by_cases removed : entryKey=("closed","M",s)
      · simp [removed,List.lookup_cons,beq_eq_false_iff_ne.mpr different,ih]
      · simp [removed,List.lookup_cons,ih]
  simp [standaloneValidHeaderSelfcoreMStore,List.lookup_cons,beq_eq_false_iff_ne.mpr different,filtered]

theorem standalone_valid_header_selfcore_M_store_models {Other : Type} (s : Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (state : StandaloneValidHeaderSelfcoreMState Other)
    (valid : StandaloneValidHeaderSelfcoreMStateModels state)
    (counted : StandaloneValidHeaderSelfcoreMTableModels s table) :
    StandaloneValidHeaderSelfcoreMStateModels (standaloneValidHeaderSelfcoreMStore s table state) := by
  intro n payload found
  by_cases same : n=s
  · subst n
    have current : (standaloneValidHeaderSelfcoreMStore s table state).lookup ("closed","M",s)=some (Sum.inl table) := by
      simp [standaloneValidHeaderSelfcoreMStore]
    rw [current] at found
    cases found
    exact ⟨table,rfl,counted⟩
  · have different : ("closed","M",n)≠("closed","M",s) := by
      intro eq
      exact same (congrArg (fun k : StandaloneValidHeaderSelfcoreTableKey => k.2.2) eq)
    rw [standalone_valid_header_selfcore_M_store_foreign_lookup s table state _ different] at found
    exact valid n payload found

theorem standalone_valid_header_selfcore_M_actual_body_table_models {CacheOther : Type}
    (s : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache CacheOther)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    StandaloneValidHeaderSelfcoreMTableModels s (standaloneValidHeaderFMMMQuery s cache).1 := by
  refine ⟨standalone_valid_header_fmm_M_actual_DEPTH_FIRST_unique s cache,?_⟩
  intro V vertices size h x r hx hr xr key
  exact (standalone_valid_header_fmm_M_WHOLE_original_graph_ALL_source_key_models
    s vertices size h x r hx hr xr cache valid key).1

theorem standalone_valid_header_selfcore_M_actual_hit_before_body {Other CacheOther : Type} (s : Nat)
    (state : StandaloneValidHeaderSelfcoreMState Other)
    (cache : StandaloneValidHeaderFMMSMSharedCache CacheOther)
    (payload : StandaloneValidHeaderSelfcoreMPayload Other)
    (hit : state.lookup ("closed","M",s)=some payload) :
    standaloneValidHeaderSelfcoreMTableQuery s state cache=(payload,state,cache) := by
  simp only [standaloneValidHeaderSelfcoreMTableQuery,hit]

theorem standalone_valid_header_selfcore_M_actual_miss_compute_then_store {Other CacheOther : Type} (s : Nat)
    (state : StandaloneValidHeaderSelfcoreMState Other)
    (cache : StandaloneValidHeaderFMMSMSharedCache CacheOther)
    (miss : state.lookup ("closed","M",s)=none) :
    standaloneValidHeaderSelfcoreMTableQuery s state cache=
      (Sum.inl (standaloneValidHeaderFMMMQuery s cache).1,
        standaloneValidHeaderSelfcoreMStore s (standaloneValidHeaderFMMMQuery s cache).1 state,
        (standaloneValidHeaderFMMMQuery s cache).2) := by
  simp only [standaloneValidHeaderSelfcoreMTableQuery,miss]

theorem standalone_valid_header_selfcore_M_actual_memo_WHOLE_count_cache_models
    {Other CacheOther : Type} (s : Nat) (state : StandaloneValidHeaderSelfcoreMState Other)
    (cache : StandaloneValidHeaderFMMSMSharedCache CacheOther)
    (validState : StandaloneValidHeaderSelfcoreMStateModels state)
    (validCache : StandaloneValidHeaderFMMSMCacheModels cache) :
    ∃ table, (standaloneValidHeaderSelfcoreMTableQuery s state cache).1=Sum.inl table ∧
      StandaloneValidHeaderSelfcoreMTableModels s table ∧
      StandaloneValidHeaderSelfcoreMStateModels (standaloneValidHeaderSelfcoreMTableQuery s state cache).2.1 ∧
      StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderSelfcoreMTableQuery s state cache).2.2 := by
  cases found : state.lookup ("closed","M",s) with
  | some payload =>
    obtain ⟨table,typed,counted⟩ := validState s payload found
    rw [standalone_valid_header_selfcore_M_actual_hit_before_body s state cache payload found]
    exact ⟨table,typed,counted,validState,validCache⟩
  | none =>
    rw [standalone_valid_header_selfcore_M_actual_miss_compute_then_store s state cache found]
    have counted := standalone_valid_header_selfcore_M_actual_body_table_models s cache validCache
    have cacheValid : StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMMQuery s cache).2 := by
      let vertices := finListing (s+3)
      let h : Fin (s+3) := ⟨0,by omega⟩
      let x : Fin (s+3) := ⟨1,by omega⟩
      let r : Fin (s+3) := ⟨2,by omega⟩
      exact (standalone_valid_header_fmm_M_WHOLE_original_graph_ALL_source_key_models s vertices (fin_listing_length (s+3)) h x r
        (by intro same; have := congrArg Fin.val same; dsimp [h,x] at this; omega)
        (by intro same; have := congrArg Fin.val same; dsimp [h,r] at this; omega)
        (by intro same; have := congrArg Fin.val same; dsimp [x,r] at this; omega)
        cache validCache (0,0,0)).2
    exact ⟨_,rfl,counted,standalone_valid_header_selfcore_M_store_models s _ state validState counted,cacheValid⟩

theorem standalone_valid_header_selfcore_M_cold_state_models {Other : Type} :
    StandaloneValidHeaderSelfcoreMStateModels ([] : StandaloneValidHeaderSelfcoreMState Other) := by
  intro s payload impossible
  simp only [List.lookup_nil] at impossible
  cases impossible

theorem standalone_valid_header_selfcore_M_actual_memo_foreign_lookup
    {Other CacheOther : Type} (s : Nat) (state : StandaloneValidHeaderSelfcoreMState Other)
    (cache : StandaloneValidHeaderFMMSMSharedCache CacheOther) (key : StandaloneValidHeaderSelfcoreTableKey)
    (different : key≠("closed","M",s)) :
    (standaloneValidHeaderSelfcoreMTableQuery s state cache).2.1.lookup key=state.lookup key := by
  cases found : state.lookup ("closed","M",s) with
  | some payload =>
    rw [standalone_valid_header_selfcore_M_actual_hit_before_body s state cache payload found]
  | none =>
    rw [standalone_valid_header_selfcore_M_actual_miss_compute_then_store s state cache found]
    exact standalone_valid_header_selfcore_M_store_foreign_lookup s _ state key different

theorem standalone_valid_header_selfcore_M_actual_cold_WHOLE_count_cache_models
    {Other CacheOther : Type} (s : Nat) :
    ∃ table, (standaloneValidHeaderSelfcoreMTableQuery s ([] : StandaloneValidHeaderSelfcoreMState Other)
      ([] : StandaloneValidHeaderFMMSMSharedCache CacheOther)).1=Sum.inl table ∧
      StandaloneValidHeaderSelfcoreMTableModels s table ∧
      StandaloneValidHeaderSelfcoreMStateModels
        (standaloneValidHeaderSelfcoreMTableQuery s ([] : StandaloneValidHeaderSelfcoreMState Other)
          ([] : StandaloneValidHeaderFMMSMSharedCache CacheOther)).2.1 ∧
      StandaloneValidHeaderFMMSMCacheModels
        (standaloneValidHeaderSelfcoreMTableQuery s ([] : StandaloneValidHeaderSelfcoreMState Other)
          ([] : StandaloneValidHeaderFMMSMSharedCache CacheOther)).2.2 :=
  standalone_valid_header_selfcore_M_actual_memo_WHOLE_count_cache_models s [] []
    standalone_valid_header_selfcore_M_cold_state_models standalone_valid_header_fmm_sm3_memo_cold_models

end ReducibleFlow.Formal

