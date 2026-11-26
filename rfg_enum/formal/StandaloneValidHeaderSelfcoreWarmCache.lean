module
public import StandaloneValidHeaderSelfcoreCidMemo

@[expose] public section

/-! Warm context queries preserve already computed packed values while
interning root/child frames. Fresh contexts begin with empty code caches. -/
namespace ReducibleFlow.Formal

public theorem existingLookup (key other : StandaloneValidHeaderSelfcoreContextKey)
    (row : StandaloneValidHeaderSelfcoreContextRow) (state : StandaloneValidHeaderSelfcoreContextState)
    (cid : Nat) (hit : state.ids.lookup other=some cid) :
    (standaloneValidHeaderSelfcoreContextIntern key row state).2.ids.lookup other=some cid := by
  cases found : state.ids.lookup key with
  | some id => simpa only [standaloneValidHeaderSelfcoreContextIntern,found] using hit
  | none =>
    have different : other≠key := by intro same; subst other; rw [found] at hit; cases hit
    simpa [standaloneValidHeaderSelfcoreContextIntern,found,List.lookup_cons,beq_eq_false_iff_ne.mpr different] using hit

theorem standalone_valid_header_selfcore_context_ANY_intern_preserves_existing_prefix
    (key : StandaloneValidHeaderSelfcoreContextKey) (row : StandaloneValidHeaderSelfcoreContextRow)
    (state : StandaloneValidHeaderSelfcoreContextState) (owned : StandaloneValidHeaderSelfcoreContextOwned state)
    (base : Nat) (frames : List (List Nat × Nat)) (cid : Nat)
    (represented : StandaloneValidHeaderSelfcoreContextPrefix state base frames cid) :
    StandaloneValidHeaderSelfcoreContextPrefix (standaloneValidHeaderSelfcoreContextIntern key row state).2 base frames cid := by
  induction represented with
  | root id hit read =>
    have small := (standalone_valid_header_selfcore_context_owned_hit_recovers_payload state owned _ _ hit).1
    exact .root _ (existingLookup key _ row state _ hit)
      ((standalone_valid_header_selfcore_context_intern_old_contexts_preserved key row state _ small).trans read)
  | child previous parent id qgt t prior hit read earlier ih =>
    have small := (standalone_valid_header_selfcore_context_owned_hit_recovers_payload state owned _ _ hit).1
    exact .child previous parent id qgt t ih (existingLookup key _ row state _ hit)
      ((standalone_valid_header_selfcore_context_intern_old_contexts_preserved key row state _ small).trans read) earlier

theorem standalone_valid_header_selfcore_context_intern_preserves_warm_cache_models
    (key : StandaloneValidHeaderSelfcoreContextKey) (row : StandaloneValidHeaderSelfcoreContextRow)
    (state : StandaloneValidHeaderSelfcoreContextState) (owned : StandaloneValidHeaderSelfcoreContextOwned state)
    (valid : StandaloneValidHeaderSelfcoreCidCacheModels state) :
    StandaloneValidHeaderSelfcoreCidCacheModels (standaloneValidHeaderSelfcoreContextIntern key row state).2 := by
  intro cid code value hit
  have oldRead : standaloneValidHeaderSelfcoreCidCacheRead state cid code=some value := by
    cases found : state.ids.lookup key with
    | some id => simpa only [standaloneValidHeaderSelfcoreContextIntern,found] using hit
    | none =>
      by_cases small : cid<state.caches.length
      · simpa only [standaloneValidHeaderSelfcoreContextIntern,found,standaloneValidHeaderSelfcoreCidCacheRead,
          List.getElem?_append_left small] using hit
      · have late : state.caches.length≤cid := by omega
        simp only [standaloneValidHeaderSelfcoreContextIntern,found,standaloneValidHeaderSelfcoreCidCacheRead,
          List.getElem?_append_right late] at hit
        by_cases equal : cid=state.caches.length
        · simp [equal] at hit
        · have positive : 0<cid-state.caches.length := by omega
          have outside : ([[]] : List (FiniteWeightedTable Nat)).length≤cid-state.caches.length := positive
          simp [List.getElem?_eq_none outside] at hit
  obtain ⟨base,frames,represented,correct⟩ := valid cid code value oldRead
  exact ⟨base,frames,standalone_valid_header_selfcore_context_ANY_intern_preserves_existing_prefix
    key row state owned base frames cid represented,correct⟩

theorem standalone_valid_header_selfcore_context_WHOLE_warm_walk_cache_models
    (rows frames : List (List Nat × Nat)) (base parent : Nat)
    (state : StandaloneValidHeaderSelfcoreContextState) (owned : StandaloneValidHeaderSelfcoreContextOwned state)
    (unique : StandaloneValidHeaderSelfcoreContextUniqueIds state)
    (valid : StandaloneValidHeaderSelfcoreCidCacheModels state)
    (represented : StandaloneValidHeaderSelfcoreContextPrefix state base frames parent) :
    StandaloneValidHeaderSelfcoreCidCacheModels
      (standaloneValidHeaderSelfcoreContextWalk rows frames.length (frames.getLast?.map Prod.fst) parent base state).2 := by
  induction rows generalizing frames parent state with
  | nil => exact valid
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
      standalone_valid_header_selfcore_context_ANY_intern_preserves_existing_prefix _ _ state owned base frames parent represented
    have currentPrefix : StandaloneValidHeaderSelfcoreContextPrefix current.2 base (frames++[entry]) current.1 :=
      .child frames parent current.1 entry.1 entry.2 prior
        (standalone_valid_header_selfcore_context_intern_returned_key_lookup _ _ state) recovered.1 earlier
    have nextModels : StandaloneValidHeaderSelfcoreCidCacheModels current.2 :=
      standalone_valid_header_selfcore_context_intern_preserves_warm_cache_models _ _ state owned valid
    have later := ih (frames++[entry]) current.1 current.2 recovered.2.1 recovered.2.2 nextModels currentPrefix
    have latest : ((frames++[entry]).getLast?).map Prod.fst=some entry.1 := by simp
    simp only [List.length_append,List.length_singleton,latest] at later
    exact later

theorem standalone_valid_header_selfcore_context_WHOLE_warm_query_cache_models
    (qgts : List (List Nat)) (degrees : List Nat) (base : Nat)
    (state : StandaloneValidHeaderSelfcoreContextState) (owned : StandaloneValidHeaderSelfcoreContextOwned state)
    (unique : StandaloneValidHeaderSelfcoreContextUniqueIds state)
    (valid : StandaloneValidHeaderSelfcoreCidCacheModels state) :
    StandaloneValidHeaderSelfcoreCidCacheModels (standaloneValidHeaderSelfcoreContextQuery qgts degrees base state).2 := by
  let root := standaloneValidHeaderSelfcoreContextRootQuery base state
  have rootModel := standalone_valid_header_selfcore_context_root_actual_query_recovers_row base state owned
  have rootUnique := standalone_valid_header_selfcore_context_intern_unique_ids (.root base)
    (standaloneValidHeaderSelfcoreContextRootRow base) state owned unique
  have represented : StandaloneValidHeaderSelfcoreContextPrefix root.2 base [] root.1 :=
    .root root.1 (standalone_valid_header_selfcore_context_intern_returned_key_lookup _ _ state) rootModel.1
  exact standalone_valid_header_selfcore_context_WHOLE_warm_walk_cache_models (qgts.zip degrees) [] base root.1 root.2
    rootModel.2 rootUnique
    (standalone_valid_header_selfcore_context_intern_preserves_warm_cache_models _ _ state owned valid) represented

theorem standalone_valid_header_selfcore_actual_warm_context_memo_ALL_code_values
    (qgts : List (List Nat)) (degrees : List Nat) (base code : Nat)
    (state : StandaloneValidHeaderSelfcoreContextState) (owned : StandaloneValidHeaderSelfcoreContextOwned state)
    (unique : StandaloneValidHeaderSelfcoreContextUniqueIds state)
    (valid : StandaloneValidHeaderSelfcoreCidCacheModels state) :
    let context := standaloneValidHeaderSelfcoreContextQuery qgts degrees base state
    let result := standaloneValidHeaderSelfcoreCidMemoQuery (context.1+1) context.2 context.1 code
    result.1=standaloneValidHeaderSelfcorePackedReverse base (qgts.zip degrees).reverse code ∧
      StandaloneValidHeaderSelfcoreContextOwned result.2 ∧ StandaloneValidHeaderSelfcoreContextUniqueIds result.2 ∧
      StandaloneValidHeaderSelfcoreCidCacheModels result.2 := by
  have recovered := standalone_valid_header_selfcore_context_WHOLE_query_prefix_recovery qgts degrees base state owned unique
  exact standalone_valid_header_selfcore_cid_memo_ALL_sufficient_fuel_models _ _ base _ _ code
    recovered.2.1 recovered.2.2
    (standalone_valid_header_selfcore_context_WHOLE_warm_query_cache_models qgts degrees base state owned unique valid)
    recovered.1 (Nat.lt_succ_self _)

def standaloneValidHeaderSelfcoreFsumMemoQuery (qgts : List (List Nat)) (degrees : List Nat)
    (base : Option Nat) (state : StandaloneValidHeaderSelfcoreContextState) : Int × StandaloneValidHeaderSelfcoreContextState :=
  let radix := base.getD (max 2 (1+(qgts.map (fun row => row.headD 0)).sum))
  let context := standaloneValidHeaderSelfcoreContextQuery qgts degrees radix state
  standaloneValidHeaderSelfcoreCidMemoQuery (context.1+1) context.2 context.1 0

theorem standalone_valid_header_selfcore_actual_fsum_query_WHOLE_warm_models
    (qgts : List (List Nat)) (degrees : List Nat) (base : Option Nat)
    (state : StandaloneValidHeaderSelfcoreContextState) (owned : StandaloneValidHeaderSelfcoreContextOwned state)
    (unique : StandaloneValidHeaderSelfcoreContextUniqueIds state)
    (valid : StandaloneValidHeaderSelfcoreCidCacheModels state) :
    let result := standaloneValidHeaderSelfcoreFsumMemoQuery qgts degrees base state
    result.1=standaloneValidHeaderSelfcoreFsumPacked
      (base.getD (max 2 (1+(qgts.map (fun row => row.headD 0)).sum))) qgts degrees ∧
      StandaloneValidHeaderSelfcoreContextOwned result.2 ∧ StandaloneValidHeaderSelfcoreContextUniqueIds result.2 ∧
      StandaloneValidHeaderSelfcoreCidCacheModels result.2 :=
  standalone_valid_header_selfcore_actual_warm_context_memo_ALL_code_values qgts degrees _ 0 state owned unique valid

theorem standalone_valid_header_selfcore_actual_fsum_query_FULL_raw_recurrence
    (n : Nat) (qgts : List (List Nat)) (degrees : List Nat)
    (state : StandaloneValidHeaderSelfcoreContextState) (owned : StandaloneValidHeaderSelfcoreContextOwned state)
    (unique : StandaloneValidHeaderSelfcoreContextUniqueIds state)
    (valid : StandaloneValidHeaderSelfcoreCidCacheModels state)
    (budget : standaloneValidHeaderSelfcorePrefixQMass (qgts.zip degrees)≤n) :
    (standaloneValidHeaderSelfcoreFsumMemoQuery qgts degrees (some (n+1)) state).1=
      standaloneValidHeaderSelfcoreFsumRaw qgts degrees :=
  (standalone_valid_header_selfcore_actual_fsum_query_WHOLE_warm_models qgts degrees (some (n+1)) state owned unique valid).1.trans
    (standalone_valid_header_selfcore_FULL_fsum_code_zero_raw_packed_equal n qgts degrees budget)

end ReducibleFlow.Formal

