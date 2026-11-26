module
public import StandaloneValidHeaderSelfcoreCidCache

@[expose] public section

/-! Actual cid/code memo: hit before body, ordered parent calls under the
literal shot/nonzero-lift guards, store after the completed child sum. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderSelfcoreCidMemoItems : List (Nat × Nat × Nat) → StandaloneValidHeaderSelfcoreContextRow → Nat →
    (Nat → Nat → StandaloneValidHeaderSelfcoreContextState → Int × StandaloneValidHeaderSelfcoreContextState) →
    StandaloneValidHeaderSelfcoreContextState → Int × StandaloneValidHeaderSelfcoreContextState
  | [],_row,_code,_query,state => (0,state)
  | option::rest,row,code,query,state =>
    let step := standaloneValidHeaderSelfcoreBoundaryStep row.base (row.depth-1) code row.q option.1 option.2.2
    if standaloneValidHeaderSelfcoreContextShotGuard (row.depth-1) row.previousShot step.1 then
      let lift := standaloneValidHeaderSelfcoreLift row.t step.1 step.2.1
      if lift≠0 then
        let child := query row.parent.toNat step.2.2 state
        let later := standaloneValidHeaderSelfcoreCidMemoItems rest row code query child.2
        ((option.2.1 : Int)*lift*child.1+later.1,later.2)
      else standaloneValidHeaderSelfcoreCidMemoItems rest row code query state
    else standaloneValidHeaderSelfcoreCidMemoItems rest row code query state

def standaloneValidHeaderSelfcoreCidMemoQuery : Nat → StandaloneValidHeaderSelfcoreContextState → Nat → Nat →
    Int × StandaloneValidHeaderSelfcoreContextState
  | 0,state,_cid,_code => (0,state)
  | fuel+1,state,cid,code =>
    match standaloneValidHeaderSelfcoreCidCacheRead state cid code with
    | some value => (value,state)
    | none => match state.contexts[cid]? with
      | none => (0,state)
      | some row => if row.depth=0 then (1,standaloneValidHeaderSelfcoreCidCacheStore state cid code 1) else
          let computed := standaloneValidHeaderSelfcoreCidMemoItems
            ((standaloneValidHeaderSelfcoreHistPackedOptions row.q row.depth row.base).getD []) row code
            (fun parent nextCode nextState => standaloneValidHeaderSelfcoreCidMemoQuery fuel nextState parent nextCode) state
          (computed.1,standaloneValidHeaderSelfcoreCidCacheStore computed.2 cid code computed.1)

public theorem itemsMetadata (options : List (Nat × Nat × Nat)) (row : StandaloneValidHeaderSelfcoreContextRow) (code : Nat)
    (query : Nat → Nat → StandaloneValidHeaderSelfcoreContextState → Int × StandaloneValidHeaderSelfcoreContextState)
    (unchanged : ∀ parent key state, (query parent key state).2.ids=state.ids ∧ (query parent key state).2.contexts=state.contexts)
    (state : StandaloneValidHeaderSelfcoreContextState) :
    (standaloneValidHeaderSelfcoreCidMemoItems options row code query state).2.ids=state.ids ∧
      (standaloneValidHeaderSelfcoreCidMemoItems options row code query state).2.contexts=state.contexts := by
  induction options generalizing state with
  | nil => exact ⟨rfl,rfl⟩
  | cons option rest ih =>
    rw [standaloneValidHeaderSelfcoreCidMemoItems]
    split
    · dsimp only
      split
      · dsimp only
        let nextCode := (standaloneValidHeaderSelfcoreBoundaryStep row.base (row.depth-1) code row.q option.1 option.2.2).2.2
        have child := unchanged row.parent.toNat nextCode state
        have later := ih (query row.parent.toNat nextCode state).2
        exact ⟨later.1.trans child.1,later.2.trans child.2⟩
      · exact ih state
    · exact ih state

theorem standalone_valid_header_selfcore_cid_memo_metadata_unchanged
    (fuel : Nat) (state : StandaloneValidHeaderSelfcoreContextState) (cid code : Nat) :
    (standaloneValidHeaderSelfcoreCidMemoQuery fuel state cid code).2.ids=state.ids ∧
      (standaloneValidHeaderSelfcoreCidMemoQuery fuel state cid code).2.contexts=state.contexts := by
  induction fuel generalizing state cid code with
  | zero => exact ⟨rfl,rfl⟩
  | succ fuel ih =>
    rw [standaloneValidHeaderSelfcoreCidMemoQuery]
    split
    · exact ⟨rfl,rfl⟩
    · split
      · exact ⟨rfl,rfl⟩
      · split
        · exact ⟨rfl,rfl⟩
        · exact itemsMetadata _ _ code _ (fun parent key nextState => ih nextState parent key) state

public def optionWeight (row : StandaloneValidHeaderSelfcoreContextRow) (code : Nat)
    (parentValue : Nat → Int) (option : Nat × Nat × Nat) : Int :=
  let step := standaloneValidHeaderSelfcoreBoundaryStep row.base (row.depth-1) code row.q option.1 option.2.2
  if standaloneValidHeaderSelfcoreContextShotGuard (row.depth-1) row.previousShot step.1 then
    let lift := standaloneValidHeaderSelfcoreLift row.t step.1 step.2.1
    if lift≠0 then (option.2.1 : Int)*lift*parentValue step.2.2 else 0
  else 0

public theorem itemsModels (options : List (Nat × Nat × Nat)) (row : StandaloneValidHeaderSelfcoreContextRow) (code : Nat)
    (query : Nat → Nat → StandaloneValidHeaderSelfcoreContextState → Int × StandaloneValidHeaderSelfcoreContextState)
    (unchanged : ∀ parent key state, (query parent key state).2.ids=state.ids ∧ (query parent key state).2.contexts=state.contexts)
    (base : Nat) (frames : List (List Nat × Nat)) (parent : Nat) (pure : Nat → Int)
    (correct : ∀ key state, StandaloneValidHeaderSelfcoreContextOwned state → StandaloneValidHeaderSelfcoreContextUniqueIds state →
      StandaloneValidHeaderSelfcoreCidCacheModels state → StandaloneValidHeaderSelfcoreContextPrefix state base frames parent →
      (query row.parent.toNat key state).1=pure key ∧ StandaloneValidHeaderSelfcoreContextOwned (query row.parent.toNat key state).2 ∧
      StandaloneValidHeaderSelfcoreContextUniqueIds (query row.parent.toNat key state).2 ∧
      StandaloneValidHeaderSelfcoreCidCacheModels (query row.parent.toNat key state).2)
    (state : StandaloneValidHeaderSelfcoreContextState) (owned : StandaloneValidHeaderSelfcoreContextOwned state)
    (unique : StandaloneValidHeaderSelfcoreContextUniqueIds state) (valid : StandaloneValidHeaderSelfcoreCidCacheModels state)
    (represented : StandaloneValidHeaderSelfcoreContextPrefix state base frames parent) :
    (standaloneValidHeaderSelfcoreCidMemoItems options row code query state).1=(options.map (optionWeight row code pure)).sum ∧
      StandaloneValidHeaderSelfcoreContextOwned (standaloneValidHeaderSelfcoreCidMemoItems options row code query state).2 ∧
      StandaloneValidHeaderSelfcoreContextUniqueIds (standaloneValidHeaderSelfcoreCidMemoItems options row code query state).2 ∧
      StandaloneValidHeaderSelfcoreCidCacheModels (standaloneValidHeaderSelfcoreCidMemoItems options row code query state).2 := by
  induction options generalizing state with
  | nil => exact ⟨rfl,owned,unique,valid⟩
  | cons option rest ih =>
    rw [standaloneValidHeaderSelfcoreCidMemoItems]
    split
    · rename_i shot
      dsimp only
      split
      · rename_i live
        dsimp only
        let nextCode := (standaloneValidHeaderSelfcoreBoundaryStep row.base (row.depth-1) code row.q option.1 option.2.2).2.2
        have child := correct nextCode state owned unique valid represented
        have metadata := unchanged row.parent.toNat nextCode state
        have nextPrefix := standalone_valid_header_selfcore_prefix_metadata_transport state (query row.parent.toNat nextCode state).2
          metadata.1 metadata.2 base frames parent represented
        have later := ih (query row.parent.toNat nextCode state).2 child.2.1 child.2.2.1 child.2.2.2 nextPrefix
        refine ⟨?_,later.2⟩
        change _*_* (query row.parent.toNat nextCode state).1 + (standaloneValidHeaderSelfcoreCidMemoItems rest row code query (query row.parent.toNat nextCode state).2).1 = _
        rw [child.1,later.1]
        simp only [List.map_cons,List.sum_cons,optionWeight,ite_eq_left shot,ite_eq_left live]
        rfl
      · rename_i dead
        have later := ih state owned unique valid represented
        refine ⟨?_,later.2⟩
        simp only [later.1,List.map_cons,List.sum_cons,optionWeight,ite_eq_left shot,ite_eq_right dead,Int.zero_add]
    · rename_i blocked
      have later := ih state owned unique valid represented
      refine ⟨?_,later.2⟩
      simp only [later.1,List.map_cons,List.sum_cons,optionWeight,ite_eq_right blocked,Int.zero_add]

theorem standalone_valid_header_selfcore_cid_memo_ALL_sufficient_fuel_models
    (fuel : Nat) (state : StandaloneValidHeaderSelfcoreContextState) (base : Nat)
    (frames : List (List Nat × Nat)) (cid code : Nat)
    (owned : StandaloneValidHeaderSelfcoreContextOwned state)
    (unique : StandaloneValidHeaderSelfcoreContextUniqueIds state)
    (valid : StandaloneValidHeaderSelfcoreCidCacheModels state)
    (represented : StandaloneValidHeaderSelfcoreContextPrefix state base frames cid) (enough : cid<fuel) :
    (standaloneValidHeaderSelfcoreCidMemoQuery fuel state cid code).1=standaloneValidHeaderSelfcorePackedReverse base frames.reverse code ∧
    StandaloneValidHeaderSelfcoreContextOwned (standaloneValidHeaderSelfcoreCidMemoQuery fuel state cid code).2 ∧
    StandaloneValidHeaderSelfcoreContextUniqueIds (standaloneValidHeaderSelfcoreCidMemoQuery fuel state cid code).2 ∧
    StandaloneValidHeaderSelfcoreCidCacheModels (standaloneValidHeaderSelfcoreCidMemoQuery fuel state cid code).2 := by
  induction fuel generalizing state base frames cid code with
  | zero => omega
  | succ fuel ih =>
    cases hit : standaloneValidHeaderSelfcoreCidCacheRead state cid code with
    | some value =>
      have valueCorrect := standalone_valid_header_selfcore_cid_cache_hit_packed_value state valid unique base frames cid code represented value hit
      simpa only [standaloneValidHeaderSelfcoreCidMemoQuery,hit] using And.intro valueCorrect ⟨owned,unique,valid⟩
    | none =>
      have current := represented
      cases represented with
      | root id owner read =>
        have stored := standalone_valid_header_selfcore_cid_cache_store_context_invariants state cid code 1 owned unique
        have model := standalone_valid_header_selfcore_cid_cache_store_models state owned valid base [] cid code current 1 rfl
        simpa only [standaloneValidHeaderSelfcoreCidMemoQuery,hit,read,standaloneValidHeaderSelfcoreContextRootRow,ite_true,
          List.reverse_nil,standaloneValidHeaderSelfcorePackedReverse] using And.intro (show (1 : Int)=1 from rfl) ⟨stored.1,stored.2,model⟩
      | child previous parent id qgt t prior owner read earlier =>
        have parentEnough : parent<fuel := by omega
        let row := standaloneValidHeaderSelfcoreContextChildRow previous.length parent qgt t base (previous.getLast?.map Prod.fst)
        let query := fun p k s => standaloneValidHeaderSelfcoreCidMemoQuery fuel s p k
        let options := (standaloneValidHeaderSelfcoreHistPackedOptions row.q row.depth row.base).getD []
        have correct : ∀ key nextState, StandaloneValidHeaderSelfcoreContextOwned nextState →
            StandaloneValidHeaderSelfcoreContextUniqueIds nextState → StandaloneValidHeaderSelfcoreCidCacheModels nextState →
            StandaloneValidHeaderSelfcoreContextPrefix nextState base previous parent →
            (query row.parent.toNat key nextState).1=standaloneValidHeaderSelfcorePackedReverse base previous.reverse key ∧
            StandaloneValidHeaderSelfcoreContextOwned (query row.parent.toNat key nextState).2 ∧
            StandaloneValidHeaderSelfcoreContextUniqueIds (query row.parent.toNat key nextState).2 ∧
            StandaloneValidHeaderSelfcoreCidCacheModels (query row.parent.toNat key nextState).2 := by
          intro key nextState o u v p
          simpa only [query,row,standaloneValidHeaderSelfcoreContextChildRow,Int.toNat_natCast] using ih nextState base previous parent key o u v p parentEnough
        have unchanged : ∀ p k s, (query p k s).2.ids=s.ids ∧ (query p k s).2.contexts=s.contexts :=
          fun p k s => standalone_valid_header_selfcore_cid_memo_metadata_unchanged fuel s p k
        have computed := itemsModels options row code query unchanged base previous parent
          (standaloneValidHeaderSelfcorePackedReverse base previous.reverse) correct state owned unique valid prior
        have count : (standaloneValidHeaderSelfcoreCidMemoItems options row code query state).1=
            standaloneValidHeaderSelfcorePackedReverse base (previous++[(qgt,t)]).reverse code := by
          rw [computed.1]
          simp only [options,row,standaloneValidHeaderSelfcoreContextChildRow,
            List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
            standaloneValidHeaderSelfcorePackedReverse,List.length_reverse,
            standaloneValidHeaderSelfcoreReverseGuard,List.head?_reverse]
          rfl
        have metadata := itemsMetadata options row code query unchanged state
        have recovered := standalone_valid_header_selfcore_prefix_metadata_transport state
          (standaloneValidHeaderSelfcoreCidMemoItems options row code query state).2 metadata.1 metadata.2 base _ cid current
        have stored := standalone_valid_header_selfcore_cid_cache_store_context_invariants
          (standaloneValidHeaderSelfcoreCidMemoItems options row code query state).2 cid code (standaloneValidHeaderSelfcoreCidMemoItems options row code query state).1 computed.2.1 computed.2.2.1
        have model := standalone_valid_header_selfcore_cid_cache_store_models _ computed.2.1 computed.2.2.2 base _ cid code recovered _ count
        simpa only [standaloneValidHeaderSelfcoreCidMemoQuery,hit,read,options,row,query,standaloneValidHeaderSelfcoreContextChildRow,
          Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false] using And.intro count ⟨stored.1,stored.2,model⟩

theorem standalone_valid_header_selfcore_actual_cold_context_memo_code_zero_value
    (qgts : List (List Nat)) (degrees : List Nat) (base : Nat) :
    let context := standaloneValidHeaderSelfcoreContextQuery qgts degrees base ⟨[],[],[]⟩
    let result := standaloneValidHeaderSelfcoreCidMemoQuery (context.1+1) context.2 context.1 0
    result.1=standaloneValidHeaderSelfcoreFsumPacked base qgts degrees ∧
      StandaloneValidHeaderSelfcoreContextOwned result.2 ∧
      StandaloneValidHeaderSelfcoreContextUniqueIds result.2 ∧
      StandaloneValidHeaderSelfcoreCidCacheModels result.2 := by
  have recovered := standalone_valid_header_selfcore_context_WHOLE_cold_query_prefix_recovery qgts degrees base
  exact standalone_valid_header_selfcore_cid_memo_ALL_sufficient_fuel_models _ _ base _ _ 0
    recovered.2.1 recovered.2.2
    (standalone_valid_header_selfcore_actual_cold_context_query_cache_models qgts degrees base)
    recovered.1 (Nat.lt_succ_self _)

end ReducibleFlow.Formal

