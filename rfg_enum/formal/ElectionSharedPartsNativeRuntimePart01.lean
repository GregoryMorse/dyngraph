module
public import ElectionRMTCyclicOrientedGraphProducts

@[expose] public section

set_option autoImplicit false
namespace ReducibleFlow.Formal
open Classical

abbrev ElectionPartsRuntimeState (Other : Type) := ElectionCFGGlobalState (ElectionSCCFixedRuntimeState Other)

def electionPartsGlobalBlocksView {Other : Type} (state : ElectionPartsRuntimeState Other) : ElectionCFGJoinedBlocksState Other :=
  ⟨state.native.base.ordinary,state.native.base.other.lower.lower⟩

structure ElectionPartsGlobalBlocksReply (Other : Type) where
  cache : ElectionPartsRuntimeState Other
  rootedEffects : List ElectionRootedCycleCacheEffect
  cacheHit : Bool
  value : Option (Except ElectionAVSourceFixedError (FiniteWeightedTable (List Nat)))

def electionPartsGlobalBlocksProjection {Other : Type} (reply : ElectionPartsGlobalBlocksReply Other) : ElectionCFGJoinedBlocksReply Other :=
  ⟨electionPartsGlobalBlocksView reply.cache,reply.rootedEffects,reply.cacheHit,reply.value⟩

theorem election_PARTS_BLOCKS_ENTIRE_actual_SOURCE_ITEM_projects_EVERY_native_field_and_returned_block_source_state
    {Other : Type} (mode : ElectionSCCSourceMode) (word : ElectionCFGKernelWord) (nonempty : word.val≠[])
    (item : ElectionSCCBlocksItem word.val) (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalModels state) :
    let source:=electionCFGGlobalSourceItemQuery mode word nonempty item state
    let native:=electionCFGJoinedSourceItemCall mode word nonempty item (electionCFGGlobalSourceView state)
    source.value=native.value ∧ source.rootedEffects=native.rootedEffects ∧
      electionPartsGlobalBlocksView source.cache=
        ⟨native.state.ordinary,{(electionPartsGlobalBlocksView state).blocks with source:=native.state.source}⟩ := by
  have projected:=election_PARTS_CFG_SOURCE_ENTIRE_actual_divisor_subset_ITEM_executes_ordinary_FIRST_then_complete_source_and_projects_ALL_original_fields_and_ROOTED_effects
    mode word nonempty item (electionCFGGlobalSourceView state) models.1.2.1.1.1 state.parts models.2
  dsimp only
  refine ⟨congrArg ElectionCFGJoinedSourceReply.value projected.1,congrArg ElectionCFGJoinedSourceReply.rootedEffects projected.1,?_⟩
  change (⟨(electionPartsCFGSourceItemCall mode word nonempty item (electionCFGGlobalSourceView state) state.parts).fst.state.ordinary,
    {state.native.base.other.lower.lower with source:=(electionPartsCFGSourceItemCall mode word nonempty item (electionCFGGlobalSourceView state) state.parts).fst.state.source}⟩ : ElectionCFGJoinedBlocksState Other)=_
  rw [projected.1]
  rfl

noncomputable def electionPartsGlobalBlocksLoop {Other : Type} (mode : ElectionSCCSourceMode)
    (word : ElectionCFGKernelWord) (nonempty : word.val≠[])
    (childCall : List Nat→ElectionPartsRuntimeState Other→ElectionPartsGlobalBlocksReply Other) :
    List (ElectionSCCBlocksItem word.val)→ElectionPartsRuntimeState Other→FiniteWeightedTable (List Nat)→ElectionPartsGlobalBlocksReply Other
  | [],state,out=>⟨state,[],false,some (.ok out)⟩
  | item::items,state,out=>
    let source:=electionCFGGlobalSourceItemQuery mode word nonempty item state
    match source.value with
    | none=>⟨source.cache,source.rootedEffects,false,none⟩
    | some (.error error)=>⟨source.cache,source.rootedEffects,false,some (.error error)⟩
    | some (.ok (ordinary,marked))=>
      if ordinary=0 ∧ marked=0 then
        let later:=electionPartsGlobalBlocksLoop mode word nonempty childCall items source.cache out
        {later with rootedEffects:=source.rootedEffects++later.rootedEffects}
      else
        let child:=childCall item.val.snd source.cache
        let effects:=source.rootedEffects++child.rootedEffects
        match child.value with
        | none=>⟨child.cache,effects,false,none⟩
        | some (.error error)=>⟨child.cache,effects,false,some (.error error)⟩
        | some (.ok table)=>
          let terms:=table.flatMap (electionMixedSourceItemTerms ordinary marked
            (standaloneUnlabeledMsChoice (standaloneUnlabeledMsSub word.val [word.val.getLast?.getD 0]) item.val.snd) item.val.fst)
          let later:=electionPartsGlobalBlocksLoop mode word nonempty childCall items child.cache
            (terms.foldl electionAVSignedBlockSubtract out)
          {later with rootedEffects:=effects++later.rootedEffects}

noncomputable def electionPartsGlobalBlocksFinish {Other : Type} (word : List Nat) (argument : ElectionSCCBlocksModeArgument)
    (reply : ElectionPartsGlobalBlocksReply Other) : ElectionPartsGlobalBlocksReply Other :=
  match reply.value with
  | some (.ok table)=>
    let memo:=fun key keyArgument=>if key=word ∧ keyArgument=argument then some table else reply.cache.native.base.other.lower.lower.memo key keyArgument
    let blocks:={reply.cache.native.base.other.lower.lower with memo:=memo}
    let assembly:={reply.cache.native.base.other.lower with lower:=blocks}
    let fixed:={reply.cache.native.base.other with lower:=assembly}
    let base:={reply.cache.native.base with other:=fixed}
    {reply with cache:={reply.cache with native:={reply.cache.native with base:=base}}}
  | _=>reply

noncomputable def electionPartsGlobalBlocksRow {Other : Type} (mode : ElectionSCCSourceMode)
    (word : ElectionCFGKernelWord) (nonempty : word.val≠[])
    (childCall : List Nat→ElectionPartsRuntimeState Other→ElectionPartsGlobalBlocksReply Other)
    (state : ElectionPartsRuntimeState Other) : ElectionPartsGlobalBlocksReply Other :=
  let reply:=electionPartsGlobalBlocksLoop mode word nonempty childCall (electionAVSignedBlockItems word.val).attach state []
  {reply with value:=reply.value.map (Except.map weightedTableRemoveZeros)}

noncomputable def electionPartsGlobalBlocksQuery {Other : Type} (argument : ElectionSCCBlocksModeArgument)
    (word : ElectionCFGKernelWord) (state : ElectionPartsRuntimeState Other) : ElectionPartsGlobalBlocksReply Other :=
  match state.native.base.other.lower.lower.memo word.val argument with
  | some table=>⟨state,[],true,some (.ok table)⟩
  | none=>
    if empty:word.val=[] then electionPartsGlobalBlocksFinish word.val argument ⟨state,[],false,some (.ok [([],-1)])⟩ else
      let mode:=electionSCCBlocksResolvedMode argument
      electionPartsGlobalBlocksFinish word.val argument (electionPartsGlobalBlocksRow mode word empty
        (fun selected childState=>electionPartsGlobalBlocksQuery (.explicit mode)
          (electionCFGKernelSub (electionCFGKernelSub word [word.val.getLast?.getD 0]) selected) childState) state)
termination_by word.val.sum
decreasing_by exact election_source_ENTIRE_literal_remaining_strict word.val selected word.property.1 empty

theorem election_PARTS_BLOCKS_ENTIRE_actual_FINISH_projects_exact_native_success_only_raw_word_mode_store
    {Other : Type} (word : List Nat) (argument : ElectionSCCBlocksModeArgument) (reply : ElectionPartsGlobalBlocksReply Other) :
    electionPartsGlobalBlocksProjection (electionPartsGlobalBlocksFinish word argument reply)=
      electionCFGJoinedBlocksMemoFinish word argument (electionPartsGlobalBlocksProjection reply) ∧
      (electionPartsGlobalBlocksFinish word argument reply).cache.parts=reply.cache.parts ∧
      (electionPartsGlobalBlocksFinish word argument reply).value=reply.value := by
  cases value:reply.value with
  | none=>simp only [electionPartsGlobalBlocksFinish,electionPartsGlobalBlocksProjection,electionPartsGlobalBlocksView,electionCFGJoinedBlocksMemoFinish,value,and_self]
  | some result=>
    cases result with
    | error error=>simp only [electionPartsGlobalBlocksFinish,electionPartsGlobalBlocksProjection,electionPartsGlobalBlocksView,electionCFGJoinedBlocksMemoFinish,value,and_self]
    | ok table=>simp only [electionPartsGlobalBlocksFinish,electionPartsGlobalBlocksProjection,electionPartsGlobalBlocksView,electionCFGJoinedBlocksMemoFinish,value,and_self]

theorem election_PARTS_BLOCKS_ENTIRE_effect_update_projects_exact_concatenated_ROOTED_trace
    {Other : Type} (reply : ElectionPartsGlobalBlocksReply Other) (effects : List ElectionRootedCycleCacheEffect) :
    electionPartsGlobalBlocksProjection {reply with rootedEffects:=effects}=
      {electionPartsGlobalBlocksProjection reply with rootedEffects:=effects} := rfl

theorem election_PARTS_BLOCKS_ENTIRE_actual_LOOP_preserves_ALL_shared_models_AND_projects_complete_native_source_child_and_later_schedule
    {Other : Type} (mode : ElectionSCCSourceMode) (word : ElectionCFGKernelWord) (nonempty : word.val≠[])
    (childCall : List Nat→ElectionPartsRuntimeState Other→ElectionPartsGlobalBlocksReply Other)
    (nativeChild : List Nat→ElectionCFGJoinedBlocksState Other→ElectionCFGJoinedBlocksReply Other)
    (children : ∀ selected state,ElectionCFGGlobalModels state→
      ElectionCFGGlobalModels (childCall selected state).cache ∧
        electionPartsGlobalBlocksProjection (childCall selected state)=nativeChild selected (electionPartsGlobalBlocksView state))
    (items : List (ElectionSCCBlocksItem word.val)) (state : ElectionPartsRuntimeState Other)
    (models : ElectionCFGGlobalModels state) (out : FiniteWeightedTable (List Nat)) :
    ElectionCFGGlobalModels (electionPartsGlobalBlocksLoop mode word nonempty childCall items state out).cache ∧
      electionPartsGlobalBlocksProjection (electionPartsGlobalBlocksLoop mode word nonempty childCall items state out)=
        electionCFGJoinedBlocksNativeLoop mode word nonempty nativeChild items (electionPartsGlobalBlocksView state) out := by
  induction items generalizing state out with
  | nil=>exact ⟨models,rfl⟩
  | cons item items ih=>
    let source:=electionCFGGlobalSourceItemQuery mode word nonempty item state
    have sourceModels:=election_PARTS_GLOBAL_SOURCE_ENTIRE_actual_ITEM_COUNTS_original_ordinary_marked_GRAPH_populations_AND_preserves_ALL_shared_namespaces_and_PARTS_model
      mode word nonempty item state models
    have projected:=election_PARTS_BLOCKS_ENTIRE_actual_SOURCE_ITEM_projects_EVERY_native_field_and_returned_block_source_state
      mode word nonempty item state models
    dsimp only at sourceModels projected
    have nativeValue: (electionCFGJoinedSourceItemCall mode word nonempty item (electionCFGGlobalSourceView state)).value=
        source.value:=projected.1.symm
    have sourceView:(⟨(electionPartsGlobalBlocksView state).ordinary,(electionPartsGlobalBlocksView state).blocks.source⟩ : ElectionCFGJoinedSourceState Other)=electionCFGGlobalSourceView state:=rfl
    rw [electionPartsGlobalBlocksLoop,electionCFGJoinedBlocksNativeLoop]
    dsimp only
    rw [sourceView,nativeValue,sourceModels.1]
    dsimp only
    by_cases zero:electionOrdinarySourceWordContent item.val.fst (electionCFGKernelGamma word nonempty item).val=0 ∧
      (item.val.fst^((electionCFGKernelGamma word nonempty item).val.length-1) : Nat)*
        (electionSCCSourceWordCount mode (electionCFGKernelGamma word nonempty item).val : Int)-
          electionOrdinarySourceWordContent item.val.fst (electionCFGKernelGamma word nonempty item).val=0
    · rw [ite_eq_left zero,ite_eq_left zero]
      have later:=ih source.cache sourceModels.2.1 out
      have laterEffects:=congrArg ElectionCFGJoinedBlocksReply.rootedEffects later.2
      dsimp only [electionPartsGlobalBlocksProjection] at laterEffects
      refine ⟨later.1,?_⟩
      rw [election_PARTS_BLOCKS_ENTIRE_effect_update_projects_exact_concatenated_ROOTED_trace,later.2,laterEffects,projected.2.1,projected.2.2]
      all_goals rfl
    · rw [ite_eq_right zero,ite_eq_right zero]
      rw [←projected.2.2]
      have child:=children item.val.snd source.cache sourceModels.2.1
      have childState:=congrArg ElectionCFGJoinedBlocksReply.state child.2
      have childEffects:=congrArg ElectionCFGJoinedBlocksReply.rootedEffects child.2
      have childValue:=congrArg ElectionCFGJoinedBlocksReply.value child.2
      change electionPartsGlobalBlocksView (childCall item.val.snd source.cache).cache=
        (nativeChild item.val.snd (electionPartsGlobalBlocksView source.cache)).state at childState
      change (childCall item.val.snd source.cache).rootedEffects=
        (nativeChild item.val.snd (electionPartsGlobalBlocksView source.cache)).rootedEffects at childEffects
      change (childCall item.val.snd source.cache).value=
        (nativeChild item.val.snd (electionPartsGlobalBlocksView source.cache)).value at childValue
      rw [←childValue]
      cases returned:(childCall item.val.snd source.cache).value with
      | none=>
        refine ⟨child.1,?_⟩
        change (⟨electionPartsGlobalBlocksView (childCall item.val.snd source.cache).cache,_,false,none⟩ : ElectionCFGJoinedBlocksReply Other)=_
        rw [childState,projected.2.1,childEffects]
      | some result=>
        cases result with
        | error error=>
          refine ⟨child.1,?_⟩
          change (⟨electionPartsGlobalBlocksView (childCall item.val.snd source.cache).cache,_,false,some (.error error)⟩ : ElectionCFGJoinedBlocksReply Other)=_
          rw [childState,projected.2.1,childEffects]
        | ok table=>
          dsimp only
          have later:=ih (childCall item.val.snd source.cache).cache child.1
            ((table.flatMap (electionMixedSourceItemTerms
              (electionOrdinarySourceWordContent item.val.fst (electionCFGKernelGamma word nonempty item).val)
              ((item.val.fst^((electionCFGKernelGamma word nonempty item).val.length-1) : Nat)*
                (electionSCCSourceWordCount mode (electionCFGKernelGamma word nonempty item).val : Int)-
                  electionOrdinarySourceWordContent item.val.fst (electionCFGKernelGamma word nonempty item).val)
              (standaloneUnlabeledMsChoice (standaloneUnlabeledMsSub word.val [word.val.getLast?.getD 0]) item.val.snd) item.val.fst)).foldl electionAVSignedBlockSubtract out)
          have laterEffects:=congrArg ElectionCFGJoinedBlocksReply.rootedEffects later.2
          dsimp only [electionPartsGlobalBlocksProjection] at laterEffects
          refine ⟨later.1,?_⟩
          rw [election_PARTS_BLOCKS_ENTIRE_effect_update_projects_exact_concatenated_ROOTED_trace,later.2,laterEffects,projected.2.1,childEffects,childState]
          all_goals rfl

theorem election_PARTS_BLOCKS_ENTIRE_actual_ROW_preserves_ALL_models_AND_projects_complete_filtered_native_dictionary
    {Other : Type} (mode : ElectionSCCSourceMode) (word : ElectionCFGKernelWord) (nonempty : word.val≠[])
    (childCall : List Nat→ElectionPartsRuntimeState Other→ElectionPartsGlobalBlocksReply Other)
    (nativeChild : List Nat→ElectionCFGJoinedBlocksState Other→ElectionCFGJoinedBlocksReply Other)
    (children : ∀ selected state,ElectionCFGGlobalModels state→
      ElectionCFGGlobalModels (childCall selected state).cache ∧
        electionPartsGlobalBlocksProjection (childCall selected state)=nativeChild selected (electionPartsGlobalBlocksView state))
    (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalModels state) :
    ElectionCFGGlobalModels (electionPartsGlobalBlocksRow mode word nonempty childCall state).cache ∧
      electionPartsGlobalBlocksProjection (electionPartsGlobalBlocksRow mode word nonempty childCall state)=
        electionCFGJoinedBlocksNativeRow mode word nonempty nativeChild (electionPartsGlobalBlocksView state) := by
  have loop:=election_PARTS_BLOCKS_ENTIRE_actual_LOOP_preserves_ALL_shared_models_AND_projects_complete_native_source_child_and_later_schedule
    mode word nonempty childCall nativeChild children (electionAVSignedBlockItems word.val).attach state models []
  have value:=congrArg ElectionCFGJoinedBlocksReply.value loop.2
  dsimp only [electionPartsGlobalBlocksProjection] at value
  rw [electionPartsGlobalBlocksRow,electionCFGJoinedBlocksNativeRow]
  dsimp only
  refine ⟨loop.1,?_⟩
  change {electionPartsGlobalBlocksProjection (electionPartsGlobalBlocksLoop mode word nonempty childCall (electionAVSignedBlockItems word.val).attach state []) with
    value:=(electionPartsGlobalBlocksLoop mode word nonempty childCall (electionAVSignedBlockItems word.val).attach state []).value.map (Except.map weightedTableRemoveZeros)}=_
  rw [loop.2,value]
  all_goals rfl

theorem election_PARTS_BLOCKS_ENTIRE_actual_success_only_FINISH_preserves_ALL_models_for_complete_original_dictionary
    {Other : Type} (word : List Nat) (argument : ElectionSCCBlocksModeArgument) (reply : ElectionPartsGlobalBlocksReply Other)
    (models : ElectionCFGGlobalModels reply.cache)
    (correct : ∀ table,reply.value=some (.ok table)→table=electionSCCBlocksSourceDictionary (electionSCCBlocksResolvedMode argument) word) :
    ElectionCFGGlobalModels (electionPartsGlobalBlocksFinish word argument reply).cache := by
  cases returned:reply.value with
  | none=>rw [electionPartsGlobalBlocksFinish,returned];exact models
  | some result=>
    cases result with
    | error error=>rw [electionPartsGlobalBlocksFinish,returned];exact models
    | ok table=>
      rw [electionPartsGlobalBlocksFinish,returned]
      dsimp only
      refine ⟨⟨models.1.1,⟨⟨⟨models.1.2.1.1.1,?_⟩,models.1.2.1.2⟩,models.1.2.2⟩⟩,models.2⟩
      intro key keyArgument stored present
      change (if key=word ∧ keyArgument=argument then some table else reply.cache.native.base.other.lower.lower.memo key keyArgument)=some stored at present
      by_cases same:key=word ∧ keyArgument=argument
      · rcases same with ⟨rfl,rfl⟩
        rw [ite_eq_left ⟨rfl,rfl⟩] at present
        cases Option.some.inj present
        exact correct table returned
      · rw [ite_eq_right same] at present
        exact models.1.2.1.1.2 key keyArgument stored present

theorem election_PARTS_BLOCKS_ENTIRE_UNFUELLED_actual_QUERY_preserves_ALL_global_models_AND_projects_whole_original_native_runtime
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord)
    (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalModels state) :
    ElectionCFGGlobalModels (electionPartsGlobalBlocksQuery argument word state).cache ∧
      electionPartsGlobalBlocksProjection (electionPartsGlobalBlocksQuery argument word state)=
        electionCFGJoinedBlocksMemoQuery argument word (electionPartsGlobalBlocksView state) := by
  have native:=election_CFG_joined_BLOCKS_ENTIRE_UNFUELLED_QUERY_returns_complete_original_source_dictionary_AND_preserves_ALL_models
    argument word (electionPartsGlobalBlocksView state) ⟨models.1.1.1.1.1,models.1.2.1.1⟩
  cases found:state.native.base.other.lower.lower.memo word.val argument with
  | some table=>
    have hit:(electionPartsGlobalBlocksView state).blocks.memo word.val argument=some table:=found
    rw [electionPartsGlobalBlocksQuery,found,electionCFGJoinedBlocksMemoQuery,hit]
    exact ⟨models,rfl⟩
  | none=>
    have absent:(electionPartsGlobalBlocksView state).blocks.memo word.val argument=none:=found
    by_cases empty:word.val=[]
    · let body:ElectionPartsGlobalBlocksReply Other:=⟨state,[],false,some (.ok [([],-1)])⟩
      have finished:=election_PARTS_BLOCKS_ENTIRE_actual_FINISH_projects_exact_native_success_only_raw_word_mode_store word.val argument body
      have projected:electionPartsGlobalBlocksProjection (electionPartsGlobalBlocksFinish word.val argument body)=
          electionCFGJoinedBlocksMemoQuery argument word (electionPartsGlobalBlocksView state):=by
        rw [electionCFGJoinedBlocksMemoQuery,absent,dite_eq_left empty]
        exact finished.1
      have value:(electionPartsGlobalBlocksFinish word.val argument body).value=
          some (.ok (electionSCCBlocksSourceDictionary (electionSCCBlocksResolvedMode argument) word.val)):=
        (congrArg ElectionCFGJoinedBlocksReply.value projected).trans native.2
      have correct:∀ table,body.value=some (.ok table)→table=electionSCCBlocksSourceDictionary (electionSCCBlocksResolvedMode argument) word.val:=by
        intro table entered
        exact Except.ok.inj (Option.some.inj ((finished.2.2.trans entered).symm.trans value))
      rw [electionPartsGlobalBlocksQuery,found,dite_eq_left empty]
      exact ⟨election_PARTS_BLOCKS_ENTIRE_actual_success_only_FINISH_preserves_ALL_models_for_complete_original_dictionary word.val argument body models correct,projected⟩
    · let mode:=electionSCCBlocksResolvedMode argument
      let childCall:=fun (selected : List Nat) (childState : ElectionPartsRuntimeState Other)=>electionPartsGlobalBlocksQuery (.explicit mode)
        (electionCFGKernelSub (electionCFGKernelSub word [word.val.getLast?.getD 0]) selected) childState
      let nativeChild:=fun (selected : List Nat) (childState : ElectionCFGJoinedBlocksState Other)=>electionCFGJoinedBlocksMemoQuery (.explicit mode)
        (electionCFGKernelSub (electionCFGKernelSub word [word.val.getLast?.getD 0]) selected) childState
      have children:∀ selected childState,ElectionCFGGlobalModels childState→
          ElectionCFGGlobalModels (childCall selected childState).cache ∧
            electionPartsGlobalBlocksProjection (childCall selected childState)=nativeChild selected (electionPartsGlobalBlocksView childState):=by
        intro selected childState childModels
        exact election_PARTS_BLOCKS_ENTIRE_UNFUELLED_actual_QUERY_preserves_ALL_global_models_AND_projects_whole_original_native_runtime
          (.explicit mode) (electionCFGKernelSub (electionCFGKernelSub word [word.val.getLast?.getD 0]) selected) childState childModels
      have row:=election_PARTS_BLOCKS_ENTIRE_actual_ROW_preserves_ALL_models_AND_projects_complete_filtered_native_dictionary
        mode word empty childCall nativeChild children state models
      let body:=electionPartsGlobalBlocksRow mode word empty childCall state
      have finished:=election_PARTS_BLOCKS_ENTIRE_actual_FINISH_projects_exact_native_success_only_raw_word_mode_store word.val argument body
      have projected:electionPartsGlobalBlocksProjection (electionPartsGlobalBlocksFinish word.val argument body)=
          electionCFGJoinedBlocksMemoQuery argument word (electionPartsGlobalBlocksView state):=by
        rw [finished.1,row.2,electionCFGJoinedBlocksMemoQuery,absent,dite_eq_right empty]
      have value:(electionPartsGlobalBlocksFinish word.val argument body).value=
          some (.ok (electionSCCBlocksSourceDictionary (electionSCCBlocksResolvedMode argument) word.val)):=
        (congrArg ElectionCFGJoinedBlocksReply.value projected).trans native.2
      have correct:∀ table,body.value=some (.ok table)→table=electionSCCBlocksSourceDictionary (electionSCCBlocksResolvedMode argument) word.val:=by
        intro table entered
        exact Except.ok.inj (Option.some.inj ((finished.2.2.trans entered).symm.trans value))
      rw [electionPartsGlobalBlocksQuery,found,dite_eq_right empty]
      exact ⟨election_PARTS_BLOCKS_ENTIRE_actual_success_only_FINISH_preserves_ALL_models_for_complete_original_dictionary word.val argument body row.1 correct,projected⟩
termination_by word.val.sum
decreasing_by exact election_source_ENTIRE_literal_remaining_strict word.val selected word.property.1 empty

def electionPartsGlobalBlocksFrame {Other : Type} (state : ElectionPartsRuntimeState Other) :=
  (state.native.base.memo,state.native.memo,state.native.base.other.memo,state.native.base.other.lower.memo)

theorem election_PARTS_BLOCKS_ENTIRE_actual_SOURCE_ITEM_preserves_G2_G3_fixed_and_assembly_namespaces_without_count_premise
    {Other : Type} (mode : ElectionSCCSourceMode) (word : ElectionCFGKernelWord) (nonempty : word.val≠[])
    (item : ElectionSCCBlocksItem word.val) (state : ElectionPartsRuntimeState Other) :
    electionPartsGlobalBlocksFrame (electionCFGGlobalSourceItemQuery mode word nonempty item state).cache=
      electionPartsGlobalBlocksFrame state := rfl

theorem election_PARTS_BLOCKS_ENTIRE_actual_FINISH_preserves_G2_G3_fixed_and_assembly_namespaces
    {Other : Type} (word : List Nat) (argument : ElectionSCCBlocksModeArgument) (reply : ElectionPartsGlobalBlocksReply Other) :
    electionPartsGlobalBlocksFrame (electionPartsGlobalBlocksFinish word argument reply).cache=electionPartsGlobalBlocksFrame reply.cache := by
  cases returned:reply.value with
  | none=>rw [electionPartsGlobalBlocksFinish,returned]
  | some result=>cases result <;> rw [electionPartsGlobalBlocksFinish,returned] <;> rfl

theorem election_PARTS_BLOCKS_ENTIRE_actual_LOOP_retains_G2_G3_and_parent_memo_frames_through_ALL_source_and_child_FAILURES
    {Other : Type} (mode : ElectionSCCSourceMode) (word : ElectionCFGKernelWord) (nonempty : word.val≠[])
    (childCall : List Nat→ElectionPartsRuntimeState Other→ElectionPartsGlobalBlocksReply Other)
    (children : ∀ selected state,electionPartsGlobalBlocksFrame (childCall selected state).cache=electionPartsGlobalBlocksFrame state)
    (items : List (ElectionSCCBlocksItem word.val)) (state : ElectionPartsRuntimeState Other) (out : FiniteWeightedTable (List Nat)) :
    electionPartsGlobalBlocksFrame (electionPartsGlobalBlocksLoop mode word nonempty childCall items state out).cache=
      electionPartsGlobalBlocksFrame state := by
  induction items generalizing state out with
  | nil=>rfl
  | cons item items ih=>
    let source:=electionCFGGlobalSourceItemQuery mode word nonempty item state
    have frame:=election_PARTS_BLOCKS_ENTIRE_actual_SOURCE_ITEM_preserves_G2_G3_fixed_and_assembly_namespaces_without_count_premise mode word nonempty item state
    rw [electionPartsGlobalBlocksLoop]
    dsimp only
    cases returned:source.value with
    | none=>exact frame
    | some result=>
      cases result with
      | error error=>exact frame
      | ok pair=>
        cases pair with
        | mk ordinary marked=>
          dsimp only
          by_cases zero:ordinary=0 ∧ marked=0
          · rw [ite_eq_left zero]
            exact (ih source.cache out).trans frame
          · rw [ite_eq_right zero]
            have child:=children item.val.snd source.cache
            cases finished:(childCall item.val.snd source.cache).value with
            | none=>exact child.trans frame
            | some result=>
              cases result with
              | error error=>exact child.trans frame
              | ok table=>exact (ih (childCall item.val.snd source.cache).cache _).trans (child.trans frame)

theorem election_PARTS_BLOCKS_ENTIRE_UNFUELLED_actual_QUERY_retains_ENTIRE_G2_G3_and_parent_namespaces_even_on_FAILURES
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord) (state : ElectionPartsRuntimeState Other) :
    electionPartsGlobalBlocksFrame (electionPartsGlobalBlocksQuery argument word state).cache=electionPartsGlobalBlocksFrame state := by
  rw [electionPartsGlobalBlocksQuery]
  cases found:state.native.base.other.lower.lower.memo word.val argument with
  | some table=>rfl
  | none=>
    dsimp only
    by_cases empty:word.val=[]
    · rw [dite_eq_left empty]
      exact election_PARTS_BLOCKS_ENTIRE_actual_FINISH_preserves_G2_G3_fixed_and_assembly_namespaces _ _ _
    · rw [dite_eq_right empty]
      exact (election_PARTS_BLOCKS_ENTIRE_actual_FINISH_preserves_G2_G3_fixed_and_assembly_namespaces _ _ _).trans
        (election_PARTS_BLOCKS_ENTIRE_actual_LOOP_retains_G2_G3_and_parent_memo_frames_through_ALL_source_and_child_FAILURES
          (electionSCCBlocksResolvedMode argument) word empty _ (fun selected childState=>
            election_PARTS_BLOCKS_ENTIRE_UNFUELLED_actual_QUERY_retains_ENTIRE_G2_G3_and_parent_namespaces_even_on_FAILURES
              (.explicit (electionSCCBlocksResolvedMode argument))
              (electionCFGKernelSub (electionCFGKernelSub word [word.val.getLast?.getD 0]) selected) childState)
          (electionAVSignedBlockItems word.val).attach state [])
termination_by word.val.sum
decreasing_by exact election_source_ENTIRE_literal_remaining_strict word.val selected word.property.1 empty

theorem election_PARTS_BLOCKS_ENTIRE_actual_raw_word_mode_HIT_skips_ALL_source_recursive_and_PARTS_calls_with_identical_complete_global_state
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord) (state : ElectionPartsRuntimeState Other)
    (table : FiniteWeightedTable (List Nat)) (found : state.native.base.other.lower.lower.memo word.val argument=some table) :
    electionPartsGlobalBlocksQuery argument word state=⟨state,[],true,some (.ok table)⟩ := by
  rw [electionPartsGlobalBlocksQuery,found]

theorem election_PARTS_BLOCKS_ENTIRE_UNFUELLED_actual_QUERY_RETURNS_complete_original_PHYSICAL_source_stock_ALL_inventories_AND_ALL_models_store_hit_and_ROOTED_effects
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord)
    (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalModels state) :
    let reply:=electionPartsGlobalBlocksQuery argument word state
    ∃ table,reply.value=some (.ok table) ∧ (table.map Prod.fst).Nodup ∧
      (∀ entry,entry∈table→(∀ n∈entry.fst,0<n) ∧ entry.fst.Pairwise (·≤·)) ∧
      (∀ inventory,weightedTableObservation table (electionSourceInventoryObservation inventory)=
        electionModePhysicalSourceWordStock (electionSCCSourcePhysicalMode (electionSCCBlocksResolvedMode argument)) word.val inventory) ∧
      ElectionCFGGlobalModels reply.cache ∧ ElectionCFGOriginalG3CacheModels reply.cache.native ∧
      electionPartsGlobalBlocksFrame reply.cache=electionPartsGlobalBlocksFrame state ∧
      reply.cache.native.base.other.lower.lower.memo word.val argument=some table ∧
      electionPartsGlobalBlocksQuery argument word reply.cache=⟨reply.cache,[],true,some (.ok table)⟩ ∧
      reply.rootedEffects.foldl electionRootedCycleCacheApplyEffect state.native.base.other.lower.lower.source.everySource.lower.lower.rooted=
        reply.cache.native.base.other.lower.lower.source.everySource.lower.lower.rooted := by
  have projected:=election_PARTS_BLOCKS_ENTIRE_UNFUELLED_actual_QUERY_preserves_ALL_global_models_AND_projects_whole_original_native_runtime argument word state models
  have native:=election_CFG_joined_BLOCKS_ENTIRE_UNFUELLED_QUERY_returns_complete_original_source_dictionary_AND_preserves_ALL_models
    argument word (electionPartsGlobalBlocksView state) ⟨models.1.1.1.1.1,models.1.2.1.1⟩
  let table:=electionSCCBlocksSourceDictionary (electionSCCBlocksResolvedMode argument) word.val
  have value:(electionPartsGlobalBlocksQuery argument word state).value=some (.ok table):=
    (congrArg ElectionCFGJoinedBlocksReply.value projected.2).trans native.2
  have cache:=congrArg ElectionCFGJoinedBlocksReply.state projected.2
  change electionPartsGlobalBlocksView (electionPartsGlobalBlocksQuery argument word state).cache=
    (electionCFGJoinedBlocksMemoQuery argument word (electionPartsGlobalBlocksView state)).state at cache
  have storeNative:=election_CFG_joined_BLOCKS_ENTIRE_actual_success_STORES_same_table_at_exact_raw_word_mode_key
    argument word (electionPartsGlobalBlocksView state) models.1.1.1.1.1 table native.2
  have store:(electionPartsGlobalBlocksQuery argument word state).cache.native.base.other.lower.lower.memo word.val argument=some table:=by
    change (electionPartsGlobalBlocksView (electionPartsGlobalBlocksQuery argument word state).cache).blocks.memo word.val argument=some table
    rw [cache]
    exact storeNative
  have unique:(table.map Prod.fst).Nodup:=by
    rw [show table=electionSCCBlocksSourceDictionary (electionSCCBlocksResolvedMode argument) word.val from rfl,electionSCCBlocksSourceDictionary]
    exact election_mixed_source_dictionary_ENTIRE_unique_keys _ _ _ _
  refine ⟨table,value,unique,election_SCC_ENTIRE_BOTH_MODE_native_source_dictionary_ALL_keys_positive_sorted _ _,?_,projected.1,election_CFG_G3_ENTIRE_coupled_literal_models_DERIVE_ALL_stored_original_PHYSICAL_cache_models _ projected.1.1.1,
    election_PARTS_BLOCKS_ENTIRE_UNFUELLED_actual_QUERY_retains_ENTIRE_G2_G3_and_parent_namespaces_even_on_FAILURES argument word state,
    store,election_PARTS_BLOCKS_ENTIRE_actual_raw_word_mode_HIT_skips_ALL_source_recursive_and_PARTS_calls_with_identical_complete_global_state argument word _ table store,?_⟩
  · intro inventory
    exact election_SCC_ENTIRE_BOTH_MODE_native_dictionary_COUNTS_complete_original_PHYSICAL_source_stock_ALL_inventories
      (electionSCCBlocksResolvedMode argument) word.val word.property.1 word.property.2 inventory
  · have effects:=congrArg ElectionCFGJoinedBlocksReply.rootedEffects projected.2
    change (electionPartsGlobalBlocksQuery argument word state).rootedEffects=
      (electionCFGJoinedBlocksMemoQuery argument word (electionPartsGlobalBlocksView state)).rootedEffects at effects
    rw [effects]
    change _=(electionPartsGlobalBlocksView (electionPartsGlobalBlocksQuery argument word state).cache).blocks.source.everySource.lower.lower.rooted
    rw [cache]
    exact election_CFG_joined_BLOCKS_ENTIRE_UNFUELLED_QUERY_ROOTED_effects_execute_to_SAME_actual_store_including_FAILURES
      argument word (electionPartsGlobalBlocksView state) models.1.1.1.1.1

/-- Actual interleavings use the same imported PARTS memo and all returned
native caches, including recursive block calls and the original clear APIs. -/
inductive ElectionPartsBlocksRequest where
  | lower (request : ElectionCFGPartsSourceRequest)
  | blocks (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord)

noncomputable def electionPartsBlocksStep {Other : Type} (state : ElectionPartsRuntimeState Other) :
    ElectionPartsBlocksRequest→ElectionPartsRuntimeState Other
  | .lower request=>electionCFGPartsSourceStep state request
  | .blocks argument word=>(electionPartsGlobalBlocksQuery argument word state).cache

theorem election_PARTS_BLOCKS_ENTIRE_actual_CFG_source_helpers_clear_and_recursive_BLOCK_STEP_preserves_ALL_shared_models
    {Other : Type} (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalModels state)
    (request : ElectionPartsBlocksRequest) : ElectionCFGGlobalModels (electionPartsBlocksStep state request) := by
  cases request with
  | lower request=>exact election_PARTS_GLOBAL_SOURCE_ENTIRE_actual_CFG_FOUR_helper_SCC_and_divisor_ITEM_STEP_preserves_ALL_shared_models state models request
  | blocks argument word=>exact (election_PARTS_BLOCKS_ENTIRE_UNFUELLED_actual_QUERY_preserves_ALL_global_models_AND_projects_whole_original_native_runtime argument word state models).1

noncomputable def electionPartsBlocksHistory {Other : Type} (requests : List ElectionPartsBlocksRequest) : ElectionPartsRuntimeState Other :=
  requests.foldl electionPartsBlocksStep electionCFGGlobalCold

theorem election_PARTS_BLOCKS_ENTIRE_ANY_COLD_CFG_source_helpers_clear_and_recursive_BLOCK_HISTORY_DERIVES_ALL_shared_models
    {Other : Type} (requests : List ElectionPartsBlocksRequest) : ElectionCFGGlobalModels (electionPartsBlocksHistory (Other:=Other) requests) := by
  have loop:∀ (items : List ElectionPartsBlocksRequest) (state : ElectionPartsRuntimeState Other),
      ElectionCFGGlobalModels state→ElectionCFGGlobalModels (items.foldl electionPartsBlocksStep state):=by
    intro items
    induction items with
    | nil=>intro state models;exact models
    | cons item rest ih=>
      intro state models
      exact ih _ (election_PARTS_BLOCKS_ENTIRE_actual_CFG_source_helpers_clear_and_recursive_BLOCK_STEP_preserves_ALL_shared_models state models item)
  exact loop requests _ (election_CFG_GLOBAL_ENTIRE_ANY_COLD_actual_CFG_API_private_and_PARTS_clear_history_DERIVES_ALL_models (Other:=Other) [])

/-- The original signed physical source stock, dictionary alphabet and cache
models follow from cold execution; no child/source count or cache model is an
input to this complete recursive caller interface. -/
theorem election_PARTS_BLOCKS_ENTIRE_UNFUELLED_actual_QUERY_AFTER_ANY_COLD_CFG_SOURCE_clear_BLOCK_history_COUNTS_ALL_original_PHYSICAL_inventories_AND_returns_ALL_global_stores_and_ROOTED_effects
    {Other : Type} (requests : List ElectionPartsBlocksRequest) (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord) :
    let state:=electionPartsBlocksHistory (Other:=Other) requests
    let reply:=electionPartsGlobalBlocksQuery argument word state
    ∃ table,reply.value=some (.ok table) ∧ (table.map Prod.fst).Nodup ∧
      (∀ entry,entry∈table→(∀ n∈entry.fst,0<n) ∧ entry.fst.Pairwise (·≤·)) ∧
      (∀ inventory,weightedTableObservation table (electionSourceInventoryObservation inventory)=
        electionModePhysicalSourceWordStock (electionSCCSourcePhysicalMode (electionSCCBlocksResolvedMode argument)) word.val inventory) ∧
      ElectionCFGGlobalModels reply.cache ∧ ElectionCFGOriginalG3CacheModels reply.cache.native ∧
      electionPartsGlobalBlocksFrame reply.cache=electionPartsGlobalBlocksFrame state ∧
      reply.cache.native.base.other.lower.lower.memo word.val argument=some table ∧
      electionPartsGlobalBlocksQuery argument word reply.cache=⟨reply.cache,[],true,some (.ok table)⟩ ∧
      reply.rootedEffects.foldl electionRootedCycleCacheApplyEffect state.native.base.other.lower.lower.source.everySource.lower.lower.rooted=
        reply.cache.native.base.other.lower.lower.source.everySource.lower.lower.rooted := by
  exact election_PARTS_BLOCKS_ENTIRE_UNFUELLED_actual_QUERY_RETURNS_complete_original_PHYSICAL_source_stock_ALL_inventories_AND_ALL_models_store_hit_and_ROOTED_effects
    argument word _ (election_PARTS_BLOCKS_ENTIRE_ANY_COLD_CFG_source_helpers_clear_and_recursive_BLOCK_HISTORY_DERIVES_ALL_shared_models (Other:=Other) requests)

theorem election_PARTS_BLOCKS_ENTIRE_CFG_EIGHT_FULL_sequence_prefixes_remain_original_GRAPH_counts_AFTER_ANY_COLD_CFG_SOURCE_clear_BLOCK_history
    {Other : Type} (requests : List ElectionPartsBlocksRequest) (name : String) (wrapper : ElectionCFGWrapper)
    (found : electionCFGSequenceLookup name=some wrapper) (bound : Int) :
    let state:=electionPartsBlocksHistory (Other:=Other) requests
    let reply:=electionCFGSequenceQuery name bound state
    reply.value=.ok ((List.range bound.toNat).map (fun i=>(electionCFGPublicOriginalGraphCount
      (electionCFGWrapperKind wrapper) (electionCFGWrapperLoops wrapper) (i+1) : Int))) ∧
      ElectionCFGGlobalModels reply.cache ∧ ElectionCFGOriginalG3CacheModels reply.cache.native ∧
      reply.cache.native.base.other=state.native.base.other := by
  let state:=electionPartsBlocksHistory (Other:=Other) requests
  have models:=election_PARTS_BLOCKS_ENTIRE_ANY_COLD_CFG_source_helpers_clear_and_recursive_BLOCK_HISTORY_DERIVES_ALL_shared_models (Other:=Other) requests
  have reply:=election_CFG_SEQUENCE_ENTIRE_EVERY_named_FULL_prefix_COUNTS_original_GRAPH_ORBITS_at_ALL_sizes_and_retains_ALL_global_PARTS_native_ROOTED_models name wrapper found bound state models
  exact ⟨reply.1,reply.2.1,election_CFG_G3_ENTIRE_coupled_literal_models_DERIVE_ALL_stored_original_PHYSICAL_cache_models _ reply.2.1.1.1,reply.2.2⟩

theorem election_PARTS_BLOCKS_ENTIRE_actual_EMPTY_miss_returns_original_negative_UNIT_without_ANY_SOURCE_child_or_PARTS_calls
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord) (empty : word.val=[])
    (state : ElectionPartsRuntimeState Other) (missing : state.native.base.other.lower.lower.memo word.val argument=none) :
    electionPartsGlobalBlocksQuery argument word state=
      electionPartsGlobalBlocksFinish word.val argument ⟨state,[],false,some (.ok [([],-1)])⟩ ∧
      (electionPartsGlobalBlocksQuery argument word state).cache.parts=state.parts ∧
      (electionPartsGlobalBlocksQuery argument word state).rootedEffects=[] := by
  rw [electionPartsGlobalBlocksQuery,missing,dite_eq_left empty]
  exact ⟨rfl,rfl,rfl⟩


abbrev ElectionPartsGlobalAssemblyReply (Other : Type) := ElectionPartsGlobalBlocksReply Other

def electionPartsGlobalAssemblyView {Other : Type} (state : ElectionPartsRuntimeState Other) : ElectionCFGJoinedAssemblyState Other :=
  ⟨state.native.base.ordinary,state.native.base.other.lower⟩

def electionPartsGlobalAssemblyProjection {Other : Type} (reply : ElectionPartsGlobalAssemblyReply Other) : ElectionCFGJoinedAssemblyReply Other :=
  ⟨electionPartsGlobalAssemblyView reply.cache,reply.rootedEffects,reply.cacheHit,reply.value⟩

theorem election_PARTS_ASSEMBLY_ENTIRE_actual_BLOCK_CALL_projects_ENTIRE_returned_source_state_and_parent_memo
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord)
    (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalModels state) :
    let reply:=electionPartsGlobalBlocksQuery argument word state
    let native:=electionCFGJoinedBlocksMemoQuery argument word (electionPartsGlobalBlocksView state)
    reply.value=native.value ∧ reply.rootedEffects=native.rootedEffects ∧
      electionPartsGlobalAssemblyView reply.cache=
        ⟨native.state.ordinary,{(electionPartsGlobalAssemblyView state).assembly with lower:=native.state.blocks}⟩ := by
  have projected:=election_PARTS_BLOCKS_ENTIRE_UNFUELLED_actual_QUERY_preserves_ALL_global_models_AND_projects_whole_original_native_runtime argument word state models
  have stateEqual:=congrArg ElectionCFGJoinedBlocksReply.state projected.2
  have ordinary:=congrArg ElectionCFGJoinedBlocksState.ordinary stateEqual
  have blocks:=congrArg ElectionCFGJoinedBlocksState.blocks stateEqual
  dsimp only [electionPartsGlobalBlocksProjection] at ordinary blocks
  have memo:=congrArg (fun frame=>frame.2.2.2)
    (election_PARTS_BLOCKS_ENTIRE_UNFUELLED_actual_QUERY_retains_ENTIRE_G2_G3_and_parent_namespaces_even_on_FAILURES argument word state)
  dsimp only
  refine ⟨congrArg ElectionCFGJoinedBlocksReply.value projected.2,congrArg ElectionCFGJoinedBlocksReply.rootedEffects projected.2,?_⟩
  change (⟨(electionPartsGlobalBlocksView (electionPartsGlobalBlocksQuery argument word state).cache).ordinary,
    ⟨(electionPartsGlobalBlocksView (electionPartsGlobalBlocksQuery argument word state).cache).blocks,
      (electionPartsGlobalBlocksQuery argument word state).cache.native.base.other.lower.memo⟩⟩ : ElectionCFGJoinedAssemblyState Other)=_
  change (electionPartsGlobalBlocksQuery argument word state).cache.native.base.other.lower.memo=state.native.base.other.lower.memo at memo
  rw [ordinary,blocks,memo]
  all_goals rfl

def electionPartsGlobalAssemblyLeftLoop {Other : Type} {word : ElectionCFGKernelWord}
    (childCall : (selected : ElectionAVAssemblySelection word.val)→selected.val≠[]→
      ElectionPartsRuntimeState Other→ElectionPartsGlobalAssemblyReply Other)
    (selected : ElectionAVAssemblySelection word.val) (nonempty : selected.val≠[]) :
    FiniteWeightedTable (List Nat)→ElectionPartsRuntimeState Other→FiniteWeightedTable (List Nat)→ElectionPartsGlobalAssemblyReply Other
  | [],state,out=>⟨state,[],false,some (.ok out)⟩
  | left::rest,state,out=>
    let child:=childCall selected nonempty state
    match child.value with
    | none=>⟨child.cache,child.rootedEffects,false,none⟩
    | some (.error error)=>⟨child.cache,child.rootedEffects,false,some (.error error)⟩
    | some (.ok table)=>
      let terms:=table.map (electionAVAssemblyItem selected.val (standaloneUnlabeledMsChoice word.val selected.val) left)
      let later:=electionPartsGlobalAssemblyLeftLoop childCall selected nonempty rest child.cache (terms.foldl electionAVAssemblyAdd out)
      {later with rootedEffects:=child.rootedEffects++later.rootedEffects}

noncomputable def electionPartsGlobalAssemblyLoop {Other : Type} (mode : ElectionSCCSourceMode)
    (word : ElectionCFGKernelWord)
    (childCall : (selected : ElectionAVAssemblySelection word.val)→selected.val≠[]→
      ElectionPartsRuntimeState Other→ElectionPartsGlobalAssemblyReply Other) :
    List (ElectionAVAssemblySelection word.val)→ElectionPartsRuntimeState Other→FiniteWeightedTable (List Nat)→ElectionPartsGlobalAssemblyReply Other
  | [],state,out=>⟨state,[],false,some (.ok out)⟩
  | selected::rest,state,out=>
    if empty:selected.val=[] then electionPartsGlobalAssemblyLoop mode word childCall rest state out else
      let blocks:=electionPartsGlobalBlocksQuery (.explicit mode) (electionCFGKernelSelection word selected) state
      match blocks.value with
      | none=>⟨blocks.cache,blocks.rootedEffects,false,none⟩
      | some (.error error)=>⟨blocks.cache,blocks.rootedEffects,false,some (.error error)⟩
      | some (.ok table)=>
        let inner:=electionPartsGlobalAssemblyLeftLoop childCall selected empty table blocks.cache out
        match inner.value with
        | none=>⟨inner.cache,blocks.rootedEffects++inner.rootedEffects,false,none⟩
        | some (.error error)=>⟨inner.cache,blocks.rootedEffects++inner.rootedEffects,false,some (.error error)⟩
        | some (.ok nextOut)=>
          let later:=electionPartsGlobalAssemblyLoop mode word childCall rest inner.cache nextOut
          {later with rootedEffects:=blocks.rootedEffects++inner.rootedEffects++later.rootedEffects}

noncomputable def electionPartsGlobalAssemblyFinish {Other : Type} (word : List Nat) (argument : ElectionSCCBlocksModeArgument)
    (reply : ElectionPartsGlobalAssemblyReply Other) : ElectionPartsGlobalAssemblyReply Other :=
  match reply.value with
  | some (.ok table)=>
    let memo:=fun key keyArgument=>if key=word ∧ keyArgument=argument then some table else reply.cache.native.base.other.lower.memo key keyArgument
    let assembly:={reply.cache.native.base.other.lower with memo:=memo}
    let fixed:={reply.cache.native.base.other with lower:=assembly}
    let base:={reply.cache.native.base with other:=fixed}
    {reply with cache:={reply.cache with native:={reply.cache.native with base:=base}}}
  | _=>reply

noncomputable def electionPartsGlobalAssemblyRow {Other : Type} (mode : ElectionSCCSourceMode) (word : ElectionCFGKernelWord)
    (childCall : (selected : ElectionAVAssemblySelection word.val)→selected.val≠[]→
      ElectionPartsRuntimeState Other→ElectionPartsGlobalAssemblyReply Other)
    (state : ElectionPartsRuntimeState Other) : ElectionPartsGlobalAssemblyReply Other :=
  let reply:=electionPartsGlobalAssemblyLoop mode word childCall (standaloneUnlabeledMsSubs word.val).attach state []
  {reply with value:=reply.value.map (Except.map weightedTableRemoveZeros)}

noncomputable def electionPartsGlobalAssemblyQuery {Other : Type} (argument : ElectionSCCBlocksModeArgument)
    (word : ElectionCFGKernelWord) (state : ElectionPartsRuntimeState Other) : ElectionPartsGlobalAssemblyReply Other :=
  match state.native.base.other.lower.memo word.val argument with
  | some table=>⟨state,[],true,some (.ok table)⟩
  | none=>
    if _empty:word.val=[] then electionPartsGlobalAssemblyFinish word.val argument ⟨state,[],false,some (.ok [([],1)])⟩ else
      let mode:=electionSCCBlocksResolvedMode argument
      electionPartsGlobalAssemblyFinish word.val argument (electionPartsGlobalAssemblyRow mode word
        (fun selected _nonempty childState=>electionPartsGlobalAssemblyQuery (.explicit mode)
          (electionCFGKernelSub word selected.val) childState) state)
termination_by word.val.sum
decreasing_by exact election_assembly_ENTIRE_actual_remaining_strict word.val selected.val word.property.1 word.property.2 selected.property _nonempty

theorem election_PARTS_ASSEMBLY_ENTIRE_effect_update_projects_ENTIRE_ROOTED_prefixes
    {Other : Type} (reply : ElectionPartsGlobalAssemblyReply Other) (effects : List ElectionRootedCycleCacheEffect) :
    electionPartsGlobalAssemblyProjection {reply with rootedEffects:=effects}=
      {electionPartsGlobalAssemblyProjection reply with rootedEffects:=effects} := rfl

theorem election_PARTS_ASSEMBLY_ENTIRE_actual_LEFT_LOOP_preserves_ALL_shared_models_AND_projects_EVERY_actual_recursive_child_and_failure
    {Other : Type} (word : ElectionCFGKernelWord)
    (childCall : (selected : ElectionAVAssemblySelection word.val)→selected.val≠[]→ElectionPartsRuntimeState Other→ElectionPartsGlobalAssemblyReply Other)
    (nativeChild : (selected : ElectionAVAssemblySelection word.val)→selected.val≠[]→ElectionCFGJoinedAssemblyState Other→ElectionCFGJoinedAssemblyReply Other)
    (children : ∀ selected nonempty state,ElectionCFGGlobalModels state→
      ElectionCFGGlobalModels (childCall selected nonempty state).cache ∧
        electionPartsGlobalAssemblyProjection (childCall selected nonempty state)=nativeChild selected nonempty (electionPartsGlobalAssemblyView state))
    (selected : ElectionAVAssemblySelection word.val) (nonempty : selected.val≠[])
    (items : FiniteWeightedTable (List Nat)) (state : ElectionPartsRuntimeState Other)
    (models : ElectionCFGGlobalModels state) (out : FiniteWeightedTable (List Nat)) :
    ElectionCFGGlobalModels (electionPartsGlobalAssemblyLeftLoop childCall selected nonempty items state out).cache ∧
      electionPartsGlobalAssemblyProjection (electionPartsGlobalAssemblyLeftLoop childCall selected nonempty items state out)=
        electionCFGJoinedAssemblyNativeLeftLoop nativeChild selected nonempty items (electionPartsGlobalAssemblyView state) out := by
  induction items generalizing state out with
  | nil=>exact ⟨models,rfl⟩
  | cons left rest ih=>
    have child:=children selected nonempty state models
    have childValue:=congrArg ElectionCFGJoinedAssemblyReply.value child.2
    have childCache:=congrArg ElectionCFGJoinedAssemblyReply.cache child.2
    have childEffects:=congrArg ElectionCFGJoinedAssemblyReply.rootedEffects child.2
    change (childCall selected nonempty state).value=(nativeChild selected nonempty (electionPartsGlobalAssemblyView state)).value at childValue
    change electionPartsGlobalAssemblyView (childCall selected nonempty state).cache=(nativeChild selected nonempty (electionPartsGlobalAssemblyView state)).cache at childCache
    change (childCall selected nonempty state).rootedEffects=(nativeChild selected nonempty (electionPartsGlobalAssemblyView state)).rootedEffects at childEffects
    rw [electionPartsGlobalAssemblyLeftLoop,electionCFGJoinedAssemblyNativeLeftLoop,←childValue]
    cases answer:(childCall selected nonempty state).value with
    | none=>
      refine ⟨child.1,?_⟩
      change (⟨electionPartsGlobalAssemblyView (childCall selected nonempty state).cache,_,false,none⟩ : ElectionCFGJoinedAssemblyReply Other)=_
      rw [childCache,childEffects]
    | some result=>
      cases result with
      | error error=>
        refine ⟨child.1,?_⟩
        change (⟨electionPartsGlobalAssemblyView (childCall selected nonempty state).cache,_,false,some (.error error)⟩ : ElectionCFGJoinedAssemblyReply Other)=_
        rw [childCache,childEffects]
      | ok table=>
        dsimp only
        let terms:=table.map (electionAVAssemblyItem selected.val (standaloneUnlabeledMsChoice word.val selected.val) left)
        have later:=ih (childCall selected nonempty state).cache child.1 (terms.foldl electionAVAssemblyAdd out)
        have laterEffects:=congrArg ElectionCFGJoinedAssemblyReply.rootedEffects later.2
        dsimp only [electionPartsGlobalAssemblyProjection] at laterEffects
        dsimp only [terms] at later
        refine ⟨later.1,?_⟩
        rw [election_PARTS_ASSEMBLY_ENTIRE_effect_update_projects_ENTIRE_ROOTED_prefixes,later.2,laterEffects,childCache,childEffects]
        all_goals rfl

theorem election_PARTS_ASSEMBLY_ENTIRE_actual_SOURCE_SUBSET_LOOP_preserves_ALL_global_models_AND_projects_complete_nested_native_schedule
    {Other : Type} (mode : ElectionSCCSourceMode) (word : ElectionCFGKernelWord)
    (childCall : (selected : ElectionAVAssemblySelection word.val)→selected.val≠[]→ElectionPartsRuntimeState Other→ElectionPartsGlobalAssemblyReply Other)
    (nativeChild : (selected : ElectionAVAssemblySelection word.val)→selected.val≠[]→ElectionCFGJoinedAssemblyState Other→ElectionCFGJoinedAssemblyReply Other)
    (children : ∀ selected nonempty state,ElectionCFGGlobalModels state→
      ElectionCFGGlobalModels (childCall selected nonempty state).cache ∧
        electionPartsGlobalAssemblyProjection (childCall selected nonempty state)=nativeChild selected nonempty (electionPartsGlobalAssemblyView state))
    (items : List (ElectionAVAssemblySelection word.val)) (state : ElectionPartsRuntimeState Other)
    (models : ElectionCFGGlobalModels state) (out : FiniteWeightedTable (List Nat)) :
    ElectionCFGGlobalModels (electionPartsGlobalAssemblyLoop mode word childCall items state out).cache ∧
      electionPartsGlobalAssemblyProjection (electionPartsGlobalAssemblyLoop mode word childCall items state out)=
        electionCFGJoinedAssemblyNativeLoop mode word nativeChild items (electionPartsGlobalAssemblyView state) out := by
  induction items generalizing state out with
  | nil=>exact ⟨models,rfl⟩
  | cons selected rest ih=>
    rw [electionPartsGlobalAssemblyLoop,electionCFGJoinedAssemblyNativeLoop]
    by_cases empty:selected.val=[]
    · rw [dite_eq_left empty,dite_eq_left empty]
      exact ih state models out
    · rw [dite_eq_right empty,dite_eq_right empty]
      dsimp only
      let selectedWord:=electionCFGKernelSelection word selected
      let blocks:=electionPartsGlobalBlocksQuery (.explicit mode) selectedWord state
      let native:=electionCFGJoinedBlocksMemoQuery (.explicit mode) selectedWord (electionPartsGlobalBlocksView state)
      have block:=election_PARTS_BLOCKS_ENTIRE_UNFUELLED_actual_QUERY_preserves_ALL_global_models_AND_projects_whole_original_native_runtime (.explicit mode) selectedWord state models
      have fields:=election_PARTS_ASSEMBLY_ENTIRE_actual_BLOCK_CALL_projects_ENTIRE_returned_source_state_and_parent_memo (.explicit mode) selectedWord state models
      dsimp only at fields
      have blockView:(⟨(electionPartsGlobalAssemblyView state).ordinary,(electionPartsGlobalAssemblyView state).assembly.lower⟩ : ElectionCFGJoinedBlocksState Other)=electionPartsGlobalBlocksView state:=rfl
      rw [blockView,←fields.1]
      cases answer:blocks.value with
      | none=>
        refine ⟨block.1,?_⟩
        change (⟨electionPartsGlobalAssemblyView blocks.cache,_,false,none⟩ : ElectionCFGJoinedAssemblyReply Other)=_
        rw [fields.2.2,fields.2.1]
      | some result=>
        cases result with
        | error error=>
          refine ⟨block.1,?_⟩
          change (⟨electionPartsGlobalAssemblyView blocks.cache,_,false,some (.error error)⟩ : ElectionCFGJoinedAssemblyReply Other)=_
          rw [fields.2.2,fields.2.1]
        | ok table=>
          dsimp only
          have inner:=election_PARTS_ASSEMBLY_ENTIRE_actual_LEFT_LOOP_preserves_ALL_shared_models_AND_projects_EVERY_actual_recursive_child_and_failure
            word childCall nativeChild children selected empty table blocks.cache block.1 out
          have innerValue:=congrArg ElectionCFGJoinedAssemblyReply.value inner.2
          have innerCache:=congrArg ElectionCFGJoinedAssemblyReply.cache inner.2
          have innerEffects:=congrArg ElectionCFGJoinedAssemblyReply.rootedEffects inner.2
          change (electionPartsGlobalAssemblyLeftLoop childCall selected empty table blocks.cache out).value=
            (electionCFGJoinedAssemblyNativeLeftLoop nativeChild selected empty table (electionPartsGlobalAssemblyView blocks.cache) out).value at innerValue
          change electionPartsGlobalAssemblyView (electionPartsGlobalAssemblyLeftLoop childCall selected empty table blocks.cache out).cache=
            (electionCFGJoinedAssemblyNativeLeftLoop nativeChild selected empty table (electionPartsGlobalAssemblyView blocks.cache) out).cache at innerCache
          change (electionPartsGlobalAssemblyLeftLoop childCall selected empty table blocks.cache out).rootedEffects=
            (electionCFGJoinedAssemblyNativeLeftLoop nativeChild selected empty table (electionPartsGlobalAssemblyView blocks.cache) out).rootedEffects at innerEffects
          rw [←fields.2.2,←innerValue]
          cases finished:(electionPartsGlobalAssemblyLeftLoop childCall selected empty table blocks.cache out).value with
          | none=>
            refine ⟨inner.1,?_⟩
            change (⟨electionPartsGlobalAssemblyView (electionPartsGlobalAssemblyLeftLoop childCall selected empty table blocks.cache out).cache,_,false,none⟩ : ElectionCFGJoinedAssemblyReply Other)=_
            rw [innerCache,fields.2.1,innerEffects]
          | some result=>
            cases result with
            | error error=>
              refine ⟨inner.1,?_⟩
              change (⟨electionPartsGlobalAssemblyView (electionPartsGlobalAssemblyLeftLoop childCall selected empty table blocks.cache out).cache,_,false,some (.error error)⟩ : ElectionCFGJoinedAssemblyReply Other)=_
              rw [innerCache,fields.2.1,innerEffects]
            | ok nextOut=>
              dsimp only
              have later:=ih (electionPartsGlobalAssemblyLeftLoop childCall selected empty table blocks.cache out).cache inner.1 nextOut
              have laterEffects:=congrArg ElectionCFGJoinedAssemblyReply.rootedEffects later.2
              dsimp only [electionPartsGlobalAssemblyProjection] at laterEffects
              refine ⟨later.1,?_⟩
              rw [election_PARTS_ASSEMBLY_ENTIRE_effect_update_projects_ENTIRE_ROOTED_prefixes,later.2,laterEffects,fields.2.1,innerEffects,innerCache]
              all_goals rfl

theorem election_PARTS_ASSEMBLY_ENTIRE_actual_ROW_preserves_ALL_global_models_AND_projects_complete_filtered_native_dictionary
    {Other : Type} (mode : ElectionSCCSourceMode) (word : ElectionCFGKernelWord)
    (childCall : (selected : ElectionAVAssemblySelection word.val)→selected.val≠[]→ElectionPartsRuntimeState Other→ElectionPartsGlobalAssemblyReply Other)
    (nativeChild : (selected : ElectionAVAssemblySelection word.val)→selected.val≠[]→ElectionCFGJoinedAssemblyState Other→ElectionCFGJoinedAssemblyReply Other)
    (children : ∀ selected nonempty state,ElectionCFGGlobalModels state→
      ElectionCFGGlobalModels (childCall selected nonempty state).cache ∧
        electionPartsGlobalAssemblyProjection (childCall selected nonempty state)=nativeChild selected nonempty (electionPartsGlobalAssemblyView state))
    (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalModels state) :
    ElectionCFGGlobalModels (electionPartsGlobalAssemblyRow mode word childCall state).cache ∧
      electionPartsGlobalAssemblyProjection (electionPartsGlobalAssemblyRow mode word childCall state)=
        electionCFGJoinedAssemblyNativeRow mode word nativeChild (electionPartsGlobalAssemblyView state) := by
  have loop:=election_PARTS_ASSEMBLY_ENTIRE_actual_SOURCE_SUBSET_LOOP_preserves_ALL_global_models_AND_projects_complete_nested_native_schedule
    mode word childCall nativeChild children (standaloneUnlabeledMsSubs word.val).attach state models []
  have value:=congrArg ElectionCFGJoinedAssemblyReply.value loop.2
  dsimp only [electionPartsGlobalAssemblyProjection] at value
  rw [electionPartsGlobalAssemblyRow,electionCFGJoinedAssemblyNativeRow]
  dsimp only
  refine ⟨loop.1,?_⟩
  change {electionPartsGlobalAssemblyProjection (electionPartsGlobalAssemblyLoop mode word childCall (standaloneUnlabeledMsSubs word.val).attach state []) with
    value:=(electionPartsGlobalAssemblyLoop mode word childCall (standaloneUnlabeledMsSubs word.val).attach state []).value.map (Except.map weightedTableRemoveZeros)}=_
  rw [loop.2,value]
  all_goals rfl

theorem election_PARTS_ASSEMBLY_ENTIRE_actual_FINISH_projects_exact_native_success_only_raw_word_mode_store
    {Other : Type} (word : List Nat) (argument : ElectionSCCBlocksModeArgument) (reply : ElectionPartsGlobalAssemblyReply Other) :
    electionPartsGlobalAssemblyProjection (electionPartsGlobalAssemblyFinish word argument reply)=
      electionCFGJoinedAssemblyMemoFinish word argument (electionPartsGlobalAssemblyProjection reply) ∧
      (electionPartsGlobalAssemblyFinish word argument reply).cache.parts=reply.cache.parts ∧
      (electionPartsGlobalAssemblyFinish word argument reply).value=reply.value := by
  cases returned:reply.value with
  | none=>simp only [electionPartsGlobalAssemblyFinish,electionPartsGlobalAssemblyProjection,electionPartsGlobalAssemblyView,electionCFGJoinedAssemblyMemoFinish,returned,and_self]
  | some result=>cases result <;> simp only [electionPartsGlobalAssemblyFinish,electionPartsGlobalAssemblyProjection,electionPartsGlobalAssemblyView,electionCFGJoinedAssemblyMemoFinish,returned,and_self]

theorem election_PARTS_ASSEMBLY_ENTIRE_actual_success_only_FINISH_preserves_ALL_models_for_complete_original_dictionary
    {Other : Type} (word : List Nat) (argument : ElectionSCCBlocksModeArgument) (reply : ElectionPartsGlobalAssemblyReply Other)
    (models : ElectionCFGGlobalModels reply.cache)
    (correct : ∀ table,reply.value=some (.ok table)→table=electionSCCAssemblyDictionary (electionSCCBlocksResolvedMode argument) word) :
    ElectionCFGGlobalModels (electionPartsGlobalAssemblyFinish word argument reply).cache := by
  cases returned:reply.value with
  | none=>rw [electionPartsGlobalAssemblyFinish,returned];exact models
  | some result=>
    cases result with
    | error error=>rw [electionPartsGlobalAssemblyFinish,returned];exact models
    | ok table=>
      rw [electionPartsGlobalAssemblyFinish,returned]
      dsimp only
      refine ⟨⟨models.1.1,⟨⟨models.1.2.1.1,?_⟩,models.1.2.2⟩⟩,models.2⟩
      intro key keyArgument stored present
      change (if key=word ∧ keyArgument=argument then some table else reply.cache.native.base.other.lower.memo key keyArgument)=some stored at present
      by_cases same:key=word ∧ keyArgument=argument
      · rcases same with ⟨rfl,rfl⟩
        rw [ite_eq_left ⟨rfl,rfl⟩] at present
        cases Option.some.inj present
        exact correct table returned
      · rw [ite_eq_right same] at present
        exact models.1.2.1.2 key keyArgument stored present

theorem election_PARTS_ASSEMBLY_ENTIRE_UNFUELLED_actual_QUERY_preserves_ALL_global_models_AND_projects_whole_original_native_runtime
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord)
    (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalModels state) :
    ElectionCFGGlobalModels (electionPartsGlobalAssemblyQuery argument word state).cache ∧
      electionPartsGlobalAssemblyProjection (electionPartsGlobalAssemblyQuery argument word state)=
        electionCFGJoinedAssemblyMemoQuery argument word (electionPartsGlobalAssemblyView state) := by
  have native:=election_CFG_joined_ASSEMBLY_ENTIRE_UNFUELLED_QUERY_returns_complete_original_dictionary_AND_preserves_ALL_models
    argument word (electionPartsGlobalAssemblyView state) ⟨models.1.1.1.1.1,models.1.2.1⟩
  cases found:state.native.base.other.lower.memo word.val argument with
  | some table=>
    have hit:(electionPartsGlobalAssemblyView state).assembly.memo word.val argument=some table:=found
    rw [electionPartsGlobalAssemblyQuery,found,electionCFGJoinedAssemblyMemoQuery,hit]
    exact ⟨models,rfl⟩
  | none=>
    have absent:(electionPartsGlobalAssemblyView state).assembly.memo word.val argument=none:=found
    by_cases empty:word.val=[]
    · let body:ElectionPartsGlobalAssemblyReply Other:=⟨state,[],false,some (.ok [([],1)])⟩
      have finished:=election_PARTS_ASSEMBLY_ENTIRE_actual_FINISH_projects_exact_native_success_only_raw_word_mode_store word.val argument body
      have projected:electionPartsGlobalAssemblyProjection (electionPartsGlobalAssemblyFinish word.val argument body)=
          electionCFGJoinedAssemblyMemoQuery argument word (electionPartsGlobalAssemblyView state):=by
        rw [electionCFGJoinedAssemblyMemoQuery,absent,dite_eq_left empty]
        exact finished.1
      have value:(electionPartsGlobalAssemblyFinish word.val argument body).value=
          some (.ok (electionSCCAssemblyDictionary (electionSCCBlocksResolvedMode argument) word.val)):=
        (congrArg ElectionCFGJoinedAssemblyReply.value projected).trans native.2
      have correct:∀ table,body.value=some (.ok table)→table=electionSCCAssemblyDictionary (electionSCCBlocksResolvedMode argument) word.val:=by
        intro table entered
        exact Except.ok.inj (Option.some.inj ((finished.2.2.trans entered).symm.trans value))
      rw [electionPartsGlobalAssemblyQuery,found,dite_eq_left empty]
      exact ⟨election_PARTS_ASSEMBLY_ENTIRE_actual_success_only_FINISH_preserves_ALL_models_for_complete_original_dictionary word.val argument body models correct,projected⟩
    · let mode:=electionSCCBlocksResolvedMode argument
      let childCall:=fun (selected : ElectionAVAssemblySelection word.val) (_nonempty : selected.val≠[]) (childState : ElectionPartsRuntimeState Other)=>electionPartsGlobalAssemblyQuery (.explicit mode)
        (electionCFGKernelSub word selected.val) childState
      let nativeChild:=fun (selected : ElectionAVAssemblySelection word.val) (_nonempty : selected.val≠[]) (childState : ElectionCFGJoinedAssemblyState Other)=>electionCFGJoinedAssemblyMemoQuery (.explicit mode)
        (electionCFGKernelSub word selected.val) childState
      have children:∀ selected nonempty childState,ElectionCFGGlobalModels childState→
          ElectionCFGGlobalModels (childCall selected nonempty childState).cache ∧
            electionPartsGlobalAssemblyProjection (childCall selected nonempty childState)=nativeChild selected nonempty (electionPartsGlobalAssemblyView childState):=by
        intro selected nonempty childState childModels
        exact election_PARTS_ASSEMBLY_ENTIRE_UNFUELLED_actual_QUERY_preserves_ALL_global_models_AND_projects_whole_original_native_runtime
          (.explicit mode) (electionCFGKernelSub word selected.val) childState childModels
      have row:=election_PARTS_ASSEMBLY_ENTIRE_actual_ROW_preserves_ALL_global_models_AND_projects_complete_filtered_native_dictionary
        mode word childCall nativeChild children state models
      let body:=electionPartsGlobalAssemblyRow mode word childCall state
      have finished:=election_PARTS_ASSEMBLY_ENTIRE_actual_FINISH_projects_exact_native_success_only_raw_word_mode_store word.val argument body
      have projected:electionPartsGlobalAssemblyProjection (electionPartsGlobalAssemblyFinish word.val argument body)=
          electionCFGJoinedAssemblyMemoQuery argument word (electionPartsGlobalAssemblyView state):=by
        rw [finished.1,row.2,electionCFGJoinedAssemblyMemoQuery,absent,dite_eq_right empty]
      have value:(electionPartsGlobalAssemblyFinish word.val argument body).value=
          some (.ok (electionSCCAssemblyDictionary (electionSCCBlocksResolvedMode argument) word.val)):=
        (congrArg ElectionCFGJoinedAssemblyReply.value projected).trans native.2
      have correct:∀ table,body.value=some (.ok table)→table=electionSCCAssemblyDictionary (electionSCCBlocksResolvedMode argument) word.val:=by
        intro table entered
        exact Except.ok.inj (Option.some.inj ((finished.2.2.trans entered).symm.trans value))
      rw [electionPartsGlobalAssemblyQuery,found,dite_eq_right empty]
      exact ⟨election_PARTS_ASSEMBLY_ENTIRE_actual_success_only_FINISH_preserves_ALL_models_for_complete_original_dictionary word.val argument body row.1 correct,projected⟩
termination_by word.val.sum
decreasing_by exact election_assembly_ENTIRE_actual_remaining_strict word.val selected.val word.property.1 word.property.2 selected.property nonempty


def electionPartsGlobalAssemblyFrame {Other : Type} (state : ElectionPartsRuntimeState Other) :=
  (state.native.base.memo,state.native.memo,state.native.base.other.memo)

theorem election_PARTS_ASSEMBLY_ENTIRE_actual_BLOCK_QUERY_preserves_G2_G3_and_fixed_namespaces_even_on_FAILURES
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord) (state : ElectionPartsRuntimeState Other) :
    electionPartsGlobalAssemblyFrame (electionPartsGlobalBlocksQuery argument word state).cache=electionPartsGlobalAssemblyFrame state :=
  congrArg (fun frame=>(frame.1,frame.2.1,frame.2.2.1))
    (election_PARTS_BLOCKS_ENTIRE_UNFUELLED_actual_QUERY_retains_ENTIRE_G2_G3_and_parent_namespaces_even_on_FAILURES argument word state)

theorem election_PARTS_ASSEMBLY_ENTIRE_actual_LEFT_LOOP_preserves_ALL_parent_namespaces_even_on_child_FAILURES
    {Other : Type} (word : ElectionCFGKernelWord)
    (childCall : (selected : ElectionAVAssemblySelection word.val)→selected.val≠[]→ElectionPartsRuntimeState Other→ElectionPartsGlobalAssemblyReply Other)
    (children : ∀ selected nonempty state,electionPartsGlobalAssemblyFrame (childCall selected nonempty state).cache=electionPartsGlobalAssemblyFrame state)
    (selected : ElectionAVAssemblySelection word.val) (nonempty : selected.val≠[])
    (items : FiniteWeightedTable (List Nat)) (state : ElectionPartsRuntimeState Other) (out : FiniteWeightedTable (List Nat)) :
    electionPartsGlobalAssemblyFrame (electionPartsGlobalAssemblyLeftLoop childCall selected nonempty items state out).cache=electionPartsGlobalAssemblyFrame state := by
  induction items generalizing state out with
  | nil=>rfl
  | cons left rest ih=>
    rw [electionPartsGlobalAssemblyLeftLoop]
    have child:=children selected nonempty state
    cases returned:(childCall selected nonempty state).value with
    | none=>exact child
    | some result=>
      cases result with
      | error error=>exact child
      | ok table=>exact (ih (childCall selected nonempty state).cache _).trans child

theorem election_PARTS_ASSEMBLY_ENTIRE_actual_SOURCE_SUBSET_LOOP_preserves_ALL_parent_namespaces_even_on_BLOCK_and_recursive_FAILURES
    {Other : Type} (mode : ElectionSCCSourceMode) (word : ElectionCFGKernelWord)
    (childCall : (selected : ElectionAVAssemblySelection word.val)→selected.val≠[]→ElectionPartsRuntimeState Other→ElectionPartsGlobalAssemblyReply Other)
    (children : ∀ selected nonempty state,electionPartsGlobalAssemblyFrame (childCall selected nonempty state).cache=electionPartsGlobalAssemblyFrame state)
    (items : List (ElectionAVAssemblySelection word.val)) (state : ElectionPartsRuntimeState Other) (out : FiniteWeightedTable (List Nat)) :
    electionPartsGlobalAssemblyFrame (electionPartsGlobalAssemblyLoop mode word childCall items state out).cache=electionPartsGlobalAssemblyFrame state := by
  induction items generalizing state out with
  | nil=>rfl
  | cons selected rest ih=>
    rw [electionPartsGlobalAssemblyLoop]
    by_cases empty:selected.val=[]
    · rw [dite_eq_left empty]
      exact ih state out
    · rw [dite_eq_right empty]
      dsimp only
      let blocks:=electionPartsGlobalBlocksQuery (.explicit mode) (electionCFGKernelSelection word selected) state
      have block:=election_PARTS_ASSEMBLY_ENTIRE_actual_BLOCK_QUERY_preserves_G2_G3_and_fixed_namespaces_even_on_FAILURES
        (.explicit mode) (electionCFGKernelSelection word selected) state
      cases returned:blocks.value with
      | none=>exact block
      | some result=>
        cases result with
        | error error=>exact block
        | ok table=>
          dsimp only
          have inner:=election_PARTS_ASSEMBLY_ENTIRE_actual_LEFT_LOOP_preserves_ALL_parent_namespaces_even_on_child_FAILURES
            word childCall children selected empty table blocks.cache out
          cases finished:(electionPartsGlobalAssemblyLeftLoop childCall selected empty table blocks.cache out).value with
          | none=>exact inner.trans block
          | some result=>
            cases result with
            | error error=>exact inner.trans block
            | ok nextOut=>exact (ih (electionPartsGlobalAssemblyLeftLoop childCall selected empty table blocks.cache out).cache nextOut).trans (inner.trans block)

theorem election_PARTS_ASSEMBLY_ENTIRE_actual_FINISH_preserves_G2_G3_and_fixed_namespaces
    {Other : Type} (word : List Nat) (argument : ElectionSCCBlocksModeArgument) (reply : ElectionPartsGlobalAssemblyReply Other) :
    electionPartsGlobalAssemblyFrame (electionPartsGlobalAssemblyFinish word argument reply).cache=electionPartsGlobalAssemblyFrame reply.cache := by
  cases returned:reply.value with
  | none=>rw [electionPartsGlobalAssemblyFinish,returned]
  | some result=>cases result <;> rw [electionPartsGlobalAssemblyFinish,returned] <;> rfl

theorem election_PARTS_ASSEMBLY_ENTIRE_UNFUELLED_actual_QUERY_preserves_G2_G3_and_fixed_namespaces_without_model_or_success_premise
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord) (state : ElectionPartsRuntimeState Other) :
    electionPartsGlobalAssemblyFrame (electionPartsGlobalAssemblyQuery argument word state).cache=electionPartsGlobalAssemblyFrame state := by
  rw [electionPartsGlobalAssemblyQuery]
  cases found:state.native.base.other.lower.memo word.val argument with
  | some table=>rfl
  | none=>
    dsimp only
    by_cases empty:word.val=[]
    · rw [dite_eq_left empty]
      exact election_PARTS_ASSEMBLY_ENTIRE_actual_FINISH_preserves_G2_G3_and_fixed_namespaces _ _ _
    · rw [dite_eq_right empty]
      exact (election_PARTS_ASSEMBLY_ENTIRE_actual_FINISH_preserves_G2_G3_and_fixed_namespaces _ _ _).trans
        (election_PARTS_ASSEMBLY_ENTIRE_actual_SOURCE_SUBSET_LOOP_preserves_ALL_parent_namespaces_even_on_BLOCK_and_recursive_FAILURES
          (electionSCCBlocksResolvedMode argument) word _ (fun selected nonempty childState=>
            election_PARTS_ASSEMBLY_ENTIRE_UNFUELLED_actual_QUERY_preserves_G2_G3_and_fixed_namespaces_without_model_or_success_premise
              (.explicit (electionSCCBlocksResolvedMode argument)) (electionCFGKernelSub word selected.val) childState)
          (standaloneUnlabeledMsSubs word.val).attach state [])
termination_by word.val.sum
decreasing_by exact election_assembly_ENTIRE_actual_remaining_strict word.val selected.val word.property.1 word.property.2 selected.property nonempty

theorem election_PARTS_ASSEMBLY_ENTIRE_actual_raw_word_mode_HIT_skips_ALL_BLOCK_source_recursive_and_PARTS_calls_with_identical_complete_global_state
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord) (state : ElectionPartsRuntimeState Other)
    (table : FiniteWeightedTable (List Nat)) (found : state.native.base.other.lower.memo word.val argument=some table) :
    electionPartsGlobalAssemblyQuery argument word state=⟨state,[],true,some (.ok table)⟩ := by
  rw [electionPartsGlobalAssemblyQuery,found]

theorem election_PARTS_ASSEMBLY_ENTIRE_UNFUELLED_actual_QUERY_COUNTS_complete_original_PHYSICAL_mixed_stock_ALL_inventories_AND_returns_ALL_models_store_hit_and_ROOTED_replay
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord)
    (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalModels state) :
    let reply:=electionPartsGlobalAssemblyQuery argument word state
    ∃ table,reply.value=some (.ok table) ∧ (table.map Prod.fst).Nodup ∧
      (∀ entry,entry∈table→(∀ n∈entry.fst,0<n) ∧ entry.fst.Pairwise (·≤·)) ∧
      (∀ inventory,weightedTableObservation table (electionSourceInventoryObservation inventory)=
        electionModeMixedAssemblyWordStock (electionSCCSourcePhysicalMode (electionSCCBlocksResolvedMode argument)) word.val inventory) ∧
      ElectionCFGGlobalModels reply.cache ∧ ElectionCFGOriginalG3CacheModels reply.cache.native ∧
      electionPartsGlobalAssemblyFrame reply.cache=electionPartsGlobalAssemblyFrame state ∧
      reply.cache.native.base.other.lower.memo word.val argument=some table ∧
      electionPartsGlobalAssemblyQuery argument word reply.cache=⟨reply.cache,[],true,some (.ok table)⟩ ∧
      reply.rootedEffects.foldl electionRootedCycleCacheApplyEffect state.native.base.other.lower.lower.source.everySource.lower.lower.rooted=
        reply.cache.native.base.other.lower.lower.source.everySource.lower.lower.rooted := by
  have projected:=election_PARTS_ASSEMBLY_ENTIRE_UNFUELLED_actual_QUERY_preserves_ALL_global_models_AND_projects_whole_original_native_runtime argument word state models
  have native:=election_CFG_joined_ASSEMBLY_ENTIRE_UNFUELLED_QUERY_returns_complete_original_dictionary_AND_preserves_ALL_models
    argument word (electionPartsGlobalAssemblyView state) ⟨models.1.1.1.1.1,models.1.2.1⟩
  let table:=electionSCCAssemblyDictionary (electionSCCBlocksResolvedMode argument) word.val
  have value:(electionPartsGlobalAssemblyQuery argument word state).value=some (.ok table):=
    (congrArg ElectionCFGJoinedAssemblyReply.value projected.2).trans native.2
  have cache:=congrArg ElectionCFGJoinedAssemblyReply.cache projected.2
  change electionPartsGlobalAssemblyView (electionPartsGlobalAssemblyQuery argument word state).cache=
    (electionCFGJoinedAssemblyMemoQuery argument word (electionPartsGlobalAssemblyView state)).cache at cache
  have storeNative:=election_CFG_joined_ASSEMBLY_ENTIRE_actual_success_STORES_same_table_at_exact_raw_word_mode_key
    argument word (electionPartsGlobalAssemblyView state) models.1.1.1.1.1 table native.2
  have store:(electionPartsGlobalAssemblyQuery argument word state).cache.native.base.other.lower.memo word.val argument=some table:=by
    change (electionPartsGlobalAssemblyView (electionPartsGlobalAssemblyQuery argument word state).cache).assembly.memo word.val argument=some table
    rw [cache]
    exact storeNative
  refine ⟨table,value,election_BOTH_MODE_assembly_dictionary_evaluate_ENTIRE_unique_keys _ _,
    election_BOTH_MODE_assembly_dictionary_evaluate_ENTIRE_key_alphabet _ _,?_,projected.1,
    election_CFG_G3_ENTIRE_coupled_literal_models_DERIVE_ALL_stored_original_PHYSICAL_cache_models _ projected.1.1.1,
    election_PARTS_ASSEMBLY_ENTIRE_UNFUELLED_actual_QUERY_preserves_G2_G3_and_fixed_namespaces_without_model_or_success_premise argument word state,
    store,election_PARTS_ASSEMBLY_ENTIRE_actual_raw_word_mode_HIT_skips_ALL_BLOCK_source_recursive_and_PARTS_calls_with_identical_complete_global_state argument word _ table store,?_⟩
  · exact election_BOTH_MODE_assembly_dictionary_evaluate_ENTIRE_original_stock _ word.val word.property.1 word.property.2
  · have effects:=congrArg ElectionCFGJoinedAssemblyReply.rootedEffects projected.2
    change (electionPartsGlobalAssemblyQuery argument word state).rootedEffects=
      (electionCFGJoinedAssemblyMemoQuery argument word (electionPartsGlobalAssemblyView state)).rootedEffects at effects
    rw [effects]
    change _=electionCFGJoinedAssemblyRooted (electionPartsGlobalAssemblyView (electionPartsGlobalAssemblyQuery argument word state).cache)
    rw [cache]
    exact (election_CFG_joined_ASSEMBLY_ENTIRE_UNFUELLED_QUERY_ROOTED_replay_to_actual_returned_store_including_FAILURES
      argument word (electionPartsGlobalAssemblyView state) models.1.1.1.1.1).2


def electionPartsGlobalFixedView {Other : Type} (state : ElectionPartsRuntimeState Other) : ElectionCFGJoinedFixedState Other :=
  ⟨state.native.base.ordinary,state.native.base.other⟩

structure ElectionPartsGlobalFixedReply (Other : Type) where
  cache : ElectionPartsRuntimeState Other
  rootedEffects : List ElectionRootedCycleCacheEffect
  cacheHit : Bool
  value : Option (Except ElectionAVSourceFixedError Int)

def electionPartsGlobalFixedProjection {Other : Type} (reply : ElectionPartsGlobalFixedReply Other) : ElectionCFGJoinedFixedReply Other :=
  ⟨electionPartsGlobalFixedView reply.cache,reply.rootedEffects,reply.cacheHit,reply.value⟩

theorem election_PARTS_FIXED_ENTIRE_actual_ASSEMBLY_CALL_projects_ENTIRE_returned_state_and_parent_fixed_memo
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord)
    (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalModels state) :
    let reply:=electionPartsGlobalAssemblyQuery argument word state
    let native:=electionCFGJoinedAssemblyMemoQuery argument word (electionPartsGlobalAssemblyView state)
    reply.value=native.value ∧ reply.rootedEffects=native.rootedEffects ∧
      electionPartsGlobalFixedView reply.cache=
        ⟨native.cache.ordinary,{(electionPartsGlobalFixedView state).fixed with lower:=native.cache.assembly}⟩ := by
  have projected:=election_PARTS_ASSEMBLY_ENTIRE_UNFUELLED_actual_QUERY_preserves_ALL_global_models_AND_projects_whole_original_native_runtime argument word state models
  have stateEqual:=congrArg ElectionCFGJoinedAssemblyReply.cache projected.2
  have ordinary:=congrArg ElectionCFGJoinedAssemblyState.ordinary stateEqual
  have assembly:=congrArg ElectionCFGJoinedAssemblyState.assembly stateEqual
  dsimp only [electionPartsGlobalAssemblyProjection] at ordinary assembly
  have memo:=congrArg (fun frame=>frame.2.2)
    (election_PARTS_ASSEMBLY_ENTIRE_UNFUELLED_actual_QUERY_preserves_G2_G3_and_fixed_namespaces_without_model_or_success_premise argument word state)
  dsimp only
  refine ⟨congrArg ElectionCFGJoinedAssemblyReply.value projected.2,congrArg ElectionCFGJoinedAssemblyReply.rootedEffects projected.2,?_⟩
  change (⟨(electionPartsGlobalAssemblyView (electionPartsGlobalAssemblyQuery argument word state).cache).ordinary,
    ⟨(electionPartsGlobalAssemblyView (electionPartsGlobalAssemblyQuery argument word state).cache).assembly,
      (electionPartsGlobalAssemblyQuery argument word state).cache.native.base.other.memo⟩⟩ : ElectionCFGJoinedFixedState Other)=_
  change (electionPartsGlobalAssemblyQuery argument word state).cache.native.base.other.memo=state.native.base.other.memo at memo
  rw [ordinary,assembly,memo]
  all_goals rfl

noncomputable def electionPartsGlobalFixedFinish {Other : Type} (word : List Nat) (argument : ElectionSCCBlocksModeArgument)
    (reply : ElectionPartsGlobalFixedReply Other) : ElectionPartsGlobalFixedReply Other :=
  match reply.value with
  | some (.ok count)=>
    let memo:=fun key keyArgument=>if key=word ∧ keyArgument=argument then some count else reply.cache.native.base.other.memo key keyArgument
    let fixed:={reply.cache.native.base.other with memo:=memo}
    let base:={reply.cache.native.base with other:=fixed}
    {reply with cache:={reply.cache with native:={reply.cache.native with base:=base}}}
  | _=>reply

noncomputable def electionPartsGlobalFixedQuery {Other : Type} (argument : ElectionSCCBlocksModeArgument)
    (word : ElectionCFGKernelWord) (state : ElectionPartsRuntimeState Other) : ElectionPartsGlobalFixedReply Other :=
  match state.native.base.other.memo word.val argument with
  | some count=>⟨state,[],true,some (.ok count)⟩
  | none=>
    let assembly:=electionPartsGlobalAssemblyQuery (.explicit (electionSCCBlocksResolvedMode argument)) word state
    electionPartsGlobalFixedFinish word.val argument
      ⟨assembly.cache,assembly.rootedEffects,false,assembly.value.map (Except.map (fun table=>(table.map Prod.snd).sum))⟩

theorem election_PARTS_FIXED_ENTIRE_actual_FINISH_projects_exact_native_success_only_raw_word_mode_store
    {Other : Type} (word : List Nat) (argument : ElectionSCCBlocksModeArgument) (reply : ElectionPartsGlobalFixedReply Other) :
    electionPartsGlobalFixedProjection (electionPartsGlobalFixedFinish word argument reply)=
      electionCFGJoinedFixedMemoFinish word argument (electionPartsGlobalFixedProjection reply) ∧
      (electionPartsGlobalFixedFinish word argument reply).cache.parts=reply.cache.parts ∧
      (electionPartsGlobalFixedFinish word argument reply).value=reply.value := by
  cases returned:reply.value with
  | none=>simp only [electionPartsGlobalFixedFinish,electionPartsGlobalFixedProjection,electionPartsGlobalFixedView,electionCFGJoinedFixedMemoFinish,returned,and_self]
  | some result=>cases result <;> simp only [electionPartsGlobalFixedFinish,electionPartsGlobalFixedProjection,electionPartsGlobalFixedView,electionCFGJoinedFixedMemoFinish,returned,and_self]

theorem election_PARTS_FIXED_ENTIRE_actual_success_only_FINISH_preserves_ALL_models_for_complete_original_count
    {Other : Type} (word : List Nat) (argument : ElectionSCCBlocksModeArgument) (reply : ElectionPartsGlobalFixedReply Other)
    (models : ElectionCFGGlobalModels reply.cache)
    (correct : ∀ count,reply.value=some (.ok count)→count=electionSCCFixedDictionary (electionSCCBlocksResolvedMode argument) word) :
    ElectionCFGGlobalModels (electionPartsGlobalFixedFinish word argument reply).cache := by
  cases returned:reply.value with
  | none=>rw [electionPartsGlobalFixedFinish,returned];exact models
  | some result=>
    cases result with
    | error error=>rw [electionPartsGlobalFixedFinish,returned];exact models
    | ok count=>
      rw [electionPartsGlobalFixedFinish,returned]
      dsimp only
      refine ⟨⟨models.1.1,⟨models.1.2.1,?_⟩⟩,models.2⟩
      intro key keyArgument stored present
      change (if key=word ∧ keyArgument=argument then some count else reply.cache.native.base.other.memo key keyArgument)=some stored at present
      by_cases same:key=word ∧ keyArgument=argument
      · rcases same with ⟨rfl,rfl⟩
        rw [ite_eq_left ⟨rfl,rfl⟩] at present
        cases Option.some.inj present
        exact correct count returned
      · rw [ite_eq_right same] at present
        exact models.1.2.2 key keyArgument stored present

theorem election_PARTS_FIXED_ENTIRE_actual_QUERY_preserves_ALL_global_models_AND_projects_complete_original_native_SUM_caller_including_FAILURES
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord)
    (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalModels state) :
    ElectionCFGGlobalModels (electionPartsGlobalFixedQuery argument word state).cache ∧
      electionPartsGlobalFixedProjection (electionPartsGlobalFixedQuery argument word state)=
        electionCFGJoinedFixedMemoQuery argument word (electionPartsGlobalFixedView state) := by
  have native:=election_CFG_joined_FIXED_ENTIRE_QUERY_RETURNS_original_full_dictionary_SUM_AND_preserves_ALL_coupled_models
    argument word (electionPartsGlobalFixedView state) ⟨models.1.1.1.1.1,models.1.2⟩
  cases found:state.native.base.other.memo word.val argument with
  | some count=>
    have hit:(electionPartsGlobalFixedView state).fixed.memo word.val argument=some count:=found
    rw [electionPartsGlobalFixedQuery,found,electionCFGJoinedFixedMemoQuery,hit]
    exact ⟨models,rfl⟩
  | none=>
    have absent:(electionPartsGlobalFixedView state).fixed.memo word.val argument=none:=found
    let source:=electionPartsGlobalAssemblyQuery (.explicit (electionSCCBlocksResolvedMode argument)) word state
    have assembly:=election_PARTS_ASSEMBLY_ENTIRE_UNFUELLED_actual_QUERY_preserves_ALL_global_models_AND_projects_whole_original_native_runtime
      (.explicit (electionSCCBlocksResolvedMode argument)) word state models
    have fields:=election_PARTS_FIXED_ENTIRE_actual_ASSEMBLY_CALL_projects_ENTIRE_returned_state_and_parent_fixed_memo
      (.explicit (electionSCCBlocksResolvedMode argument)) word state models
    dsimp only at fields
    let body:ElectionPartsGlobalFixedReply Other:=⟨source.cache,source.rootedEffects,false,
      source.value.map (Except.map (fun table=>(table.map Prod.snd).sum))⟩
    have finished:=election_PARTS_FIXED_ENTIRE_actual_FINISH_projects_exact_native_success_only_raw_word_mode_store word.val argument body
    have projected:electionPartsGlobalFixedProjection (electionPartsGlobalFixedFinish word.val argument body)=
        electionCFGJoinedFixedMemoQuery argument word (electionPartsGlobalFixedView state):=by
      rw [finished.1,electionCFGJoinedFixedMemoQuery,absent]
      dsimp only
      change electionCFGJoinedFixedMemoFinish word.val argument
        (⟨electionPartsGlobalFixedView source.cache,source.rootedEffects,false,
          source.value.map (Except.map (fun table=>(table.map Prod.snd).sum))⟩ : ElectionCFGJoinedFixedReply Other)=_
      rw [fields.2.2,fields.2.1,fields.1]
      all_goals rfl
    have value:(electionPartsGlobalFixedFinish word.val argument body).value=
        some (.ok (electionSCCFixedDictionary (electionSCCBlocksResolvedMode argument) word.val)):=
      (congrArg ElectionCFGJoinedFixedReply.value projected).trans native.2
    have correct:∀ count,body.value=some (.ok count)→count=electionSCCFixedDictionary (electionSCCBlocksResolvedMode argument) word.val:=by
      intro count entered
      exact Except.ok.inj (Option.some.inj ((finished.2.2.trans entered).symm.trans value))
    rw [electionPartsGlobalFixedQuery,found]
    exact ⟨election_PARTS_FIXED_ENTIRE_actual_success_only_FINISH_preserves_ALL_models_for_complete_original_count word.val argument body assembly.1 correct,projected⟩

def electionPartsGlobalFixedFrame {Other : Type} (state : ElectionPartsRuntimeState Other) :=
  (state.native.base.memo,state.native.memo)

theorem election_PARTS_FIXED_ENTIRE_actual_FINISH_preserves_BOTH_G2_G3_namespaces
    {Other : Type} (word : List Nat) (argument : ElectionSCCBlocksModeArgument) (reply : ElectionPartsGlobalFixedReply Other) :
    electionPartsGlobalFixedFrame (electionPartsGlobalFixedFinish word argument reply).cache=electionPartsGlobalFixedFrame reply.cache := by
  cases returned:reply.value with
  | none=>rw [electionPartsGlobalFixedFinish,returned]
  | some result=>cases result <;> rw [electionPartsGlobalFixedFinish,returned] <;> rfl

theorem election_PARTS_FIXED_ENTIRE_actual_QUERY_preserves_BOTH_G2_G3_namespaces_without_model_or_success_premise
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord) (state : ElectionPartsRuntimeState Other) :
    electionPartsGlobalFixedFrame (electionPartsGlobalFixedQuery argument word state).cache=electionPartsGlobalFixedFrame state := by
  rw [electionPartsGlobalFixedQuery]
  cases found:state.native.base.other.memo word.val argument with
  | some count=>rfl
  | none=>
    dsimp only
    exact (election_PARTS_FIXED_ENTIRE_actual_FINISH_preserves_BOTH_G2_G3_namespaces _ _ _).trans
      (congrArg (fun frame=>(frame.1,frame.2.1))
        (election_PARTS_ASSEMBLY_ENTIRE_UNFUELLED_actual_QUERY_preserves_G2_G3_and_fixed_namespaces_without_model_or_success_premise
          (.explicit (electionSCCBlocksResolvedMode argument)) word state))

theorem election_PARTS_FIXED_ENTIRE_actual_raw_word_mode_HIT_skips_ALL_ASSEMBLY_BLOCK_source_and_PARTS_calls_with_identical_complete_global_state
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord) (state : ElectionPartsRuntimeState Other)
    (count : Int) (found : state.native.base.other.memo word.val argument=some count) :
    electionPartsGlobalFixedQuery argument word state=⟨state,[],true,some (.ok count)⟩ := by
  rw [electionPartsGlobalFixedQuery,found]

theorem election_PARTS_FIXED_ENTIRE_actual_QUERY_RETURNS_complete_original_fixed_GRAPH_dictionary_SUM_AND_ALL_models_store_hit_and_ROOTED_replay
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord)
    (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalModels state) :
    let reply:=electionPartsGlobalFixedQuery argument word state
    let count:=electionSCCFixedDictionary (electionSCCBlocksResolvedMode argument) word.val
    reply.value=some (.ok count) ∧ ElectionCFGGlobalModels reply.cache ∧ ElectionCFGOriginalG3CacheModels reply.cache.native ∧
      electionPartsGlobalFixedFrame reply.cache=electionPartsGlobalFixedFrame state ∧
      reply.cache.native.base.other.memo word.val argument=some count ∧
      electionPartsGlobalFixedQuery argument word reply.cache=⟨reply.cache,[],true,some (.ok count)⟩ ∧
      reply.rootedEffects.foldl electionRootedCycleCacheApplyEffect state.native.base.other.lower.lower.source.everySource.lower.lower.rooted=
        reply.cache.native.base.other.lower.lower.source.everySource.lower.lower.rooted := by
  have projected:=election_PARTS_FIXED_ENTIRE_actual_QUERY_preserves_ALL_global_models_AND_projects_complete_original_native_SUM_caller_including_FAILURES argument word state models
  have native:=election_CFG_joined_FIXED_ENTIRE_QUERY_RETURNS_original_full_dictionary_SUM_AND_preserves_ALL_coupled_models
    argument word (electionPartsGlobalFixedView state) ⟨models.1.1.1.1.1,models.1.2⟩
  have value:(electionPartsGlobalFixedQuery argument word state).value=
      some (.ok (electionSCCFixedDictionary (electionSCCBlocksResolvedMode argument) word.val)):=
    (congrArg ElectionCFGJoinedFixedReply.value projected.2).trans native.2
  have cache:=congrArg ElectionCFGJoinedFixedReply.cache projected.2
  change electionPartsGlobalFixedView (electionPartsGlobalFixedQuery argument word state).cache=
    (electionCFGJoinedFixedMemoQuery argument word (electionPartsGlobalFixedView state)).cache at cache
  have storeNative:=election_CFG_joined_FIXED_ENTIRE_success_STORES_count_at_exact_raw_word_mode_key
    argument word (electionPartsGlobalFixedView state) models.1.1.1.1.1 _ native.2
  have store:(electionPartsGlobalFixedQuery argument word state).cache.native.base.other.memo word.val argument=
      some (electionSCCFixedDictionary (electionSCCBlocksResolvedMode argument) word.val):=by
    change (electionPartsGlobalFixedView (electionPartsGlobalFixedQuery argument word state).cache).fixed.memo word.val argument=_
    rw [cache]
    exact storeNative
  refine ⟨value,projected.1,election_CFG_G3_ENTIRE_coupled_literal_models_DERIVE_ALL_stored_original_PHYSICAL_cache_models _ projected.1.1.1,
    election_PARTS_FIXED_ENTIRE_actual_QUERY_preserves_BOTH_G2_G3_namespaces_without_model_or_success_premise argument word state,
    store,election_PARTS_FIXED_ENTIRE_actual_raw_word_mode_HIT_skips_ALL_ASSEMBLY_BLOCK_source_and_PARTS_calls_with_identical_complete_global_state argument word _ _ store,?_⟩
  have effects:=congrArg ElectionCFGJoinedFixedReply.rootedEffects projected.2
  change (electionPartsGlobalFixedQuery argument word state).rootedEffects=
    (electionCFGJoinedFixedMemoQuery argument word (electionPartsGlobalFixedView state)).rootedEffects at effects
  rw [effects]
  change _=electionCFGJoinedFixedRooted (electionPartsGlobalFixedView (electionPartsGlobalFixedQuery argument word state).cache)
  rw [cache]
  exact election_CFG_joined_FIXED_ENTIRE_QUERY_ROOTED_effects_execute_to_returned_actual_store_including_FAILURES
    argument word (electionPartsGlobalFixedView state) models.1.1.1.1.1


inductive ElectionPartsAssemblyFixedRequest where
  | lower (request : ElectionPartsBlocksRequest)
  | assembly (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord)
  | fixed (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord)

noncomputable def electionPartsAssemblyFixedStep {Other : Type} (state : ElectionPartsRuntimeState Other) :
    ElectionPartsAssemblyFixedRequest→ElectionPartsRuntimeState Other
  | .lower request=>electionPartsBlocksStep state request
  | .assembly argument word=>(electionPartsGlobalAssemblyQuery argument word state).cache
  | .fixed argument word=>(electionPartsGlobalFixedQuery argument word state).cache

theorem election_PARTS_ASSEMBLY_FIXED_ENTIRE_actual_CFG_source_clear_BLOCK_ASSEMBLY_FIXED_STEP_preserves_ALL_shared_models
    {Other : Type} (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalModels state)
    (request : ElectionPartsAssemblyFixedRequest) : ElectionCFGGlobalModels (electionPartsAssemblyFixedStep state request) := by
  cases request with
  | lower request=>exact election_PARTS_BLOCKS_ENTIRE_actual_CFG_source_helpers_clear_and_recursive_BLOCK_STEP_preserves_ALL_shared_models state models request
  | assembly argument word=>exact (election_PARTS_ASSEMBLY_ENTIRE_UNFUELLED_actual_QUERY_preserves_ALL_global_models_AND_projects_whole_original_native_runtime argument word state models).1
  | fixed argument word=>exact (election_PARTS_FIXED_ENTIRE_actual_QUERY_preserves_ALL_global_models_AND_projects_complete_original_native_SUM_caller_including_FAILURES argument word state models).1

noncomputable def electionPartsAssemblyFixedHistory {Other : Type} (requests : List ElectionPartsAssemblyFixedRequest) : ElectionPartsRuntimeState Other :=
  requests.foldl electionPartsAssemblyFixedStep electionCFGGlobalCold

theorem election_PARTS_ASSEMBLY_FIXED_ENTIRE_ANY_COLD_CFG_source_clear_BLOCK_ASSEMBLY_FIXED_HISTORY_DERIVES_ALL_shared_models
    {Other : Type} (requests : List ElectionPartsAssemblyFixedRequest) : ElectionCFGGlobalModels (electionPartsAssemblyFixedHistory (Other:=Other) requests) := by
  have loop:∀ (items : List ElectionPartsAssemblyFixedRequest) (state : ElectionPartsRuntimeState Other),
      ElectionCFGGlobalModels state→ElectionCFGGlobalModels (items.foldl electionPartsAssemblyFixedStep state):=by
    intro items
    induction items with
    | nil=>intro state models;exact models
    | cons item rest ih=>
      intro state models
      exact ih _ (election_PARTS_ASSEMBLY_FIXED_ENTIRE_actual_CFG_source_clear_BLOCK_ASSEMBLY_FIXED_STEP_preserves_ALL_shared_models state models item)
  exact loop requests _ (election_CFG_GLOBAL_ENTIRE_ANY_COLD_actual_CFG_API_private_and_PARTS_clear_history_DERIVES_ALL_models (Other:=Other) [])

theorem election_PARTS_ASSEMBLY_ENTIRE_UNFUELLED_actual_QUERY_AFTER_ANY_COLD_CFG_SOURCE_clear_BLOCK_ASSEMBLY_FIXED_history_COUNTS_ALL_original_PHYSICAL_mixed_inventories_AND_returns_ALL_global_stores_and_ROOTED_effects
    {Other : Type} (requests : List ElectionPartsAssemblyFixedRequest) (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord) :
    let state:=electionPartsAssemblyFixedHistory (Other:=Other) requests
    let reply:=electionPartsGlobalAssemblyQuery argument word state
    ∃ table,reply.value=some (.ok table) ∧ (table.map Prod.fst).Nodup ∧
      (∀ entry,entry∈table→(∀ n∈entry.fst,0<n) ∧ entry.fst.Pairwise (·≤·)) ∧
      (∀ inventory,weightedTableObservation table (electionSourceInventoryObservation inventory)=
        electionModeMixedAssemblyWordStock (electionSCCSourcePhysicalMode (electionSCCBlocksResolvedMode argument)) word.val inventory) ∧
      ElectionCFGGlobalModels reply.cache ∧ ElectionCFGOriginalG3CacheModels reply.cache.native ∧
      electionPartsGlobalAssemblyFrame reply.cache=electionPartsGlobalAssemblyFrame state ∧
      reply.cache.native.base.other.lower.memo word.val argument=some table ∧
      electionPartsGlobalAssemblyQuery argument word reply.cache=⟨reply.cache,[],true,some (.ok table)⟩ ∧
      reply.rootedEffects.foldl electionRootedCycleCacheApplyEffect state.native.base.other.lower.lower.source.everySource.lower.lower.rooted=
        reply.cache.native.base.other.lower.lower.source.everySource.lower.lower.rooted := by
  exact election_PARTS_ASSEMBLY_ENTIRE_UNFUELLED_actual_QUERY_COUNTS_complete_original_PHYSICAL_mixed_stock_ALL_inventories_AND_returns_ALL_models_store_hit_and_ROOTED_replay
    argument word _ (election_PARTS_ASSEMBLY_FIXED_ENTIRE_ANY_COLD_CFG_source_clear_BLOCK_ASSEMBLY_FIXED_HISTORY_DERIVES_ALL_shared_models (Other:=Other) requests)

/-- Every physical vertex set and permutation supplies its actual cycle word;
the full fixed-graph count and all cache models are derived from cold execution. -/
theorem election_PARTS_FIXED_ENTIRE_actual_QUERY_AFTER_ANY_COLD_CFG_SOURCE_clear_BLOCK_ASSEMBLY_FIXED_history_COUNTS_EVERY_original_PHYSICAL_fixed_GRAPH_AND_returns_ALL_shared_stores_and_ROOTED_effects
    {Other V : Type} (requests : List ElectionPartsAssemblyFixedRequest) (argument : ElectionSCCBlocksModeArgument)
    (vertices : FiniteListing V) (permutation : LabelIso V V) :
    let state:=electionPartsAssemblyFixedHistory (Other:=Other) requests
    let word:=electionCFGOriginalActionWord vertices permutation
    let count:=(finiteCardinality ⟨fixedElectionGraphListing vertices
      (electionSCCSourcePhysicalMode (electionSCCBlocksResolvedMode argument)) permutation⟩ : Int)
    let reply:=electionPartsGlobalFixedQuery argument word state
    reply.value=some (.ok count) ∧ ElectionCFGGlobalModels reply.cache ∧ ElectionCFGOriginalG3CacheModels reply.cache.native ∧
      electionPartsGlobalFixedFrame reply.cache=electionPartsGlobalFixedFrame state ∧
      reply.cache.native.base.other.memo word.val argument=some count ∧
      electionPartsGlobalFixedQuery argument word reply.cache=⟨reply.cache,[],true,some (.ok count)⟩ ∧
      reply.rootedEffects.foldl electionRootedCycleCacheApplyEffect state.native.base.other.lower.lower.source.everySource.lower.lower.rooted=
        reply.cache.native.base.other.lower.lower.source.everySource.lower.lower.rooted := by
  let state:=electionPartsAssemblyFixedHistory (Other:=Other) requests
  let word:=electionCFGOriginalActionWord vertices permutation
  have models:=election_PARTS_ASSEMBLY_FIXED_ENTIRE_ANY_COLD_CFG_source_clear_BLOCK_ASSEMBLY_FIXED_HISTORY_DERIVES_ALL_shared_models (Other:=Other) requests
  have reply:=election_PARTS_FIXED_ENTIRE_actual_QUERY_RETURNS_complete_original_fixed_GRAPH_dictionary_SUM_AND_ALL_models_store_hit_and_ROOTED_replay
    argument word state models
  dsimp only at reply
  have count:electionSCCFixedDictionary (electionSCCBlocksResolvedMode argument) word.val=
      (finiteCardinality ⟨fixedElectionGraphListing vertices
        (electionSCCSourcePhysicalMode (electionSCCBlocksResolvedMode argument)) permutation⟩ : Int):=
    election_BOTH_MODE_ENTIRE_literal_unfuelled_assembly_fixed_evaluator_COUNTS_ALL_original_PHYSICAL_graphs_at_EVERY_finite_permutation
      (electionSCCSourcePhysicalMode (electionSCCBlocksResolvedMode argument)) vertices permutation
  rw [count] at reply
  exact reply

theorem election_PARTS_ASSEMBLY_FIXED_ENTIRE_CFG_EIGHT_FULL_sequence_prefixes_remain_original_GRAPH_counts_AFTER_ANY_COLD_CFG_SOURCE_clear_BLOCK_ASSEMBLY_FIXED_history
    {Other : Type} (requests : List ElectionPartsAssemblyFixedRequest) (name : String) (wrapper : ElectionCFGWrapper)
    (found : electionCFGSequenceLookup name=some wrapper) (bound : Int) :
    let state:=electionPartsAssemblyFixedHistory (Other:=Other) requests
    let reply:=electionCFGSequenceQuery name bound state
    reply.value=.ok ((List.range bound.toNat).map (fun i=>(electionCFGPublicOriginalGraphCount
      (electionCFGWrapperKind wrapper) (electionCFGWrapperLoops wrapper) (i+1) : Int))) ∧
      ElectionCFGGlobalModels reply.cache ∧ ElectionCFGOriginalG3CacheModels reply.cache.native ∧
      reply.cache.native.base.other=state.native.base.other := by
  let state:=electionPartsAssemblyFixedHistory (Other:=Other) requests
  have models:=election_PARTS_ASSEMBLY_FIXED_ENTIRE_ANY_COLD_CFG_source_clear_BLOCK_ASSEMBLY_FIXED_HISTORY_DERIVES_ALL_shared_models (Other:=Other) requests
  have reply:=election_CFG_SEQUENCE_ENTIRE_EVERY_named_FULL_prefix_COUNTS_original_GRAPH_ORBITS_at_ALL_sizes_and_retains_ALL_global_PARTS_native_ROOTED_models name wrapper found bound state models
  exact ⟨reply.1,reply.2.1,election_CFG_G3_ENTIRE_coupled_literal_models_DERIVE_ALL_stored_original_PHYSICAL_cache_models _ reply.2.1.1.1,reply.2.2⟩

theorem election_PARTS_ASSEMBLY_ENTIRE_actual_EMPTY_miss_returns_original_positive_UNIT_without_ANY_BLOCK_source_child_or_PARTS_calls
    {Other : Type} (argument : ElectionSCCBlocksModeArgument) (word : ElectionCFGKernelWord) (empty : word.val=[])
    (state : ElectionPartsRuntimeState Other) (missing : state.native.base.other.lower.memo word.val argument=none) :
    electionPartsGlobalAssemblyQuery argument word state=
      electionPartsGlobalAssemblyFinish word.val argument ⟨state,[],false,some (.ok [([],1)])⟩ ∧
      (electionPartsGlobalAssemblyQuery argument word state).cache.parts=state.parts ∧
      (electionPartsGlobalAssemblyQuery argument word state).rootedEffects=[] := by
  rw [electionPartsGlobalAssemblyQuery,missing,dite_eq_left empty]
  exact ⟨rfl,rfl,rfl⟩


structure ElectionPartsGlobalPublicLoopReply (Other : Type) where
  cache : ElectionPartsRuntimeState Other
  rootedEffects : List ElectionRootedCycleCacheEffect
  value : Option (Except ElectionAVSourceFixedError Int)

def electionPartsGlobalPublicLoopProjection {Other : Type} (reply : ElectionPartsGlobalPublicLoopReply Other) : ElectionCFGJoinedPublicLoopReply Other :=
  ⟨electionPartsGlobalFixedView reply.cache,reply.rootedEffects,reply.value⟩

noncomputable def electionPartsGlobalPublicLoop {Other : Type} (mode : ElectionSCCSourceMode) {bound : Nat} (loops : Bool) :
    List (PythonSourcePartWord bound)→ElectionPartsRuntimeState Other→Int→ElectionPartsGlobalPublicLoopReply Other
  | [],state,total=>⟨state,[],some (.ok total)⟩
  | part::rest,state,total=>
    let reply:=electionPartsGlobalFixedQuery (electionSCCPublicFixedArgument mode) (electionCFGJoinedPublicPartWord part) state
    match reply.value with
    | none=>⟨reply.cache,reply.rootedEffects,none⟩
    | some (.error error)=>⟨reply.cache,reply.rootedEffects,some (.error error)⟩
    | some (.ok fixed)=>
      let later:=electionPartsGlobalPublicLoop mode loops rest reply.cache
        (total+electionAVPublicNativeClassCell loops (sortedMassList part.val) fixed)
      ⟨later.cache,reply.rootedEffects++later.rootedEffects,later.value⟩

structure ElectionPartsGlobalPublicReply (Other : Type) where
  cache : ElectionPartsRuntimeState Other
  rootedEffects : List ElectionRootedCycleCacheEffect
  total : Option Int
  quotient : Option Int
  remainder : Option Int
  value : Option (Except ElectionAVPublicBurnsideError Int)

def electionPartsGlobalPublicProjection {Other : Type} (reply : ElectionPartsGlobalPublicReply Other) : ElectionCFGJoinedPublicReply Other :=
  ⟨electionPartsGlobalFixedView reply.cache,reply.rootedEffects,reply.total,reply.quotient,reply.remainder,reply.value⟩

def electionPartsGlobalPublicFinish {Other : Type} (bound : Nat) (loops : Bool)
    (reply : ElectionPartsGlobalPublicLoopReply Other) : ElectionPartsGlobalPublicReply Other :=
  match reply.value with
  | none=>⟨reply.cache,reply.rootedEffects,none,none,none,none⟩
  | some (.error error)=>⟨reply.cache,reply.rootedEffects,none,none,none,some (.error (.helper error))⟩
  | some (.ok total)=>
    let quotient:=total/(Factorial bound : Int)
    let remainder:=total%(Factorial bound : Int)
    ⟨reply.cache,reply.rootedEffects,some total,some quotient,some remainder,
      some (if remainder=0 then .ok quotient else .error (.assertion bound loops total))⟩

/-- The zero guard precedes shared PARTS. Every positive call consumes the
actual memo-returned tuple and its updated global state before the first fixed
call, including omitted EVERY versus explicit SOME raw helper arguments. -/
noncomputable def electionPartsGlobalPublicQuery {Other : Type} (mode : ElectionSCCSourceMode) (bound : Nat) (loops : Bool)
    (state : ElectionPartsRuntimeState Other) : ElectionPartsGlobalPublicReply Other :=
  if bound=0 then ⟨state,[],none,none,none,some (.ok 1)⟩ else
    let parts:=electionCFGPartsQuery (bound : Int) state
    electionPartsGlobalPublicFinish bound loops (electionPartsGlobalPublicLoop mode loops parts.fst parts.snd 0)

theorem election_PARTS_PUBLIC_ENTIRE_actual_PARTS_LOOP_preserves_ALL_global_models_AND_projects_EVERY_fixed_call_returned_cache_and_FAILURE
    {Other : Type} (mode : ElectionSCCSourceMode) {bound : Nat} (loops : Bool) (items : List (PythonSourcePartWord bound))
    (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalModels state) (total : Int) :
    ElectionCFGGlobalModels (electionPartsGlobalPublicLoop mode loops items state total).cache ∧
      electionPartsGlobalPublicLoopProjection (electionPartsGlobalPublicLoop mode loops items state total)=
        electionCFGJoinedPublicBurnsideLoop mode loops items (electionPartsGlobalFixedView state) total := by
  induction items generalizing state total with
  | nil=>exact ⟨models,rfl⟩
  | cons part rest ih=>
    let child:=electionPartsGlobalFixedQuery (electionSCCPublicFixedArgument mode) (electionCFGJoinedPublicPartWord part) state
    have projected:=election_PARTS_FIXED_ENTIRE_actual_QUERY_preserves_ALL_global_models_AND_projects_complete_original_native_SUM_caller_including_FAILURES
      (electionSCCPublicFixedArgument mode) (electionCFGJoinedPublicPartWord part) state models
    have childValue:=congrArg ElectionCFGJoinedFixedReply.value projected.2
    have childCache:=congrArg ElectionCFGJoinedFixedReply.cache projected.2
    have childEffects:=congrArg ElectionCFGJoinedFixedReply.rootedEffects projected.2
    change child.value=(electionCFGJoinedPublicPartFixedCall mode part (electionPartsGlobalFixedView state)).value at childValue
    change electionPartsGlobalFixedView child.cache=(electionCFGJoinedPublicPartFixedCall mode part (electionPartsGlobalFixedView state)).cache at childCache
    change child.rootedEffects=(electionCFGJoinedPublicPartFixedCall mode part (electionPartsGlobalFixedView state)).rootedEffects at childEffects
    rw [electionPartsGlobalPublicLoop,electionCFGJoinedPublicBurnsideLoop]
    dsimp only
    rw [←childValue]
    cases returned:child.value with
    | none=>
      refine ⟨projected.1,?_⟩
      change (⟨electionPartsGlobalFixedView child.cache,child.rootedEffects,none⟩ : ElectionCFGJoinedPublicLoopReply Other)=_
      rw [childCache,childEffects]
    | some result=>
      cases result with
      | error error=>
        refine ⟨projected.1,?_⟩
        change (⟨electionPartsGlobalFixedView child.cache,child.rootedEffects,some (.error error)⟩ : ElectionCFGJoinedPublicLoopReply Other)=_
        rw [childCache,childEffects]
      | ok fixed=>
        dsimp only
        have later:=ih child.cache projected.1 (total+electionAVPublicNativeClassCell loops (sortedMassList part.val) fixed)
        have laterCache:=congrArg ElectionCFGJoinedPublicLoopReply.cache later.2
        have laterEffects:=congrArg ElectionCFGJoinedPublicLoopReply.rootedEffects later.2
        have laterValue:=congrArg ElectionCFGJoinedPublicLoopReply.value later.2
        dsimp only [electionPartsGlobalPublicLoopProjection] at laterCache laterEffects laterValue ⊢
        rw [childCache] at laterCache laterEffects laterValue
        exact ⟨later.1,by rw [laterCache,laterEffects,laterValue,childEffects]⟩

theorem election_PARTS_PUBLIC_ENTIRE_actual_FINISH_projects_ALL_native_factorial_DIVMOD_ASSERTION_and_error_branches
    {Other : Type} (bound : Nat) (loops : Bool) (reply : ElectionPartsGlobalPublicLoopReply Other) :
    electionPartsGlobalPublicProjection (electionPartsGlobalPublicFinish bound loops reply)=
      electionCFGJoinedPublicBurnsideFinish bound loops (electionPartsGlobalPublicLoopProjection reply) ∧
      (electionPartsGlobalPublicFinish bound loops reply).cache=reply.cache ∧
      (electionPartsGlobalPublicFinish bound loops reply).rootedEffects=reply.rootedEffects := by
  cases returned:reply.value with
  | none=>simp only [electionPartsGlobalPublicFinish,electionPartsGlobalPublicProjection,electionPartsGlobalPublicLoopProjection,electionCFGJoinedPublicBurnsideFinish,returned,and_self]
  | some result=>cases result <;> simp only [electionPartsGlobalPublicFinish,electionPartsGlobalPublicProjection,electionPartsGlobalPublicLoopProjection,electionCFGJoinedPublicBurnsideFinish,returned,and_self]

theorem election_PARTS_PUBLIC_ENTIRE_actual_shared_PARTS_QUERY_returns_ENTIRE_source_tuple_AND_preserves_ALL_global_models_and_native_state
    {Other : Type} (bound : Nat) (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalModels state) :
    let parts:=electionCFGPartsQuery (bound : Int) state
    parts.fst=(pythonPartsSource bound).attach ∧ ElectionCFGGlobalModels parts.snd ∧
      parts.snd.native=state.native ∧ parts.snd.parts (bound : Int)=some parts.fst ∧
      electionCFGPartsQuery (bound : Int) parts.snd=(parts.fst,parts.snd) := by
  have parts:=election_CFG_PARTS_ENTIRE_actual_QUERY_returns_complete_source_tuple_STORES_raw_key_and_preserves_native_state_ALL_models_and_immediate_hit
    (bound : Int) state models.2
  have items:(electionCFGPartsQuery (bound : Int) state).fst=(pythonPartsSource bound).attach:=by
    rw [parts.1,electionCFGPartsCanonical,ite_eq_right (by omega)]
    rfl
  refine ⟨items,⟨?_,parts.2.1⟩,parts.2.2⟩
  rw [parts.2.2.1]
  exact models.1

theorem election_PARTS_PUBLIC_ENTIRE_actual_QUERY_preserves_ALL_global_models_AND_projects_complete_original_BOTH_entrypoints_with_shared_PARTS_before_fixed_calls
    {Other : Type} (mode : ElectionSCCSourceMode) (bound : Nat) (loops : Bool)
    (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalModels state) :
    ElectionCFGGlobalModels (electionPartsGlobalPublicQuery mode bound loops state).cache ∧
      electionPartsGlobalPublicProjection (electionPartsGlobalPublicQuery mode bound loops state)=
        electionCFGJoinedPublicBurnsideQuery mode bound loops (electionPartsGlobalFixedView state) := by
  rw [electionPartsGlobalPublicQuery]
  by_cases zero:bound=0
  · rw [ite_eq_left zero,electionCFGJoinedPublicBurnsideQuery,ite_eq_left zero]
    exact ⟨models,rfl⟩
  · rw [ite_eq_right zero]
    let parts:=electionCFGPartsQuery (bound : Int) state
    have source:=election_PARTS_PUBLIC_ENTIRE_actual_shared_PARTS_QUERY_returns_ENTIRE_source_tuple_AND_preserves_ALL_global_models_and_native_state bound state models
    dsimp only at source
    have loop:=election_PARTS_PUBLIC_ENTIRE_actual_PARTS_LOOP_preserves_ALL_global_models_AND_projects_EVERY_fixed_call_returned_cache_and_FAILURE mode loops parts.fst parts.snd source.2.1 0
    have finished:=election_PARTS_PUBLIC_ENTIRE_actual_FINISH_projects_ALL_native_factorial_DIVMOD_ASSERTION_and_error_branches
      bound loops (electionPartsGlobalPublicLoop mode loops parts.fst parts.snd 0)
    have sameView:electionPartsGlobalFixedView parts.snd=electionPartsGlobalFixedView state:=by
      change (⟨parts.snd.native.base.ordinary,parts.snd.native.base.other⟩ : ElectionCFGJoinedFixedState Other)=_
      rw [source.2.2.1]
      rfl
    refine ⟨?_,?_⟩
    · rw [finished.2.1]
      exact loop.1
    · rw [finished.1,loop.2,source.1,sameView,electionCFGJoinedPublicBurnsideQuery,ite_eq_right zero]

theorem election_PARTS_PUBLIC_ENTIRE_actual_ZERO_returns_ONE_before_shared_PARTS_or_ANY_native_call_with_identical_ALL_global_stores
    {Other : Type} (mode : ElectionSCCSourceMode) (loops : Bool) (state : ElectionPartsRuntimeState Other) :
    electionPartsGlobalPublicQuery mode 0 loops state=⟨state,[],none,none,none,some (.ok 1)⟩ := by
  rw [electionPartsGlobalPublicQuery,ite_eq_left rfl]

theorem election_PARTS_PUBLIC_ENTIRE_actual_POSITIVE_executes_shared_PARTS_FIRST_then_ENTIRE_native_PARTS_loop_on_its_RETURNED_global_state
    {Other : Type} (mode : ElectionSCCSourceMode) (bound : Nat) (positive : bound≠0) (loops : Bool)
    (state : ElectionPartsRuntimeState Other) :
    electionPartsGlobalPublicQuery mode bound loops state=
      electionPartsGlobalPublicFinish bound loops (electionPartsGlobalPublicLoop mode loops
        (electionCFGPartsQuery (bound : Int) state).fst (electionCFGPartsQuery (bound : Int) state).snd 0) := by
  rw [electionPartsGlobalPublicQuery,ite_eq_right positive]


theorem election_PARTS_PUBLIC_ENTIRE_actual_PARTS_QUERY_preserves_ENTIRE_native_stack_without_cache_model
    {Other : Type} (key : Int) (state : ElectionCFGGlobalState Other) :
    (electionCFGPartsQuery key state).snd.native=state.native := by
  cases found:state.parts key <;> rw [electionCFGPartsQuery,found] <;> rfl

theorem election_PARTS_PUBLIC_ENTIRE_actual_PARTS_LOOP_preserves_BOTH_G2_G3_namespaces_even_on_FAILURES
    {Other : Type} (mode : ElectionSCCSourceMode) {bound : Nat} (loops : Bool) (items : List (PythonSourcePartWord bound))
    (state : ElectionPartsRuntimeState Other) (total : Int) :
    electionPartsGlobalFixedFrame (electionPartsGlobalPublicLoop mode loops items state total).cache=electionPartsGlobalFixedFrame state := by
  induction items generalizing state total with
  | nil=>rfl
  | cons part rest ih=>
    rw [electionPartsGlobalPublicLoop]
    let child:=electionPartsGlobalFixedQuery (electionSCCPublicFixedArgument mode) (electionCFGJoinedPublicPartWord part) state
    have frame:=election_PARTS_FIXED_ENTIRE_actual_QUERY_preserves_BOTH_G2_G3_namespaces_without_model_or_success_premise
      (electionSCCPublicFixedArgument mode) (electionCFGJoinedPublicPartWord part) state
    cases returned:child.value with
    | none=>exact frame
    | some result=>
      cases result with
      | error error=>exact frame
      | ok fixed=>exact (ih child.cache _).trans frame

theorem election_PARTS_PUBLIC_ENTIRE_actual_QUERY_preserves_BOTH_G2_G3_namespaces_without_model_or_success_premise
    {Other : Type} (mode : ElectionSCCSourceMode) (bound : Nat) (loops : Bool) (state : ElectionPartsRuntimeState Other) :
    electionPartsGlobalFixedFrame (electionPartsGlobalPublicQuery mode bound loops state).cache=electionPartsGlobalFixedFrame state := by
  rw [electionPartsGlobalPublicQuery]
  by_cases zero:bound=0
  · rw [ite_eq_left zero]
  · rw [ite_eq_right zero]
    have finished:=election_PARTS_PUBLIC_ENTIRE_actual_FINISH_projects_ALL_native_factorial_DIVMOD_ASSERTION_and_error_branches bound loops
      (electionPartsGlobalPublicLoop mode loops (electionCFGPartsQuery (bound : Int) state).fst (electionCFGPartsQuery (bound : Int) state).snd 0)
    rw [finished.2.1]
    have loop:=election_PARTS_PUBLIC_ENTIRE_actual_PARTS_LOOP_preserves_BOTH_G2_G3_namespaces_even_on_FAILURES mode loops
      (electionCFGPartsQuery (bound : Int) state).fst (electionCFGPartsQuery (bound : Int) state).snd 0
    refine loop.trans ?_
    change ((electionCFGPartsQuery (bound : Int) state).snd.native.base.memo,
      (electionCFGPartsQuery (bound : Int) state).snd.native.memo)=_
    rw [election_PARTS_PUBLIC_ENTIRE_actual_PARTS_QUERY_preserves_ENTIRE_native_stack_without_cache_model]
    rfl

theorem election_PARTS_PUBLIC_ENTIRE_actual_BOTH_entrypoints_ALL_natural_orders_BOTH_loop_flags_COUNT_original_UNLABELED_GRAPH_ORBITS_AND_return_ALL_shared_models_ROOTED_replay_and_exact_DIVMOD
    {Other : Type} (mode : ElectionSCCSourceMode) (bound : Nat) (loops : Bool)
    (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalModels state) :
    let reply:=electionPartsGlobalPublicQuery mode bound loops state
    let count:=(electionModeOriginalUnlabeledWithLoopsCount (electionSCCSourcePhysicalMode mode) bound loops : Int)
    reply.value=some (.ok count) ∧ ElectionCFGGlobalModels reply.cache ∧ ElectionCFGOriginalG3CacheModels reply.cache.native ∧
      electionPartsGlobalFixedFrame reply.cache=electionPartsGlobalFixedFrame state ∧
      reply.rootedEffects.foldl electionRootedCycleCacheApplyEffect state.native.base.other.lower.lower.source.everySource.lower.lower.rooted=
        reply.cache.native.base.other.lower.lower.source.everySource.lower.lower.rooted ∧
      (bound=0→reply=⟨state,[],none,none,none,some (.ok 1)⟩) ∧
      (bound≠0→reply.total=some (electionModePublicBurnsideNumerator (electionSCCSourcePhysicalMode mode) bound loops) ∧
        reply.quotient=some count ∧ reply.remainder=some 0) := by
  have projected:=election_PARTS_PUBLIC_ENTIRE_actual_QUERY_preserves_ALL_global_models_AND_projects_complete_original_BOTH_entrypoints_with_shared_PARTS_before_fixed_calls
    mode bound loops state models
  have native:=election_CFG_joined_PUBLIC_ENTIRE_QUERY_COUNTS_original_PLAIN_unlabeled_graphs_AND_preserves_ALL_coupled_models
    mode bound loops (electionPartsGlobalFixedView state) ⟨models.1.1.1.1.1,models.1.2⟩
  have cache:=congrArg ElectionCFGJoinedPublicReply.cache projected.2
  change electionPartsGlobalFixedView (electionPartsGlobalPublicQuery mode bound loops state).cache=
    (electionCFGJoinedPublicBurnsideQuery mode bound loops (electionPartsGlobalFixedView state)).cache at cache
  refine ⟨(congrArg ElectionCFGJoinedPublicReply.value projected.2).trans native.2,projected.1,
    election_CFG_G3_ENTIRE_coupled_literal_models_DERIVE_ALL_stored_original_PHYSICAL_cache_models _ projected.1.1.1,
    election_PARTS_PUBLIC_ENTIRE_actual_QUERY_preserves_BOTH_G2_G3_namespaces_without_model_or_success_premise mode bound loops state,?_,?_,?_⟩
  · have effects:=congrArg ElectionCFGJoinedPublicReply.rootedEffects projected.2
    change (electionPartsGlobalPublicQuery mode bound loops state).rootedEffects=
      (electionCFGJoinedPublicBurnsideQuery mode bound loops (electionPartsGlobalFixedView state)).rootedEffects at effects
    rw [effects]
    change _=electionCFGJoinedFixedRooted (electionPartsGlobalFixedView (electionPartsGlobalPublicQuery mode bound loops state).cache)
    rw [cache]
    exact election_CFG_joined_PUBLIC_ENTIRE_QUERY_ROOTED_effects_execute_to_actual_returned_store_including_FAILURES
      mode bound loops (electionPartsGlobalFixedView state) models.1.1.1.1.1
  · intro zero
    subst bound
    exact election_PARTS_PUBLIC_ENTIRE_actual_ZERO_returns_ONE_before_shared_PARTS_or_ANY_native_call_with_identical_ALL_global_stores mode loops state
  · intro positive
    have full:=election_CFG_joined_PUBLIC_ENTIRE_POSITIVE_native_TOTAL_DIVMOD_ASSERTION_is_original_GRAPH_ORBIT_count
      mode bound positive loops (electionPartsGlobalFixedView state) ⟨models.1.1.1.1.1,models.1.2⟩
    exact ⟨(congrArg ElectionCFGJoinedPublicReply.total projected.2).trans full.1,
      (congrArg ElectionCFGJoinedPublicReply.quotient projected.2).trans full.2.1,
      (congrArg ElectionCFGJoinedPublicReply.remainder projected.2).trans full.2.2.1⟩

inductive ElectionPartsPublicRequest where
  | lower (request : ElectionPartsAssemblyFixedRequest)
  | query (mode : ElectionSCCSourceMode) (bound : Nat) (loops : Bool)

noncomputable def electionPartsPublicStep {Other : Type} (state : ElectionPartsRuntimeState Other) :
    ElectionPartsPublicRequest→ElectionPartsRuntimeState Other
  | .lower request=>electionPartsAssemblyFixedStep state request
  | .query mode bound loops=>(electionPartsGlobalPublicQuery mode bound loops state).cache

theorem election_PARTS_PUBLIC_ENTIRE_actual_CFG_source_clear_BLOCK_ASSEMBLY_FIXED_BOTH_PUBLIC_STEP_preserves_ALL_shared_models
    {Other : Type} (state : ElectionPartsRuntimeState Other) (models : ElectionCFGGlobalModels state)
    (request : ElectionPartsPublicRequest) : ElectionCFGGlobalModels (electionPartsPublicStep state request) := by
  cases request with
  | lower request=>exact election_PARTS_ASSEMBLY_FIXED_ENTIRE_actual_CFG_source_clear_BLOCK_ASSEMBLY_FIXED_STEP_preserves_ALL_shared_models state models request
  | query mode bound loops=>exact (election_PARTS_PUBLIC_ENTIRE_actual_QUERY_preserves_ALL_global_models_AND_projects_complete_original_BOTH_entrypoints_with_shared_PARTS_before_fixed_calls mode bound loops state models).1

noncomputable def electionPartsPublicHistory {Other : Type} (requests : List ElectionPartsPublicRequest) : ElectionPartsRuntimeState Other :=
  requests.foldl electionPartsPublicStep electionCFGGlobalCold

theorem election_PARTS_PUBLIC_ENTIRE_ANY_COLD_CFG_source_clear_BLOCK_ASSEMBLY_FIXED_BOTH_PUBLIC_HISTORY_DERIVES_ALL_shared_models
    {Other : Type} (requests : List ElectionPartsPublicRequest) : ElectionCFGGlobalModels (electionPartsPublicHistory (Other:=Other) requests) := by
  have loop:∀ (items : List ElectionPartsPublicRequest) (state : ElectionPartsRuntimeState Other),
      ElectionCFGGlobalModels state→ElectionCFGGlobalModels (items.foldl electionPartsPublicStep state):=by
    intro items
    induction items with
    | nil=>intro state models;exact models
    | cons item rest ih=>
      intro state models
      exact ih _ (election_PARTS_PUBLIC_ENTIRE_actual_CFG_source_clear_BLOCK_ASSEMBLY_FIXED_BOTH_PUBLIC_STEP_preserves_ALL_shared_models state models item)
  exact loop requests _ (election_CFG_GLOBAL_ENTIRE_ANY_COLD_actual_CFG_API_private_and_PARTS_clear_history_DERIVES_ALL_models (Other:=Other) [])

/-- All native and PARTS cache hypotheses disappear at this actual cold-public
interface. The result is the complete original graph orbit count at every size,
with the original total, factorial quotient, zero remainder and replayed stores. -/
theorem election_PARTS_PUBLIC_ENTIRE_actual_BOTH_entrypoints_AFTER_ANY_COLD_CFG_SOURCE_clear_BLOCK_ASSEMBLY_FIXED_PUBLIC_history_COUNT_ALL_original_UNLABELED_GRAPH_ORBITS_BOTH_loop_flags_AND_return_ENTIRE_shared_caches_ROOTED_and_DIVMOD
    {Other : Type} (requests : List ElectionPartsPublicRequest) (mode : ElectionSCCSourceMode) (bound : Nat) (loops : Bool) :
    let state:=electionPartsPublicHistory (Other:=Other) requests
    let reply:=electionPartsGlobalPublicQuery mode bound loops state
    let count:=(electionModeOriginalUnlabeledWithLoopsCount (electionSCCSourcePhysicalMode mode) bound loops : Int)
    reply.value=some (.ok count) ∧ ElectionCFGGlobalModels reply.cache ∧ ElectionCFGOriginalG3CacheModels reply.cache.native ∧
      electionPartsGlobalFixedFrame reply.cache=electionPartsGlobalFixedFrame state ∧
      reply.rootedEffects.foldl electionRootedCycleCacheApplyEffect state.native.base.other.lower.lower.source.everySource.lower.lower.rooted=
        reply.cache.native.base.other.lower.lower.source.everySource.lower.lower.rooted ∧
      (bound=0→reply=⟨state,[],none,none,none,some (.ok 1)⟩) ∧
      (bound≠0→reply.total=some (electionModePublicBurnsideNumerator (electionSCCSourcePhysicalMode mode) bound loops) ∧
        reply.quotient=some count ∧ reply.remainder=some 0) := by
  exact election_PARTS_PUBLIC_ENTIRE_actual_BOTH_entrypoints_ALL_natural_orders_BOTH_loop_flags_COUNT_original_UNLABELED_GRAPH_ORBITS_AND_return_ALL_shared_models_ROOTED_replay_and_exact_DIVMOD
    mode bound loops _ (election_PARTS_PUBLIC_ENTIRE_ANY_COLD_CFG_source_clear_BLOCK_ASSEMBLY_FIXED_BOTH_PUBLIC_HISTORY_DERIVES_ALL_shared_models (Other:=Other) requests)

theorem election_PARTS_PUBLIC_ENTIRE_CFG_EIGHT_FULL_sequence_prefixes_remain_original_GRAPH_counts_AFTER_ANY_COLD_CFG_SOURCE_clear_BLOCK_ASSEMBLY_FIXED_PUBLIC_history
    {Other : Type} (requests : List ElectionPartsPublicRequest) (name : String) (wrapper : ElectionCFGWrapper)
    (found : electionCFGSequenceLookup name=some wrapper) (bound : Int) :
    let state:=electionPartsPublicHistory (Other:=Other) requests
    let reply:=electionCFGSequenceQuery name bound state
    reply.value=.ok ((List.range bound.toNat).map (fun i=>(electionCFGPublicOriginalGraphCount
      (electionCFGWrapperKind wrapper) (electionCFGWrapperLoops wrapper) (i+1) : Int))) ∧
      ElectionCFGGlobalModels reply.cache ∧ ElectionCFGOriginalG3CacheModels reply.cache.native ∧
      reply.cache.native.base.other=state.native.base.other := by
  let state:=electionPartsPublicHistory (Other:=Other) requests
  have models:=election_PARTS_PUBLIC_ENTIRE_ANY_COLD_CFG_source_clear_BLOCK_ASSEMBLY_FIXED_BOTH_PUBLIC_HISTORY_DERIVES_ALL_shared_models (Other:=Other) requests
  have reply:=election_CFG_SEQUENCE_ENTIRE_EVERY_named_FULL_prefix_COUNTS_original_GRAPH_ORBITS_at_ALL_sizes_and_retains_ALL_global_PARTS_native_ROOTED_models name wrapper found bound state models
  exact ⟨reply.1,reply.2.1,election_CFG_G3_ENTIRE_coupled_literal_models_DERIVE_ALL_stored_original_PHYSICAL_cache_models _ reply.2.1.1.1,reply.2.2⟩


abbrev ElectionAVLiteralStateKey := Nat×Nat×Option (String×Nat)
abbrev ElectionAVLiteralGlobalEnvironment := String→Option ElectionAVLiteralStateKey

structure ElectionAVLiteralGlobalTables where
  states : List ElectionAVLiteralStateKey
  series : List ((ElectionAVLiteralStateKey×ElectionAVLiteralStateKey)×ElectionAVLiteralStateKey)
  promotions : List ElectionAVLiteralStateKey

def electionAVLiteralGlobalAssignments : List (String×ElectionAVLiteralStateKey) :=
  [("_AV_RAP",(2,0,some ("P",0))),("_AV_RAS0",(2,0,some ("S",0))),("_AV_RAP",(2,0,some ("P",0))),("_AV_RAS0",(2,0,some ("S",0))),("_AV_RAS1",(2,0,some ("S",1))),("_AV_RA1",(2,1,none)),("_AV_RAS1",(2,0,some ("S",1))),("_AV_RA1",(2,1,none)),("_AV_RBP",(4,0,some ("P",0))),("_AV_RBS0",(4,0,some ("S",0))),("_AV_RBP",(4,0,some ("P",0))),("_AV_RBS0",(4,0,some ("S",0))),("_AV_RBS1",(4,0,some ("S",1))),("_AV_RB1",(4,1,none)),("_AV_RBS1",(4,0,some ("S",1))),("_AV_RB1",(4,1,none)),("_AV_CC",(10,0,none)),("_AV_DD",(12,0,none)),("_AV_EE",(14,0,none)),("_AV_CC",(10,0,none)),("_AV_DD",(12,0,none)),("_AV_EE",(14,0,none)),("_AV_CC",(10,0,none)),("_AV_DD",(12,0,none)),("_AV_EE",(14,0,none))]

def electionAVLiteralGlobalStateNames : List String :=
  ["_AV_RAP","_AV_RAS0","_AV_RAS1","_AV_RA1","_AV_RBP","_AV_RBS0","_AV_RBS1","_AV_RB1","_AV_CC","_AV_DD","_AV_EE"]

def electionAVLiteralGlobalSeriesNames : List ((String×String)×String) :=
  [(("_AV_CC","_AV_CC"),"_AV_CC"),(("_AV_CC","_AV_EE"),"_AV_RAS1"),(("_AV_CC","_AV_RAP"),"_AV_RAS1"),(("_AV_CC","_AV_RAS0"),"_AV_RAS1"),(("_AV_CC","_AV_RAS1"),"_AV_RAS1"),(("_AV_CC","_AV_RA1"),"_AV_CC"),(("_AV_DD","_AV_DD"),"_AV_DD"),(("_AV_DD","_AV_EE"),"_AV_RBS1"),(("_AV_DD","_AV_RBP"),"_AV_RBS1"),(("_AV_DD","_AV_RBS0"),"_AV_RBS1"),(("_AV_DD","_AV_RBS1"),"_AV_RBS1"),(("_AV_DD","_AV_RB1"),"_AV_DD"),(("_AV_EE","_AV_CC"),"_AV_RA1"),(("_AV_EE","_AV_DD"),"_AV_RB1"),(("_AV_EE","_AV_RAS1"),"_AV_RAS0"),(("_AV_EE","_AV_RBS1"),"_AV_RBS0"),(("_AV_RAP","_AV_CC"),"_AV_RA1"),(("_AV_RAP","_AV_RAS1"),"_AV_RAS0"),(("_AV_RBP","_AV_DD"),"_AV_RB1"),(("_AV_RBP","_AV_RBS1"),"_AV_RBS0")]

def electionAVLiteralGlobalAssign (env : ElectionAVLiteralGlobalEnvironment) (entry : String×ElectionAVLiteralStateKey) : ElectionAVLiteralGlobalEnvironment :=
  fun name=>if name=entry.fst then some entry.snd else env name

def electionAVLiteralGlobalInitialize (env : ElectionAVLiteralGlobalEnvironment) : Option ElectionAVLiteralGlobalTables := do
  let assigned:=electionAVLiteralGlobalAssignments.foldl electionAVLiteralGlobalAssign env
  let states←electionAVLiteralGlobalStateNames.mapM assigned
  let series←electionAVLiteralGlobalSeriesNames.mapM (fun entry=>do
    let left←assigned entry.fst.fst
    let right←assigned entry.fst.snd
    let target←assigned entry.snd
    pure ((left,right),target))
  let promotions←(["_AV_CC","_AV_DD","_AV_EE"] : List String).mapM assigned
  pure ⟨states,series,promotions⟩

def electionAVLiteralGlobalTables : ElectionAVLiteralGlobalTables :=
  ⟨[(2,0,some ("P",0)),(2,0,some ("S",0)),(2,0,some ("S",1)),(2,1,none),(4,0,some ("P",0)),(4,0,some ("S",0)),(4,0,some ("S",1)),(4,1,none),(10,0,none),(12,0,none),(14,0,none)],
   [(((10,0,none),(10,0,none)),(10,0,none)),(((10,0,none),(14,0,none)),(2,0,some ("S",1))),(((10,0,none),(2,0,some ("P",0))),(2,0,some ("S",1))),(((10,0,none),(2,0,some ("S",0))),(2,0,some ("S",1))),(((10,0,none),(2,0,some ("S",1))),(2,0,some ("S",1))),(((10,0,none),(2,1,none)),(10,0,none)),(((12,0,none),(12,0,none)),(12,0,none)),(((12,0,none),(14,0,none)),(4,0,some ("S",1))),(((12,0,none),(4,0,some ("P",0))),(4,0,some ("S",1))),(((12,0,none),(4,0,some ("S",0))),(4,0,some ("S",1))),(((12,0,none),(4,0,some ("S",1))),(4,0,some ("S",1))),(((12,0,none),(4,1,none)),(12,0,none)),(((14,0,none),(10,0,none)),(2,1,none)),(((14,0,none),(12,0,none)),(4,1,none)),(((14,0,none),(2,0,some ("S",1))),(2,0,some ("S",0))),(((14,0,none),(4,0,some ("S",1))),(4,0,some ("S",0))),(((2,0,some ("P",0)),(10,0,none)),(2,1,none)),(((2,0,some ("P",0)),(2,0,some ("S",1))),(2,0,some ("S",0))),(((4,0,some ("P",0)),(12,0,none)),(4,1,none)),(((4,0,some ("P",0)),(4,0,some ("S",1))),(4,0,some ("S",0)))],
   [(10,0,none),(12,0,none),(14,0,none)]⟩

theorem election_AV_GLOBALS_ENTIRE_actual_TWENTY_FIVE_repeated_assignments_DERIVE_exact_STATES_SERIES_and_promotion_tables_from_ANY_initial_environment
    (env : ElectionAVLiteralGlobalEnvironment) :
    electionAVLiteralGlobalInitialize env=some electionAVLiteralGlobalTables := rfl

theorem election_AV_GLOBALS_ENTIRE_actual_STATES_tuple_IS_protected_full_original_residual_key_order :
    electionAVLiteralGlobalTables.states=electionOriginalElevenResidualListing.elements.map electionOriginalElevenResidualLiteralKey := rfl

def electionAVLiteralTypedSeriesEntry (pair : ElectionOriginalElevenResidual×ElectionOriginalElevenResidual) :
    Option ((ElectionAVLiteralStateKey×ElectionAVLiteralStateKey)×ElectionAVLiteralStateKey) :=
  (electionOriginalSourceLiteralSeriesTarget pair.fst pair.snd).map (fun target=>
    ((electionOriginalElevenResidualLiteralKey pair.fst,electionOriginalElevenResidualLiteralKey pair.snd),electionOriginalElevenResidualLiteralKey target))

theorem election_AV_GLOBALS_ENTIRE_actual_SERIES_dictionary_IS_exact_protected_TWENTY_insertion_order_and_targets :
    electionHeadLiteralSeriesSourceOrderedPairs.filterMap electionAVLiteralTypedSeriesEntry=electionAVLiteralGlobalTables.series := rfl

abbrev ElectionAVLiteralDictionary (Value : Type) := ElectionAVLiteralStateKey→Option Value

def electionAVLiteralKeyScan : List ElectionOriginalElevenResidual→ElectionAVLiteralStateKey→Option ElectionOriginalElevenResidual
  | [],_=>none
  | q::rest,key=>if electionOriginalElevenResidualLiteralKey q=key then some q else electionAVLiteralKeyScan rest key

def electionAVLiteralKeyDecode (key : ElectionAVLiteralStateKey) : Option ElectionOriginalElevenResidual :=
  electionAVLiteralKeyScan electionOriginalElevenResidualListing.elements key

theorem election_AV_GLOBALS_ENTIRE_literal_key_decode_encode (q : ElectionOriginalElevenResidual) :
    electionAVLiteralKeyDecode (electionOriginalElevenResidualLiteralKey q)=some q := by
  cases q <;> rfl

theorem election_AV_GLOBALS_ENTIRE_literal_key_scan_success_RETURNS_the_actual_key
    (entries : List ElectionOriginalElevenResidual) (key : ElectionAVLiteralStateKey) (q : ElectionOriginalElevenResidual)
    (found : electionAVLiteralKeyScan entries key=some q) : electionOriginalElevenResidualLiteralKey q=key := by
  induction entries with
  | nil=>cases found
  | cons first rest ih=>
    rw [electionAVLiteralKeyScan] at found
    by_cases same:electionOriginalElevenResidualLiteralKey first=key
    · rw [ite_eq_left same] at found
      cases Option.some.inj found
      exact same
    · rw [ite_eq_right same] at found
      exact ih found

def electionAVLiteralDictionaryImage {Value : Type} (values : ElectionOriginalElevenResidual→Value) : ElectionAVLiteralDictionary Value :=
  fun key=>(electionAVLiteralKeyDecode key).map values

def electionAVLiteralDictionarySet {Value : Type} (dictionary : ElectionAVLiteralDictionary Value)
    (key : ElectionAVLiteralStateKey) (value : Value) : ElectionAVLiteralDictionary Value :=
  fun next=>if next=key then some value else dictionary next

theorem election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key
    {Value : Type} (values : ElectionOriginalElevenResidual→Value) (q : ElectionOriginalElevenResidual) :
    electionAVLiteralDictionaryImage values (electionOriginalElevenResidualLiteralKey q)=some (values q) := by
  rw [electionAVLiteralDictionaryImage,election_AV_GLOBALS_ENTIRE_literal_key_decode_encode]
  rfl

theorem election_AV_GLOBALS_ENTIRE_actual_raw_dictionary_assignment_preserves_complete_key_representation
    {Value : Type} (values : ElectionOriginalElevenResidual→Value) (q : ElectionOriginalElevenResidual) (value : Value) :
    electionAVLiteralDictionarySet (electionAVLiteralDictionaryImage values) (electionOriginalElevenResidualLiteralKey q) value=
      electionAVLiteralDictionaryImage (fun s=>if electionOriginalElevenResidualLiteralKey s=electionOriginalElevenResidualLiteralKey q then value else values s) := by
  funext key
  cases decoded:electionAVLiteralKeyDecode key with
  | none=>
    have different:key≠electionOriginalElevenResidualLiteralKey q:=by
      intro same
      rw [same,election_AV_GLOBALS_ENTIRE_literal_key_decode_encode] at decoded
      cases decoded
    rw [electionAVLiteralDictionarySet,ite_eq_right different,electionAVLiteralDictionaryImage,decoded,electionAVLiteralDictionaryImage,decoded]
    rfl
  | some s=>
    have same:electionOriginalElevenResidualLiteralKey s=key:=election_AV_GLOBALS_ENTIRE_literal_key_scan_success_RETURNS_the_actual_key _ key s decoded
    rw [←same,electionAVLiteralDictionarySet,election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key,
      election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key]
    by_cases equal:electionOriginalElevenResidualLiteralKey s=electionOriginalElevenResidualLiteralKey q
    · rw [ite_eq_left equal,ite_eq_left equal]
    · rw [ite_eq_right equal,ite_eq_right equal]


def electionAVLiteralDictionaryBuildLoop {Value : Type} (read : ElectionAVLiteralStateKey→Option Value) :
    List ElectionAVLiteralStateKey→ElectionAVLiteralDictionary Value→Option (ElectionAVLiteralDictionary Value)
  | [],stored=>some stored
  | key::rest,stored=>do
    let value←read key
    electionAVLiteralDictionaryBuildLoop read rest (electionAVLiteralDictionarySet stored key value)

def electionAVLiteralDictionaryBuild {Value : Type} (keys : List ElectionAVLiteralStateKey)
    (read : ElectionAVLiteralStateKey→Option Value) : Option (ElectionAVLiteralDictionary Value) :=
  electionAVLiteralDictionaryBuildLoop read keys (fun _=>none)

theorem election_AV_GLOBALS_ENTIRE_actual_comprehension_reads_EVERY_key_in_order_before_its_write
    {Value : Type} (read : ElectionAVLiteralStateKey→Option Value) (values : ElectionOriginalElevenResidual→Value)
    (reads : ∀ q,read (electionOriginalElevenResidualLiteralKey q)=some (values q))
    (keys : List ElectionOriginalElevenResidual) (stored : ElectionAVLiteralDictionary Value) :
    electionAVLiteralDictionaryBuildLoop read (keys.map electionOriginalElevenResidualLiteralKey) stored=
      some (keys.foldl (fun dictionary q=>electionAVLiteralDictionarySet dictionary
        (electionOriginalElevenResidualLiteralKey q) (values q)) stored) := by
  induction keys generalizing stored with
  | nil=>rfl
  | cons first rest ih=>
    rw [List.map_cons,electionAVLiteralDictionaryBuildLoop,reads first]
    exact ih _

theorem election_AV_GLOBALS_ENTIRE_actual_complete_comprehension_DERIVES_all_and_only_original_dictionary_keys
    {Value : Type} (read : ElectionAVLiteralStateKey→Option Value) (values : ElectionOriginalElevenResidual→Value)
    (reads : ∀ q,read (electionOriginalElevenResidualLiteralKey q)=some (values q)) :
    electionAVLiteralDictionaryBuild electionAVLiteralGlobalTables.states read=some (electionAVLiteralDictionaryImage values) := by
  rw [electionAVLiteralDictionaryBuild,election_AV_GLOBALS_ENTIRE_actual_STATES_tuple_IS_protected_full_original_residual_key_order,
    election_AV_GLOBALS_ENTIRE_actual_comprehension_reads_EVERY_key_in_order_before_its_write read values reads]
  apply congrArg some
  funext key
  cases decoded:electionAVLiteralKeyDecode key with
  | none=>
    have different:∀ q,key≠electionOriginalElevenResidualLiteralKey q:=by
      intro q same
      rw [same,election_AV_GLOBALS_ENTIRE_literal_key_decode_encode] at decoded
      cases decoded
    simp only [electionOriginalElevenResidualListing,List.foldl_cons,List.foldl_nil,electionAVLiteralDictionarySet,
      ite_eq_right (different .e),ite_eq_right (different .d),ite_eq_right (different .c),
      ite_eq_right (different .rb1),ite_eq_right (different .rbs1),ite_eq_right (different .rbs0),ite_eq_right (different .rbp),
      ite_eq_right (different .ra1),ite_eq_right (different .ras1),ite_eq_right (different .ras0),ite_eq_right (different .rap),
      electionAVLiteralDictionaryImage,decoded]
    rfl
  | some q=>
    have same:=election_AV_GLOBALS_ENTIRE_literal_key_scan_success_RETURNS_the_actual_key _ key q decoded
    rw [←same,election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key]
    cases q <;> rfl

def electionAVLiteralDictionaryAdd {Dual : Type} (ops : ElectionAVNetworkDualOps Dual)
    (dictionary : ElectionAVLiteralDictionary Dual) (key : ElectionAVLiteralStateKey) (term : Dual) : Option (ElectionAVLiteralDictionary Dual) := do
  let old←dictionary key
  pure (electionAVLiteralDictionarySet dictionary key (ops.add old [term]))

theorem election_AV_GLOBALS_ENTIRE_actual_get_plus_assignment_preserves_complete_native_dictionary
    {Dual : Type} (ops : ElectionAVNetworkDualOps Dual) (values : ElectionOriginalElevenResidual→Dual)
    (q : ElectionOriginalElevenResidual) (term : Dual) :
    electionAVLiteralDictionaryAdd ops (electionAVLiteralDictionaryImage values) (electionOriginalElevenResidualLiteralKey q) term=
      some (electionAVLiteralDictionaryImage (fun s=>if electionOriginalElevenResidualLiteralKey s=electionOriginalElevenResidualLiteralKey q
        then ops.add (values s) [term] else values s)) := by
  rw [electionAVLiteralDictionaryAdd,election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key]
  dsimp only [Bind.bind,Pure.pure,Option.bind]
  rw [election_AV_GLOBALS_ENTIRE_actual_raw_dictionary_assignment_preserves_complete_key_representation]
  apply congrArg some
  apply congrArg electionAVLiteralDictionaryImage
  funext s
  by_cases same:electionOriginalElevenResidualLiteralKey s=electionOriginalElevenResidualLiteralKey q
  · have equal: s=q:=(election_AV_network_genuine_ENTIRE_literal_residual_KEY_equality_iff s q).mp same
    subst s
    rfl
  · rw [ite_eq_right same,ite_eq_right same]

def electionAVLiteralPrimitive {Dual : Type} (globals : ElectionAVLiteralGlobalTables) (ops : ElectionAVNetworkDualOps Dual)
    (current : ElectionAVLiteralDictionary Dual) (mC mD : Dual) : Option (ElectionAVLiteralDictionary Dual) := do
  let primitive←electionAVLiteralDictionaryBuild globals.states (fun _=>some ops.zero)
  let ras0←current (electionOriginalElevenResidualLiteralKey .ras0);let ras1←current (electionOriginalElevenResidualLiteralKey .ras1);let ra1←current (electionOriginalElevenResidualLiteralKey .ra1)
  let primitive:=electionAVLiteralDictionarySet primitive (electionOriginalElevenResidualLiteralKey .rap)
    (ops.mul (ops.add ras0 [ras1,ra1]) (ops.add (ops.scale mD 2) [ops.scale ops.one (-1)]))
  let rbs0←current (electionOriginalElevenResidualLiteralKey .rbs0);let rbs1←current (electionOriginalElevenResidualLiteralKey .rbs1);let rb1←current (electionOriginalElevenResidualLiteralKey .rb1)
  let primitive:=electionAVLiteralDictionarySet primitive (electionOriginalElevenResidualLiteralKey .rbp)
    (ops.mul (ops.add rbs0 [rbs1,rb1]) (ops.add (ops.scale mC 2) [ops.scale ops.one (-1)]))
  let c←current (electionOriginalElevenResidualLiteralKey .c)
  let primitive:=electionAVLiteralDictionarySet primitive (electionOriginalElevenResidualLiteralKey .c)
    (ops.add (ops.scale mC 2) [ops.scale ops.one (-2),ops.scale c (-1)])
  let d←current (electionOriginalElevenResidualLiteralKey .d)
  let primitive:=electionAVLiteralDictionarySet primitive (electionOriginalElevenResidualLiteralKey .d)
    (ops.add (ops.scale mD 2) [ops.scale ops.one (-2),ops.scale d (-1)])
  pure (electionAVLiteralDictionarySet primitive (electionOriginalElevenResidualLiteralKey .e)
    (ops.add (ops.scale (ops.mul mC mD) 4) [ops.scale mC (-2),ops.scale mD (-2)]))

def electionAVLiteralPromotionLoop {Dual : Type} (ops : ElectionAVNetworkDualOps Dual) :
    List ElectionAVLiteralStateKey→ElectionAVLiteralDictionary Dual→Option (ElectionAVLiteralDictionary Dual)
  | [],stored=>some stored
  | key::rest,stored=>do
    let next←electionAVLiteralDictionaryAdd ops stored key ops.one
    electionAVLiteralPromotionLoop ops rest next

def electionAVLiteralSeriesLoop {Dual : Type} (ops : ElectionAVNetworkDualOps Dual) (xd : Dual)
    (A D : ElectionAVLiteralDictionary Dual) :
    List ((ElectionAVLiteralStateKey×ElectionAVLiteralStateKey)×ElectionAVLiteralStateKey)→
      ElectionAVLiteralDictionary Dual→Option (ElectionAVLiteralDictionary Dual)
  | [],stored=>some stored
  | entry::rest,stored=>do
    let left←A entry.fst.fst
    let right←D entry.fst.snd
    let next←electionAVLiteralDictionaryAdd ops stored entry.snd (ops.mul xd (ops.mul left right))
    electionAVLiteralSeriesLoop ops xd A D rest next

structure ElectionAVLiteralSnapshot (Dual : Type) where
  primitive : ElectionAVLiteralDictionary Dual
  promoted : ElectionAVLiteralDictionary Dual
  joined : ElectionAVLiteralDictionary Dual
  next : ElectionAVLiteralDictionary Dual

def electionAVLiteralSnapshotImage {Dual : Type} (snapshot : ElectionAVNetworkSnapshotResult Dual) : ElectionAVLiteralSnapshot Dual :=
  ⟨electionAVLiteralDictionaryImage snapshot.primitive,electionAVLiteralDictionaryImage snapshot.promoted,
    electionAVLiteralDictionaryImage snapshot.joined,electionAVLiteralDictionaryImage snapshot.next⟩

def electionAVLiteralSnapshot {Dual : Type} (globals : ElectionAVLiteralGlobalTables) (ops : ElectionAVNetworkDualOps Dual)
    (xd mC mD : Dual) (current : ElectionAVLiteralDictionary Dual) : Option (ElectionAVLiteralSnapshot Dual) := do
  let primitive←electionAVLiteralPrimitive globals ops current mC mD
  let promoted←electionAVLiteralPromotionLoop ops globals.promotions primitive
  let joined←electionAVLiteralDictionaryBuild globals.states (fun key=>do
    let a←promoted key
    let s←current key
    pure (ops.add a [s]))
  let zero←electionAVLiteralDictionaryBuild globals.states (fun _=>some ops.zero)
  let next←electionAVLiteralSeriesLoop ops xd promoted joined globals.series zero
  pure ⟨primitive,promoted,joined,next⟩

theorem election_AV_GLOBALS_ENTIRE_actual_raw_PRIMITIVE_dictionary_is_complete_native_original_P_producer
    {Dual : Type} (ops : ElectionAVNetworkDualOps Dual) (current : ElectionOriginalElevenResidual→Dual) (mC mD : Dual) :
    electionAVLiteralPrimitive electionAVLiteralGlobalTables ops (electionAVLiteralDictionaryImage current) mC mD=
      some (electionAVLiteralDictionaryImage (electionAVNetworkSnapshotPrimitive ops current mC mD)) := by
  have initial:=election_AV_GLOBALS_ENTIRE_actual_complete_comprehension_DERIVES_all_and_only_original_dictionary_keys
    (fun _=>some ops.zero) (fun _=>ops.zero) (fun _=>rfl)
  have r0:=election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key current .ras0
  have r1:=election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key current .ras1
  have a1:=election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key current .ra1
  have s0:=election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key current .rbs0
  have s1:=election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key current .rbs1
  have b1:=election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key current .rb1
  have c:=election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key current .c
  have d:=election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key current .d
  simp only [electionAVLiteralPrimitive,initial,r0,r1,a1,s0,s1,b1,c,d]
  dsimp only [Bind.bind,Pure.pure,Option.bind]
  rw [election_AV_GLOBALS_ENTIRE_actual_raw_dictionary_assignment_preserves_complete_key_representation _ .rap,
    election_AV_GLOBALS_ENTIRE_actual_raw_dictionary_assignment_preserves_complete_key_representation _ .rbp,
    election_AV_GLOBALS_ENTIRE_actual_raw_dictionary_assignment_preserves_complete_key_representation _ .c,
    election_AV_GLOBALS_ENTIRE_actual_raw_dictionary_assignment_preserves_complete_key_representation _ .d,
    election_AV_GLOBALS_ENTIRE_actual_raw_dictionary_assignment_preserves_complete_key_representation _ .e]
  apply congrArg some
  apply congrArg electionAVLiteralDictionaryImage
  funext q
  cases q <;> rfl

theorem election_AV_GLOBALS_ENTIRE_actual_raw_PROMOTION_loop_retains_ALL_original_keys_and_order
    {Dual : Type} (ops : ElectionAVNetworkDualOps Dual) (keys : List ElectionOriginalElevenResidual)
    (current : ElectionOriginalElevenResidual→Dual) :
    electionAVLiteralPromotionLoop ops (keys.map electionOriginalElevenResidualLiteralKey) (electionAVLiteralDictionaryImage current)=
      some (electionAVLiteralDictionaryImage (keys.foldl (fun values q=>fun s=>
        if electionOriginalElevenResidualLiteralKey s=electionOriginalElevenResidualLiteralKey q then ops.add (values s) [ops.one] else values s) current)) := by
  induction keys generalizing current with
  | nil=>rfl
  | cons first rest ih=>
    rw [List.map_cons,electionAVLiteralPromotionLoop,election_AV_GLOBALS_ENTIRE_actual_get_plus_assignment_preserves_complete_native_dictionary]
    exact ih _

theorem election_AV_GLOBALS_ENTIRE_actual_three_PROMOTIONS_is_exact_original_A_producer
    {Dual : Type} (ops : ElectionAVNetworkDualOps Dual) (primitive : ElectionOriginalElevenResidual→Dual) :
    electionAVLiteralPromotionLoop ops electionAVLiteralGlobalTables.promotions (electionAVLiteralDictionaryImage primitive)=
      some (electionAVLiteralDictionaryImage (electionAVNetworkSnapshotPromoted ops primitive)) := by
  change electionAVLiteralPromotionLoop ops
    (([.c,.d,.e] : List ElectionOriginalElevenResidual).map electionOriginalElevenResidualLiteralKey) (electionAVLiteralDictionaryImage primitive)=_
  rw [election_AV_GLOBALS_ENTIRE_actual_raw_PROMOTION_loop_retains_ALL_original_keys_and_order]
  apply congrArg some
  apply congrArg electionAVLiteralDictionaryImage
  funext q
  cases q <;> rfl

theorem election_AV_GLOBALS_ENTIRE_actual_raw_SERIES_loop_preserves_EVERY_native_state_target_and_ordered_update
    {Dual : Type} (ops : ElectionAVNetworkDualOps Dual) (xd : Dual) (A D : ElectionOriginalElevenResidual→Dual)
    (pairs : List (ElectionOriginalElevenResidual×ElectionOriginalElevenResidual)) (stored : ElectionOriginalElevenResidual→Dual) :
    electionAVLiteralSeriesLoop ops xd (electionAVLiteralDictionaryImage A) (electionAVLiteralDictionaryImage D)
      (pairs.filterMap electionAVLiteralTypedSeriesEntry) (electionAVLiteralDictionaryImage stored)=
      some (electionAVLiteralDictionaryImage (electionAVNetworkSnapshotSeriesLoop ops xd A D pairs stored)) := by
  induction pairs generalizing stored with
  | nil=>rfl
  | cons pair rest ih=>
    cases target:electionOriginalSourceLiteralSeriesTarget pair.fst pair.snd with
    | none=>
      simp only [List.filterMap_cons,electionAVLiteralTypedSeriesEntry,target,Option.map]
      rw [electionAVNetworkSnapshotSeriesLoop,target]
      exact ih stored
    | some q=>
      simp only [List.filterMap_cons,electionAVLiteralTypedSeriesEntry,target,Option.map]
      rw [electionAVLiteralSeriesLoop,election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key,
        election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key]
      dsimp only [Bind.bind,Pure.pure,Option.bind]
      rw [election_AV_GLOBALS_ENTIRE_actual_get_plus_assignment_preserves_complete_native_dictionary]
      dsimp only [Bind.bind,Pure.pure,Option.bind]
      rw [electionAVNetworkSnapshotSeriesLoop,target]
      exact ih _

theorem election_AV_GLOBALS_ENTIRE_actual_COMPLETE_raw_STATES_SERIES_PROMOTION_snapshot_projects_ALL_four_original_native_dictionaries_without_grammar_or_count_premise
    {Dual : Type} (ops : ElectionAVNetworkDualOps Dual) (xd mC mD : Dual) (current : ElectionOriginalElevenResidual→Dual) :
    electionAVLiteralSnapshot electionAVLiteralGlobalTables ops xd mC mD (electionAVLiteralDictionaryImage current)=
      some (electionAVLiteralSnapshotImage (electionAVNetworkSnapshotDerived ops xd mC mD current)) := by
  let primitive:=electionAVNetworkSnapshotPrimitive ops current mC mD
  let promoted:=electionAVNetworkSnapshotPromoted ops primitive
  let joined:=fun q=>ops.add (promoted q) [current q]
  have joinedRead:∀ q,(do
      let a←electionAVLiteralDictionaryImage promoted (electionOriginalElevenResidualLiteralKey q)
      let s←electionAVLiteralDictionaryImage current (electionOriginalElevenResidualLiteralKey q)
      pure (ops.add a [s]))=some (joined q):=by
    intro q
    rw [election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key,election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key]
    rfl
  have joinedBuild:=election_AV_GLOBALS_ENTIRE_actual_complete_comprehension_DERIVES_all_and_only_original_dictionary_keys
    (fun key=>do
      let a←electionAVLiteralDictionaryImage promoted key
      let s←electionAVLiteralDictionaryImage current key
      pure (ops.add a [s])) joined joinedRead
  dsimp only [primitive,promoted,joined,Bind.bind,Pure.pure,Option.bind] at joinedBuild
  have zero:=election_AV_GLOBALS_ENTIRE_actual_complete_comprehension_DERIVES_all_and_only_original_dictionary_keys
    (fun _=>some ops.zero) (fun _=>ops.zero) (fun _=>rfl)
  rw [electionAVLiteralSnapshot,election_AV_GLOBALS_ENTIRE_actual_raw_PRIMITIVE_dictionary_is_complete_native_original_P_producer]
  dsimp only [Bind.bind,Pure.pure,Option.bind]
  rw [election_AV_GLOBALS_ENTIRE_actual_three_PROMOTIONS_is_exact_original_A_producer]
  dsimp only [Bind.bind,Pure.pure,Option.bind]
  rw [joinedBuild]
  dsimp only [Bind.bind,Pure.pure,Option.bind]
  rw [zero]
  dsimp only [Bind.bind,Pure.pure,Option.bind]
  rw [←election_AV_GLOBALS_ENTIRE_actual_SERIES_dictionary_IS_exact_protected_TWENTY_insertion_order_and_targets,
    election_AV_GLOBALS_ENTIRE_actual_raw_SERIES_loop_preserves_EVERY_native_state_target_and_ordered_update]
  rfl


def electionAVLiteralDictionaryReadAll {Value : Type} (dictionary : ElectionAVLiteralDictionary Value) :
    Option (ElectionOriginalElevenResidual→Value) := do
  let rap←dictionary (electionOriginalElevenResidualLiteralKey .rap)
  let ras0←dictionary (electionOriginalElevenResidualLiteralKey .ras0)
  let ras1←dictionary (electionOriginalElevenResidualLiteralKey .ras1)
  let ra1←dictionary (electionOriginalElevenResidualLiteralKey .ra1)
  let rbp←dictionary (electionOriginalElevenResidualLiteralKey .rbp)
  let rbs0←dictionary (electionOriginalElevenResidualLiteralKey .rbs0)
  let rbs1←dictionary (electionOriginalElevenResidualLiteralKey .rbs1)
  let rb1←dictionary (electionOriginalElevenResidualLiteralKey .rb1)
  let c←dictionary (electionOriginalElevenResidualLiteralKey .c)
  let d←dictionary (electionOriginalElevenResidualLiteralKey .d)
  let e←dictionary (electionOriginalElevenResidualLiteralKey .e)
  pure (fun q=>match q with
    | .rap=>rap | .ras0=>ras0 | .ras1=>ras1 | .ra1=>ra1
    | .rbp=>rbp | .rbs0=>rbs0 | .rbs1=>rbs1 | .rb1=>rb1
    | .c=>c | .d=>d | .e=>e)

theorem election_AV_GLOBALS_ENTIRE_actual_complete_dictionary_READ_has_no_missing_state_and_preserves_EVERY_value
    {Value : Type} (values : ElectionOriginalElevenResidual→Value) :
    electionAVLiteralDictionaryReadAll (electionAVLiteralDictionaryImage values)=some values := by
  simp only [electionAVLiteralDictionaryReadAll,election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key]
  apply congrArg some
  funext q
  cases q <;> rfl

def electionAVLiteralSnapshotRead {Dual : Type} (snapshot : ElectionAVLiteralSnapshot Dual) : Option (ElectionAVNetworkSnapshotResult Dual) := do
  let primitive←electionAVLiteralDictionaryReadAll snapshot.primitive
  let promoted←electionAVLiteralDictionaryReadAll snapshot.promoted
  let joined←electionAVLiteralDictionaryReadAll snapshot.joined
  let next←electionAVLiteralDictionaryReadAll snapshot.next
  pure ⟨primitive,promoted,joined,next⟩

theorem election_AV_GLOBALS_ENTIRE_actual_snapshot_READ_preserves_ALL_four_complete_native_dictionaries
    {Dual : Type} (snapshot : ElectionAVNetworkSnapshotResult Dual) :
    electionAVLiteralSnapshotRead (electionAVLiteralSnapshotImage snapshot)=some snapshot := by
  simp only [electionAVLiteralSnapshotRead,electionAVLiteralSnapshotImage,
    election_AV_GLOBALS_ENTIRE_actual_complete_dictionary_READ_has_no_missing_state_and_preserves_EVERY_value]
  rfl

def electionAVLiteralPolynomialSnapshot (globals : ElectionAVLiteralGlobalTables) (bound level : Nat)
    (rooted articulation : RationalPolynomial) (current : ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual)
    (earlier : Nat→ElectionOriginalElevenResidual→RationalPolynomial) : Option (ElectionAVNetworkSnapshotResult ElectionAVSourcePolynomialDual) := do
  let c←electionAVLiteralDictionaryImage current (electionOriginalElevenResidualLiteralKey .c)
  let d←electionAVLiteralDictionaryImage current (electionOriginalElevenResidualLiteralKey .d)
  let mC:=electionAVSourcePolynomialExp (electionAVNetworkPolynomialExponent rooted c.fst (fun higher=>earlier higher .c) level (bound/level))
  let mD:=electionAVSourcePolynomialExp (electionAVNetworkPolynomialExponent rooted d.fst (fun higher=>earlier higher .d) level (bound/level))
  let one:=(electionAVSourcePolynomialZeroLike rooted).set 0 1
  let snapshot←electionAVLiteralSnapshot globals (electionAVNetworkPolynomialDualOps rooted) (articulation,one)
    (mC,electionAVSourcePolynomialMul mC c.snd) (mD,electionAVSourcePolynomialMul mD d.snd) (electionAVLiteralDictionaryImage current)
  electionAVLiteralSnapshotRead snapshot

theorem election_AV_GLOBALS_ENTIRE_actual_raw_global_POLYNOMIAL_SNAPSHOT_returns_complete_original_native_snapshot_EVERY_input_and_level
    (bound level : Nat) (rooted articulation : RationalPolynomial)
    (current : ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual)
    (earlier : Nat→ElectionOriginalElevenResidual→RationalPolynomial) :
    electionAVLiteralPolynomialSnapshot electionAVLiteralGlobalTables bound level rooted articulation current earlier=
      some (electionAVNetworkPolynomialSnapshot bound level rooted articulation current earlier) := by
  rw [electionAVLiteralPolynomialSnapshot,election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key,
    election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key]
  dsimp only [Bind.bind,Pure.pure,Option.bind]
  rw [election_AV_GLOBALS_ENTIRE_actual_COMPLETE_raw_STATES_SERIES_PROMOTION_snapshot_projects_ALL_four_original_native_dictionaries_without_grammar_or_count_premise]
  dsimp only [Bind.bind,Pure.pure,Option.bind]
  rw [election_AV_GLOBALS_ENTIRE_actual_snapshot_READ_preserves_ALL_four_complete_native_dictionaries]
  rfl


def electionAVLiteralPolynomialStop (globals : ElectionAVLiteralGlobalTables)
    (first last : ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual) : Bool :=
  globals.states.all (fun key=>decide (electionAVLiteralDictionaryImage (fun q=>(first q).fst) key=
    electionAVLiteralDictionaryImage (fun q=>(last q).fst) key)) &&
  globals.states.all (fun key=>decide (electionAVLiteralDictionaryImage (fun q=>(first q).snd) key=
    electionAVLiteralDictionaryImage (fun q=>(last q).snd) key))

theorem election_AV_GLOBALS_ENTIRE_actual_BOTH_raw_dictionary_equality_tests_ARE_exact_complete_native_stop
    (first last : ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual) :
    electionAVLiteralPolynomialStop electionAVLiteralGlobalTables first last=electionAVNetworkPolynomialStop first last := by
  have equivalent:electionAVLiteralPolynomialStop electionAVLiteralGlobalTables first last=true ↔
      electionAVNetworkPolynomialStop first last=true:=by
    simp only [electionAVLiteralPolynomialStop,electionAVNetworkPolynomialStop,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
      election_AV_GLOBALS_ENTIRE_actual_STATES_tuple_IS_protected_full_original_residual_key_order]
    constructor
    · intro both q member
      have keyMember: electionOriginalElevenResidualLiteralKey q∈
          electionOriginalElevenResidualListing.elements.map electionOriginalElevenResidualLiteralKey:=List.mem_map.mpr ⟨q,member,rfl⟩
      have ordinary:=both.1 _ keyMember
      have pointed:=both.2 _ keyMember
      rw [election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key,election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key] at ordinary pointed
      exact Prod.ext (Option.some.inj ordinary) (Option.some.inj pointed)
    · intro same
      constructor
      · intro key member
        obtain ⟨q,qMember,rfl⟩:=List.mem_map.mp member
        rw [election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key,election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key]
        exact congrArg some (congrArg Prod.fst (same q qMember))
      · intro key member
        obtain ⟨q,qMember,rfl⟩:=List.mem_map.mp member
        rw [election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key,election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key]
        exact congrArg some (congrArg Prod.snd (same q qMember))
  simpa using equivalent

/-- The real N+3 driver computes raw-key P/A/D/new before testing BOTH
columns and keeps the P/A snapshot preceding the final S/dS update. -/
def electionAVLiteralPolynomialRun (globals : ElectionAVLiteralGlobalTables) (bound level : Nat)
    (rooted articulation : RationalPolynomial) (earlier : Nat→ElectionOriginalElevenResidual→RationalPolynomial) :
    Nat→(ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual)→
      (ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual)→
      (ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual)→Option (ElectionAVNetworkInnerRunResult ElectionAVSourcePolynomialDual)
  | 0,current,primitive,promoted=>some {series:=current,primitive,promoted,iterations:=0,stable:=false}
  | fuel+1,current,_,_=>do
    let next←electionAVLiteralPolynomialSnapshot globals bound level rooted articulation current earlier
    if electionAVLiteralPolynomialStop globals next.next current then
      pure {series:=next.next,primitive:=next.primitive,promoted:=next.promoted,iterations:=1,stable:=true}
    else
      let last←electionAVLiteralPolynomialRun globals bound level rooted articulation earlier fuel next.next next.primitive next.promoted
      pure {last with iterations:=last.iterations+1}

theorem election_AV_GLOBALS_ENTIRE_actual_N_plus_THREE_raw_global_driver_preserves_EVERY_snapshot_EARLY_BREAK_and_both_output_columns
    (bound level : Nat) (rooted articulation : RationalPolynomial)
    (earlier : Nat→ElectionOriginalElevenResidual→RationalPolynomial) (fuel : Nat)
    (current primitive promoted : ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual) :
    electionAVLiteralPolynomialRun electionAVLiteralGlobalTables bound level rooted articulation earlier fuel current primitive promoted=
      some (electionAVNetworkPolynomialRun bound level rooted articulation earlier fuel current primitive promoted) := by
  induction fuel generalizing current primitive promoted with
  | zero=>rfl
  | succ fuel ih=>
    rw [electionAVLiteralPolynomialRun,election_AV_GLOBALS_ENTIRE_actual_raw_global_POLYNOMIAL_SNAPSHOT_returns_complete_original_native_snapshot_EVERY_input_and_level]
    dsimp only [Bind.bind,Pure.pure,Option.bind]
    rw [election_AV_GLOBALS_ENTIRE_actual_BOTH_raw_dictionary_equality_tests_ARE_exact_complete_native_stop,electionAVNetworkPolynomialRun]
    by_cases stable:electionAVNetworkPolynomialStop
      (electionAVNetworkPolynomialSnapshot bound level rooted articulation current earlier).next current=true
    · rw [ite_eq_left stable,ite_eq_left stable]
    · rw [ite_eq_right stable,ite_eq_right stable,ih]

def electionAVLiteralPolynomialLevelLoop (globals : ElectionAVLiteralGlobalTables) (bound level : Nat)
    (rooted articulation : RationalPolynomial) (earlier : Nat→ElectionOriginalElevenResidual→RationalPolynomial) :
    Option (ElectionAVNetworkInnerRunResult ElectionAVSourcePolynomialDual) := do
  let initial←electionAVLiteralDictionaryBuild globals.states (fun _=>some (electionAVNetworkPolynomialDualOps rooted).zero)
  let zero←electionAVLiteralDictionaryReadAll initial
  electionAVLiteralPolynomialRun globals bound level rooted articulation earlier (bound+3) zero zero zero

theorem election_AV_GLOBALS_ENTIRE_actual_complete_raw_LEVEL_initializes_ALL_source_states_and_returns_same_native_N_plus_THREE_result
    (bound level : Nat) (rooted articulation : RationalPolynomial) (earlier : Nat→ElectionOriginalElevenResidual→RationalPolynomial) :
    electionAVLiteralPolynomialLevelLoop electionAVLiteralGlobalTables bound level rooted articulation earlier=
      some (electionAVNetworkPolynomialLevelLoop bound level rooted articulation earlier) := by
  have initial:=election_AV_GLOBALS_ENTIRE_actual_complete_comprehension_DERIVES_all_and_only_original_dictionary_keys
    (fun _=>some (electionAVNetworkPolynomialDualOps rooted).zero) (fun _=>(electionAVNetworkPolynomialDualOps rooted).zero) (fun _=>rfl)
  rw [electionAVLiteralPolynomialLevelLoop,initial]
  dsimp only [Bind.bind,Pure.pure,Option.bind]
  rw [election_AV_GLOBALS_ENTIRE_actual_complete_dictionary_READ_has_no_missing_state_and_preserves_EVERY_value]
  dsimp only [Bind.bind,Pure.pure,Option.bind]
  exact election_AV_GLOBALS_ENTIRE_actual_N_plus_THREE_raw_global_driver_preserves_EVERY_snapshot_EARLY_BREAK_and_both_output_columns _ _ _ _ _ _ _ _ _

def electionAVLiteralPolynomialOuterRun (globals : ElectionAVLiteralGlobalTables) (bound : Nat) (rooted : RationalPolynomial)
    (articulations : List (Option RationalPolynomial)) : Nat→ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual→
      Option (ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual)
  | 0,store=>some store
  | d+1,store=>do
    let x←(articulations[d+1]?).join
    let earlier:=fun level q=>(electionAVNetworkStoredSeries (electionAVNetworkPolynomialDualOps rooted).zero store level q).fst
    let next←electionAVLiteralPolynomialLevelLoop globals bound (d+1) rooted x earlier
    electionAVLiteralPolynomialOuterRun globals bound rooted articulations d (electionAVNetworkLevelStorePut store (d+1) next)

theorem election_AV_GLOBALS_ENTIRE_actual_raw_DESCENDING_network_run_preserves_ALL_real_reads_stores_and_missing_X_errors_at_EVERY_depth
    (bound : Nat) (rooted : RationalPolynomial) (articulations : List (Option RationalPolynomial))
    (remaining : Nat) (store : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) :
    electionAVLiteralPolynomialOuterRun electionAVLiteralGlobalTables bound rooted articulations remaining store=
      electionAVNetworkPolynomialOuterRun bound rooted articulations remaining store := by
  induction remaining generalizing store with
  | zero=>rfl
  | succ d ih=>
    rw [electionAVLiteralPolynomialOuterRun,electionAVNetworkPolynomialOuterRun]
    cases found:(articulations[d+1]?).join with
    | none=>rfl
    | some x=>
      dsimp only [Bind.bind,Pure.pure,Option.bind]
      rw [election_AV_GLOBALS_ENTIRE_actual_complete_raw_LEVEL_initializes_ALL_source_states_and_returns_same_native_N_plus_THREE_result]
      exact ih _

/-- Import-time global assignments are executed once before the actual
caller. Literal tables, all raw-key snapshots and all seven returned objects
are retained for both the default X stock and any supplied override. -/
def electionAVLiteralNetworkLevels (env : ElectionAVLiteralGlobalEnvironment) (rooted : RationalPolynomial)
    (override : Option (List (Option RationalPolynomial))) :
    Option (List (Option RationalPolynomial)×ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) := do
  let globals←electionAVLiteralGlobalInitialize env
  let stock:=electionAVNetworkPolynomialXStock rooted override
  let store←electionAVLiteralPolynomialOuterRun globals (rooted.length-1) rooted stock (rooted.length-1) (fun _=>none)
  pure (stock,store)

theorem election_AV_GLOBALS_ENTIRE_actual_global_initialization_raw_STATES_SERIES_PROMOTION_and_WHOLE_NETWORK_LEVELS_preserve_complete_native_return_AT_ALL_inputs_and_override_stocks
    (env : ElectionAVLiteralGlobalEnvironment) (rooted : RationalPolynomial) (override : Option (List (Option RationalPolynomial))) :
    electionAVLiteralNetworkLevels env rooted override=electionAVNetworkPolynomialLevels rooted override := by
  rw [electionAVLiteralNetworkLevels,election_AV_GLOBALS_ENTIRE_actual_TWENTY_FIVE_repeated_assignments_DERIVE_exact_STATES_SERIES_and_promotion_tables_from_ANY_initial_environment]
  dsimp only [Bind.bind,Pure.pure,Option.bind]
  rw [election_AV_GLOBALS_ENTIRE_actual_raw_DESCENDING_network_run_preserves_ALL_real_reads_stores_and_missing_X_errors_at_EVERY_depth,electionAVNetworkPolynomialLevels]
  cases electionAVNetworkPolynomialOuterRun (rooted.length-1) rooted (electionAVNetworkPolynomialXStock rooted override) (rooted.length-1) (fun _=>none) <;> rfl

/-- This whole original-graph caller derives the raw tables, complete
execution, exact descending domain and every original S/dS/P/A coefficient.
No table, grammar, higher-state count or fixed-point equation is a premise. -/
theorem election_AV_GLOBALS_ENTIRE_actual_literal_global_tables_WHOLE_NETWORK_LEVELS_RETURNS_complete_original_GRAPH_COUNTS_ALL_states_BOTH_columns_EVERY_level_and_bound
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) :
    let rooted:=electionAVCycleDegreeVector bound (electionBlockTreeActualRootedArticulationSource bound)
    ∃ store,electionAVLiteralNetworkLevels env rooted none=some (electionAVNetworkPolynomialXStock rooted none,store) ∧
      ElectionAVNetworkLevelStoreDomain bound 0 store ∧ ElectionAVNetworkStoredOriginalGraphCounts bound store := by
  obtain ⟨store,done,domain,counts⟩:=election_AV_network_genuine_ENTIRE_original_rooted_SOURCE_VECTOR_actual_NETWORK_LEVELS_computes_original_graph_counts bound
  exact ⟨store,(election_AV_GLOBALS_ENTIRE_actual_global_initialization_raw_STATES_SERIES_PROMOTION_and_WHOLE_NETWORK_LEVELS_preserve_complete_native_return_AT_ALL_inputs_and_override_stocks env _ none).trans done,domain,counts⟩


section

def electionAVLiteralMixedArrayEqual : Option ElectionAVMixedArray→Option ElectionAVMixedArray→Bool
  | some first,some last=>electionAVMixedEqual first last
  | none,none=>true
  | _,_=>false

def electionAVLiteralMixedStop (globals : ElectionAVLiteralGlobalTables)
    (first last : ElectionOriginalElevenResidual→ElectionAVMixedDual) : Bool :=
  globals.states.all (fun key=>electionAVLiteralMixedArrayEqual
    (electionAVLiteralDictionaryImage (fun q=>(first q).fst) key) (electionAVLiteralDictionaryImage (fun q=>(last q).fst) key)) &&
  globals.states.all (fun key=>electionAVLiteralMixedArrayEqual
    (electionAVLiteralDictionaryImage (fun q=>(first q).snd) key) (electionAVLiteralDictionaryImage (fun q=>(last q).snd) key))

theorem election_AV_GLOBALS_MIXED_ENTIRE_actual_BOTH_raw_dictionary_tests_preserve_COMPLETE_native_WORD_equality
    (first last : ElectionOriginalElevenResidual→ElectionAVMixedDual) :
    electionAVLiteralMixedStop electionAVLiteralGlobalTables first last=electionAVMixedNetworkStop first last := by
  have column:∀ (keys : List ElectionOriginalElevenResidual) (select : ElectionAVMixedDual→ElectionAVMixedArray),
      (keys.map electionOriginalElevenResidualLiteralKey).all (fun key=>electionAVLiteralMixedArrayEqual
        (electionAVLiteralDictionaryImage (fun q=>select (first q)) key) (electionAVLiteralDictionaryImage (fun q=>select (last q)) key))=
        keys.all (fun q=>electionAVMixedEqual (select (first q)) (select (last q))):=by
    intro keys select
    induction keys with
    | nil=>rfl
    | cons q rest ih=>
      rw [List.map_cons,List.all_cons,List.all_cons,election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key,
        election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key]
      change (electionAVMixedEqual (select (first q)) (select (last q)) && _) = _
      rw [ih]
  rw [electionAVLiteralMixedStop,election_AV_GLOBALS_ENTIRE_actual_STATES_tuple_IS_protected_full_original_residual_key_order,column,column]
  rfl

/-- The raw-key mixed body retains BOTH actual computed exponent failures.
All hC/hD selected operands, k=1 derivative products and strict global-key
P/A/D/new accesses precede the full dictionary return. -/
def electionAVLiteralMixedSnapshot (globals : ElectionAVLiteralGlobalTables) (bound level : Nat)
    (rooted articulation : ElectionAVMixedArray) (current : ElectionOriginalElevenResidual→ElectionAVMixedDual)
    (earlier : Nat→ElectionOriginalElevenResidual→ElectionAVMixedArray) : Option (ElectionAVNetworkSnapshotResult ElectionAVMixedDual) := do
  let c←electionAVLiteralDictionaryImage current (electionOriginalElevenResidualLiteralKey .c)
  let d←electionAVLiteralDictionaryImage current (electionOriginalElevenResidualLiteralKey .d)
  let mC←electionAVMixedExp (electionAVMixedNetworkExponent rooted c.fst (fun higher=>earlier higher .c) level (bound/level))
  let mD←electionAVMixedExp (electionAVMixedNetworkExponent rooted d.fst (fun higher=>earlier higher .d) level (bound/level))
  let one:=(electionAVMixedZeroLike rooted).set 0 (.inr 1)
  let raw←electionAVLiteralSnapshot globals (electionAVMixedNetworkDualOps rooted) (articulation,one)
    (mC,electionAVMixedMul mC c.snd) (mD,electionAVMixedMul mD d.snd) (electionAVLiteralDictionaryImage current)
  electionAVLiteralSnapshotRead raw

theorem election_AV_GLOBALS_MIXED_ENTIRE_actual_raw_snapshot_equals_COMPLETE_native_BODY_including_BOTH_EXP_failures_ALL_inputs_and_levels
    (bound level : Nat) (rooted articulation : ElectionAVMixedArray)
    (current : ElectionOriginalElevenResidual→ElectionAVMixedDual)
    (earlier : Nat→ElectionOriginalElevenResidual→ElectionAVMixedArray) :
    electionAVLiteralMixedSnapshot electionAVLiteralGlobalTables bound level rooted articulation current earlier=
      electionAVMixedNetworkSnapshot bound level rooted articulation current earlier := by
  rw [electionAVLiteralMixedSnapshot,election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key,
    election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key]
  dsimp only [Bind.bind,Pure.pure,Option.bind]
  rw [electionAVMixedNetworkSnapshot]
  cases hc:electionAVMixedExp (electionAVMixedNetworkExponent rooted (current .c).fst (fun higher=>earlier higher .c) level (bound/level)) with
  | none=>rfl
  | some mC=>
    dsimp only [Bind.bind,Pure.pure,Option.bind]
    cases hd:electionAVMixedExp (electionAVMixedNetworkExponent rooted (current .d).fst (fun higher=>earlier higher .d) level (bound/level)) with
    | none=>rfl
    | some mD=>
      dsimp only [Bind.bind,Pure.pure,Option.bind]
      rw [election_AV_GLOBALS_ENTIRE_actual_COMPLETE_raw_STATES_SERIES_PROMOTION_snapshot_projects_ALL_four_original_native_dictionaries_without_grammar_or_count_premise]
      dsimp only [Bind.bind,Pure.pure,Option.bind]
      exact election_AV_GLOBALS_ENTIRE_actual_snapshot_READ_preserves_ALL_four_complete_native_dictionaries _

attribute [local irreducible] electionAVLiteralMixedSnapshot electionAVMixedNetworkSnapshot

def electionAVLiteralMixedRun (globals : ElectionAVLiteralGlobalTables) (bound level : Nat)
    (rooted articulation : ElectionAVMixedArray) (earlier : Nat→ElectionOriginalElevenResidual→ElectionAVMixedArray) :
    Nat→(ElectionOriginalElevenResidual→ElectionAVMixedDual)→
      (ElectionOriginalElevenResidual→ElectionAVMixedDual)→
      (ElectionOriginalElevenResidual→ElectionAVMixedDual)→Option (ElectionAVNetworkInnerRunResult ElectionAVMixedDual)
  | 0,current,primitive,promoted=>some {series:=current,primitive,promoted,iterations:=0,stable:=false}
  | fuel+1,current,_,_=>do
    let next←electionAVLiteralMixedSnapshot globals bound level rooted articulation current earlier
    if electionAVLiteralMixedStop globals next.next current then
      pure {series:=next.next,primitive:=next.primitive,promoted:=next.promoted,iterations:=1,stable:=true}
    else
      let last←electionAVLiteralMixedRun globals bound level rooted articulation earlier fuel next.next next.primitive next.promoted
      pure {last with iterations:=last.iterations+1}

theorem election_AV_GLOBALS_MIXED_ENTIRE_actual_N_plus_THREE_raw_global_driver_preserves_ALL_native_WORD_snapshots_stop_iterations_and_FAILURES
    (bound level : Nat) (rooted articulation : ElectionAVMixedArray)
    (earlier : Nat→ElectionOriginalElevenResidual→ElectionAVMixedArray) (fuel : Nat)
    (current primitive promoted : ElectionOriginalElevenResidual→ElectionAVMixedDual) :
    electionAVLiteralMixedRun electionAVLiteralGlobalTables bound level rooted articulation earlier fuel current primitive promoted=
      electionAVMixedNetworkRun bound level rooted articulation earlier fuel current primitive promoted := by
  induction fuel generalizing current primitive promoted with
  | zero=>rfl
  | succ fuel ih=>
    rw [electionAVLiteralMixedRun,election_AV_GLOBALS_MIXED_ENTIRE_actual_raw_snapshot_equals_COMPLETE_native_BODY_including_BOTH_EXP_failures_ALL_inputs_and_levels,
      electionAVMixedNetworkRun]
    cases computed:electionAVMixedNetworkSnapshot bound level rooted articulation current earlier with
    | none=>rfl
    | some next=>
      dsimp only [Bind.bind,Pure.pure,Option.bind]
      rw [election_AV_GLOBALS_MIXED_ENTIRE_actual_BOTH_raw_dictionary_tests_preserve_COMPLETE_native_WORD_equality]
      by_cases stable:electionAVMixedNetworkStop next.next current=true
      · rw [ite_eq_left stable,ite_eq_left stable]
      · rw [ite_eq_right stable,ite_eq_right stable,ih]

attribute [local irreducible] electionAVLiteralMixedRun electionAVMixedNetworkRun

def electionAVLiteralMixedLevelLoop (globals : ElectionAVLiteralGlobalTables) (bound level : Nat)
    (rooted articulation : ElectionAVMixedArray) (earlier : Nat→ElectionOriginalElevenResidual→ElectionAVMixedArray) :
    Option (ElectionAVNetworkInnerRunResult ElectionAVMixedDual) := do
  let initial←electionAVLiteralDictionaryBuild globals.states (fun _=>some (electionAVMixedNetworkDualOps rooted).zero)
  let zero←electionAVLiteralDictionaryReadAll initial
  electionAVLiteralMixedRun globals bound level rooted articulation earlier (bound+3) zero zero zero

theorem election_AV_GLOBALS_MIXED_ENTIRE_actual_complete_raw_LEVEL_initializes_ALL_source_keys_and_returns_same_native_N_plus_THREE_result
    (bound level : Nat) (rooted articulation : ElectionAVMixedArray) (earlier : Nat→ElectionOriginalElevenResidual→ElectionAVMixedArray) :
    electionAVLiteralMixedLevelLoop electionAVLiteralGlobalTables bound level rooted articulation earlier=
      electionAVMixedNetworkLevelLoop bound level rooted articulation earlier := by
  have initial:=election_AV_GLOBALS_ENTIRE_actual_complete_comprehension_DERIVES_all_and_only_original_dictionary_keys
    (fun _=>some (electionAVMixedNetworkDualOps rooted).zero) (fun _=>(electionAVMixedNetworkDualOps rooted).zero) (fun _=>rfl)
  rw [electionAVLiteralMixedLevelLoop,initial]
  dsimp only [Bind.bind,Pure.pure,Option.bind]
  rw [election_AV_GLOBALS_ENTIRE_actual_complete_dictionary_READ_has_no_missing_state_and_preserves_EVERY_value]
  dsimp only [Bind.bind,Pure.pure,Option.bind]
  exact election_AV_GLOBALS_MIXED_ENTIRE_actual_N_plus_THREE_raw_global_driver_preserves_ALL_native_WORD_snapshots_stop_iterations_and_FAILURES _ _ _ _ _ _ _ _ _

attribute [local irreducible] electionAVLiteralMixedLevelLoop electionAVMixedNetworkLevelLoop

def electionAVLiteralMixedStoredStep (globals : ElectionAVLiteralGlobalTables) (bound : Nat) (rooted : ElectionAVMixedArray)
    (level : Nat) (x : ElectionAVMixedArray) (store : ElectionAVNetworkLevelStore ElectionAVMixedDual) :
    Option (ElectionAVNetworkInnerRunResult ElectionAVMixedDual) :=
  electionAVLiteralMixedLevelLoop globals bound level rooted x
    (fun d q=>(electionAVNetworkStoredSeries (electionAVMixedNetworkDualOps rooted).zero store d q).fst)

theorem election_AV_GLOBALS_MIXED_ENTIRE_actual_stored_step_uses_SAME_returned_native_SV_DK_operands_and_errors
    (bound : Nat) (rooted : ElectionAVMixedArray) (level : Nat) (x : ElectionAVMixedArray)
    (store : ElectionAVNetworkLevelStore ElectionAVMixedDual) :
    electionAVLiteralMixedStoredStep electionAVLiteralGlobalTables bound rooted level x store=
      electionAVMixedNetworkStoredStep bound rooted level x store :=
  election_AV_GLOBALS_MIXED_ENTIRE_actual_complete_raw_LEVEL_initializes_ALL_source_keys_and_returns_same_native_N_plus_THREE_result _ _ _ _ _

attribute [local irreducible] electionAVLiteralMixedStoredStep electionAVMixedNetworkStoredStep

def electionAVLiteralMixedOuterRun (globals : ElectionAVLiteralGlobalTables) (bound : Nat) (rooted : ElectionAVMixedArray)
    (stock : List (Option ElectionAVMixedArray)) : Nat→ElectionAVNetworkLevelStore ElectionAVMixedDual→Option (ElectionAVNetworkLevelStore ElectionAVMixedDual)
  | 0,store=>some store
  | d+1,store=>do
    let x←(stock[d+1]?).join
    let next←electionAVLiteralMixedStoredStep globals bound rooted (d+1) x store
    electionAVLiteralMixedOuterRun globals bound rooted stock d (electionAVNetworkLevelStorePut store (d+1) next)

theorem election_AV_GLOBALS_MIXED_ENTIRE_actual_raw_DESCENDING_network_run_preserves_ALL_native_stores_missing_X_and_arithmetic_FAILURES_at_EVERY_depth
    (bound : Nat) (rooted : ElectionAVMixedArray) (stock : List (Option ElectionAVMixedArray))
    (remaining : Nat) (store : ElectionAVNetworkLevelStore ElectionAVMixedDual) :
    electionAVLiteralMixedOuterRun electionAVLiteralGlobalTables bound rooted stock remaining store=
      electionAVMixedNetworkOuterRun bound rooted stock remaining store := by
  induction remaining generalizing store with
  | zero=>rfl
  | succ d ih=>
    rw [electionAVLiteralMixedOuterRun,electionAVMixedNetworkOuterRun]
    apply congrArg (fun continuation=>Option.bind ((stock[d+1]?).join) continuation)
    funext x
    have step:=election_AV_GLOBALS_MIXED_ENTIRE_actual_stored_step_uses_SAME_returned_native_SV_DK_operands_and_errors bound rooted (d+1) x store
    refine (congrArg (fun computed=>Option.bind computed (fun next=>
      electionAVLiteralMixedOuterRun electionAVLiteralGlobalTables bound rooted stock d (electionAVNetworkLevelStorePut store (d+1) next))) step).trans ?_
    apply congrArg (fun continuation=>Option.bind (electionAVMixedNetworkStoredStep bound rooted (d+1) x store) continuation)
    funext next
    exact ih _

attribute [local irreducible] electionAVLiteralMixedOuterRun electionAVMixedNetworkOuterRun

def electionAVLiteralMixedNetworkLevels (env : ElectionAVLiteralGlobalEnvironment) (rooted : ElectionAVMixedArray)
    (stock : List (Option ElectionAVMixedArray)) :
    Option (List (Option ElectionAVMixedArray)×ElectionAVNetworkLevelStore ElectionAVMixedDual) := do
  let globals←electionAVLiteralGlobalInitialize env
  let store←electionAVLiteralMixedOuterRun globals (rooted.length-1) rooted stock (rooted.length-1) (fun _=>none)
  pure (stock,store)

theorem election_AV_GLOBALS_MIXED_ENTIRE_actual_global_initialization_raw_STATES_SERIES_PROMOTION_and_WHOLE_NETWORK_LEVELS_preserve_ALL_native_returned_objects_or_FAILURES_AT_ALL_inputs_and_stocks
    (env : ElectionAVLiteralGlobalEnvironment) (rooted : ElectionAVMixedArray) (stock : List (Option ElectionAVMixedArray)) :
    electionAVLiteralMixedNetworkLevels env rooted stock=electionAVMixedNetworkOverrideLevels rooted stock := by
  rw [electionAVLiteralMixedNetworkLevels,election_AV_GLOBALS_ENTIRE_actual_TWENTY_FIVE_repeated_assignments_DERIVE_exact_STATES_SERIES_and_promotion_tables_from_ANY_initial_environment]
  dsimp only [Bind.bind,Pure.pure,Option.bind]
  rw [election_AV_GLOBALS_MIXED_ENTIRE_actual_raw_DESCENDING_network_run_preserves_ALL_native_stores_missing_X_and_arithmetic_FAILURES_at_EVERY_depth,electionAVMixedNetworkOverrideLevels]
  cases electionAVMixedNetworkOuterRun (rooted.length-1) rooted stock (rooted.length-1) (fun _=>none) <;> rfl

attribute [local irreducible] electionAVLiteralMixedNetworkLevels electionAVMixedNetworkOverrideLevels

theorem election_AV_GLOBALS_MIXED_ENTIRE_actual_raw_partial_step_trace_preserves_EVERY_real_higher_lookup_and_same_successful_write
    (bound : Nat) (rooted : ElectionAVMixedArray) (stock : List (Option ElectionAVMixedArray))
    (remaining : Nat) (store : ElectionAVNetworkLevelStore ElectionAVMixedDual) :
    ElectionAVNetworkPartialDescendingReadsSafe bound stock (electionAVLiteralMixedStoredStep electionAVLiteralGlobalTables bound rooted) remaining store ↔
      ElectionAVNetworkPartialDescendingReadsSafe bound stock (electionAVMixedNetworkStoredStep bound rooted) remaining store := by
  have same:electionAVLiteralMixedStoredStep electionAVLiteralGlobalTables bound rooted=electionAVMixedNetworkStoredStep bound rooted:=by
    funext level x store
    exact election_AV_GLOBALS_MIXED_ENTIRE_actual_stored_step_uses_SAME_returned_native_SV_DK_operands_and_errors bound rooted level x store
  rw [same]

/-- The actual signed-X constructor supplies the whole raw-global mixed
caller. All six coefficient dictionaries, flags, exact domains, full WORD
original graph interpretations and no-default read trace are derived. -/
theorem election_AV_GLOBALS_MIXED_ENTIRE_actual_original_signed_X_TO_WHOLE_raw_NETWORK_original_GRAPH_sources_STABILIZATION_ALL_WORDS_and_NO_missing_higher_reads
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) (positive : 0<bound) :
    ∃ stock native source,
      electionAVSignedXStock bound (electionAVSignedXGenuineRootedInput bound)=some stock ∧
      electionAVLiteralMixedNetworkLevels env (electionAVMixedSymZeroArray bound) stock=some (stock,native) ∧
      electionAVNetworkCycleWordOverrideLevels bound (electionAVSignedXSourceStock bound)=some (electionAVSignedXSourceStock bound,source) ∧
      ElectionAVMixedNetworkStoredModels bound native source ∧ ElectionAVNetworkStoredLevelsPositive source ∧
      ElectionAVNetworkLevelStoreDomain bound 0 native ∧ ElectionAVNetworkLevelStoreDomain bound 0 source ∧
      ElectionAVNetworkPartialDescendingReadsSafe bound stock
        (electionAVLiteralMixedStoredStep electionAVLiteralGlobalTables bound (electionAVMixedSymZeroArray bound)) bound (fun _=>none) ∧
      ElectionAVNetworkPartialDescendingReadsSafe bound (electionAVSignedXSourceStock bound)
        (fun d x store=>some (electionAVNetworkCycleWordStoredStep bound d x store)) bound (fun _=>none) ∧
      ElectionAVNetworkLevelStoreStable native ∧ ElectionAVNetworkLevelStoreStable source ∧
      ElectionAVNetworkOriginalProjectedStoreModels bound source ∧
      (∀ level,0<level→level≤bound→∃ actual,native level=some actual ∧ ∀ q pointed,
        ElectionAVMixedArrayModels bound (electionAVSourceDualColumn pointed (actual.series q))
          (electionAVSourceDualColumn pointed (electionAVNetworkOriginalProjectedAdamsSeries bound level q)) ∧
        ElectionAVMixedArrayModels bound (electionAVSourceDualColumn pointed (actual.primitive q))
          (electionAVSourceDualColumn pointed ((electionAVNetworkOriginalProjectedDerived bound level).primitive q)) ∧
        ElectionAVMixedArrayModels bound (electionAVSourceDualColumn pointed (actual.promoted q))
          (electionAVSourceDualColumn pointed ((electionAVNetworkOriginalProjectedDerived bound level).promoted q))) := by
  obtain ⟨stock,native,source,constructed,nDone,sDone,models,support,nDomain,sDomain,nSafe,sSafe,nStable,sStable,graph⟩:=
    election_AV_word_identification_ENTIRE_original_signed_X_TO_WHOLE_actual_NETWORK_original_GRAPH_sources_AND_STABILIZATION bound positive
  refine ⟨stock,native,source,constructed,
    (election_AV_GLOBALS_MIXED_ENTIRE_actual_global_initialization_raw_STATES_SERIES_PROMOTION_and_WHOLE_NETWORK_LEVELS_preserve_ALL_native_returned_objects_or_FAILURES_AT_ALL_inputs_and_stocks env _ stock).trans nDone,
    sDone,models,support,nDomain,sDomain,?_,sSafe,nStable,sStable,graph,?_⟩
  · exact (election_AV_GLOBALS_MIXED_ENTIRE_actual_raw_partial_step_trace_preserves_EVERY_real_higher_lookup_and_same_successful_write bound _ stock bound _).mpr nSafe
  · intro level levelPositive within
    exact election_AV_word_identification_ENTIRE_EVERY_actual_native_S_dS_P_dP_A_dA_read_models_original_GRAPH_WORD_ports
      bound native source models graph nDomain level levelPositive within

end


section

def electionAVLiteralBlockPGood {Dual : Type} (ops : ElectionAVNetworkDualOps Dual)
    (s : ElectionAVLiteralDictionary Dual) (mC mD : Dual) : Option Dual := do
  let ras0←s (electionOriginalElevenResidualLiteralKey .ras0)
  let ras1←s (electionOriginalElevenResidualLiteralKey .ras1)
  let ra1←s (electionOriginalElevenResidualLiteralKey .ra1)
  let rbs0←s (electionOriginalElevenResidualLiteralKey .rbs0)
  let rbs1←s (electionOriginalElevenResidualLiteralKey .rbs1)
  let rb1←s (electionOriginalElevenResidualLiteralKey .rb1)
  let c←s (electionOriginalElevenResidualLiteralKey .c)
  let d←s (electionOriginalElevenResidualLiteralKey .d)
  let a0:=ops.add ras0 [ras1,ra1]
  let b0:=ops.add rbs0 [rbs1,rb1]
  let pmr:=ops.mul a0 (ops.add (ops.scale mD 2) [ops.scale ops.one (-2),ops.scale d (-1)])
  let pmb:=ops.mul b0 (ops.add (ops.scale mC 2) [ops.scale ops.one (-2),ops.scale c (-1)])
  let cross:=ops.mul (ops.add mC [ops.scale ops.one (-1)]) (ops.add mD [ops.scale ops.one (-1)])
  let ge2c:=ops.add mC [ops.scale ops.one (-1),ops.scale c (-1)]
  let ge2d:=ops.add mD [ops.scale ops.one (-1),ops.scale d (-1)]
  let pme:=ops.add (ops.scale cross 4) [ops.scale (ops.mul c d) (-1),ops.scale ge2c 2,ops.scale ge2d 2]
  pure (ops.add pmr [pmb,pme])

theorem election_AV_GLOBALS_BLOCK_ENTIRE_actual_raw_PGOOD_strict_state_reads_compute_exact_native_multiedge_port
    {Dual : Type} (ops : ElectionAVNetworkDualOps Dual) (s : ElectionOriginalElevenResidual→Dual) (mC mD : Dual) :
    electionAVLiteralBlockPGood ops (electionAVLiteralDictionaryImage s) mC mD=some (electionAVBlockLiteralPGood ops s mC mD) := by
  simp only [electionAVLiteralBlockPGood,election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key]
  rfl

def electionAVLiteralBlockCompatible : List (ElectionAVLiteralStateKey×ElectionAVLiteralStateKey) :=
  [((2,0,some ("S",0)),(12,0,none)),((2,0,some ("S",1)),(12,0,none)),((2,1,none),(12,0,none)),
   ((4,0,some ("S",0)),(10,0,none)),((4,0,some ("S",1)),(10,0,none)),((4,1,none),(10,0,none)),
   ((10,0,none),(4,0,some ("P",0))),((10,0,none),(12,0,none)),((10,0,none),(14,0,none)),
   ((12,0,none),(2,0,some ("P",0))),((12,0,none),(10,0,none)),((12,0,none),(14,0,none))]

theorem election_AV_GLOBALS_BLOCK_ENTIRE_actual_TWELVE_compatible_raw_pairs_preserve_full_native_incidence_order :
    electionAVLiteralBlockCompatible=((.ras0,.d)::electionAVBlockLiteralIncidenceTail).map
      (fun pair=>(electionOriginalElevenResidualLiteralKey pair.fst,electionOriginalElevenResidualLiteralKey pair.snd)) := rfl

def electionAVLiteralBlockSPProducts {Dual : Type} (ops : ElectionAVNetworkDualOps Dual)
    (s p : ElectionAVLiteralDictionary Dual) : List (ElectionAVLiteralStateKey×ElectionAVLiteralStateKey)→Option (List Dual)
  | []=>some []
  | pair::rest=>do
    let left←s pair.fst
    let right←p pair.snd
    let later←electionAVLiteralBlockSPProducts ops s p rest
    pure (ops.mul left right::later)

def electionAVLiteralBlockSP {Dual : Type} (ops : ElectionAVNetworkDualOps Dual)
    (s p : ElectionAVLiteralDictionary Dual) : Option Dual := do
  let terms←electionAVLiteralBlockSPProducts ops s p electionAVLiteralBlockCompatible
  match terms with
  | []=>none
  | first::rest=>pure (ops.add first rest)

theorem election_AV_GLOBALS_BLOCK_ENTIRE_actual_raw_incidence_products_keep_EVERY_strict_read_pair_and_source_order
    {Dual : Type} (ops : ElectionAVNetworkDualOps Dual) (s p : ElectionOriginalElevenResidual→Dual)
    (pairs : List (ElectionOriginalElevenResidual×ElectionOriginalElevenResidual)) :
    electionAVLiteralBlockSPProducts ops (electionAVLiteralDictionaryImage s) (electionAVLiteralDictionaryImage p)
      (pairs.map (fun pair=>(electionOriginalElevenResidualLiteralKey pair.fst,electionOriginalElevenResidualLiteralKey pair.snd)))=
      some (pairs.map (fun pair=>ops.mul (s pair.fst) (p pair.snd))) := by
  induction pairs with
  | nil=>rfl
  | cons pair rest ih=>
    rw [List.map_cons,electionAVLiteralBlockSPProducts,election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key,
      election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key,ih]
    rfl

theorem election_AV_GLOBALS_BLOCK_ENTIRE_actual_TWELVE_raw_incidence_sum_equals_complete_native_SP_port
    {Dual : Type} (ops : ElectionAVNetworkDualOps Dual) (s p : ElectionOriginalElevenResidual→Dual) :
    electionAVLiteralBlockSP ops (electionAVLiteralDictionaryImage s) (electionAVLiteralDictionaryImage p)=some (electionAVBlockLiteralSP ops s p) := by
  rw [electionAVLiteralBlockSP,election_AV_GLOBALS_BLOCK_ENTIRE_actual_TWELVE_compatible_raw_pairs_preserve_full_native_incidence_order,
    election_AV_GLOBALS_BLOCK_ENTIRE_actual_raw_incidence_products_keep_EVERY_strict_read_pair_and_source_order]
  rfl

def electionAVLiteralBlockTerms {Dual : Type} (ops : ElectionAVNetworkDualOps Dual)
    (xd x2 exchange mC mD : Dual) (s p : ElectionAVLiteralDictionary Dual) (ring : Dual) : Option (ElectionAVBlockTermValues Dual) := do
  let pgood←electionAVLiteralBlockPGood ops s mC mD
  let bm:=ops.scale (ops.add (ops.mul (ops.mul xd xd) pgood) [exchange]) (mkRat 1 2)
  let sp←electionAVLiteralBlockSP ops s p
  let brm:=ops.scale (ops.mul (ops.mul xd xd) sp) (mkRat 1 2)
  let link:=ops.scale (ops.add (ops.mul xd xd) [x2]) (mkRat 1 2)
  pure ⟨link,ring,bm,brm,ops.add link [ring,bm,ops.scale brm (-1)]⟩

theorem election_AV_GLOBALS_BLOCK_ENTIRE_actual_raw_L_plus_R_plus_M_minus_RM_retains_ALL_five_native_outputs_and_BOTH_columns
    {Dual : Type} (ops : ElectionAVNetworkDualOps Dual) (xd x2 exchange mC mD : Dual)
    (s p : ElectionOriginalElevenResidual→Dual) (ring : Dual) :
    electionAVLiteralBlockTerms ops xd x2 exchange mC mD (electionAVLiteralDictionaryImage s) (electionAVLiteralDictionaryImage p) ring=
      some (electionAVBlockLiteralTerms ops xd x2 exchange mC mD s p ring) := by
  rw [electionAVLiteralBlockTerms,election_AV_GLOBALS_BLOCK_ENTIRE_actual_raw_PGOOD_strict_state_reads_compute_exact_native_multiedge_port]
  dsimp only [Bind.bind,Pure.pure,Option.bind]
  rw [election_AV_GLOBALS_BLOCK_ENTIRE_actual_TWELVE_raw_incidence_sum_equals_complete_native_SP_port]
  rfl

attribute [local irreducible] electionAVLiteralBlockPGood electionAVBlockLiteralPGood electionAVLiteralBlockSP electionAVBlockLiteralSP electionAVLiteralBlockTerms electionAVBlockLiteralTerms

def electionAVLiteralBlockExponentOperand (kind : ElectionAVBlockExponentKind)
    (fields : ElectionAVNetworkInnerRunResult ElectionAVMixedDual) : Option ElectionAVMixedArray :=
  match kind with
  | .cc=>do
    let c←electionAVLiteralDictionaryImage fields.series (electionOriginalElevenResidualLiteralKey .c)
    pure c.fst
  | .dd=>do
    let d←electionAVLiteralDictionaryImage fields.series (electionOriginalElevenResidualLiteralKey .d)
    pure d.fst
  | .pair=>do
    let c←electionAVLiteralDictionaryImage fields.series (electionOriginalElevenResidualLiteralKey .c)
    let d←electionAVLiteralDictionaryImage fields.series (electionOriginalElevenResidualLiteralKey .d)
    pure (electionAVMixedAdd c.fst [d.fst])

theorem election_AV_GLOBALS_BLOCK_ENTIRE_actual_raw_CC_DD_and_PAIR_operands_preserve_native_completed_S_keys
    (kind : ElectionAVBlockExponentKind) (fields : ElectionAVNetworkInnerRunResult ElectionAVMixedDual) :
    electionAVLiteralBlockExponentOperand kind fields=some (electionAVMixedBlockExponentOperand kind fields) := by
  cases kind <;> simp only [electionAVLiteralBlockExponentOperand,election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key] <;> rfl

def electionAVLiteralBlockExponentRun (kind : ElectionAVBlockExponentKind) (level : Nat) (rooted : ElectionAVMixedArray)
    (store : ElectionAVNetworkLevelStore ElectionAVMixedDual) : Nat→Option ElectionAVMixedArray
  | 0=>some (electionAVMixedZeroLike rooted)
  | steps+1=>do
    let previous←electionAVLiteralBlockExponentRun kind level rooted store steps
    let fields←store (electionAVBlockExponentStride level kind*(steps+1))
    let operand←electionAVLiteralBlockExponentOperand kind fields
    pure (electionAVMixedAdd previous [electionAVMixedScale operand (electionAVBlockExponentWeight kind (steps+1))])

theorem election_AV_GLOBALS_BLOCK_ENTIRE_actual_complete_raw_hC_hD_hPAIR_exponents_preserve_EVERY_read_and_native_failure
    (kind : ElectionAVBlockExponentKind) (level : Nat) (rooted : ElectionAVMixedArray)
    (store : ElectionAVNetworkLevelStore ElectionAVMixedDual) (steps : Nat) :
    electionAVLiteralBlockExponentRun kind level rooted store steps=electionAVMixedBlockExponentRun kind level rooted store steps := by
  induction steps with
  | zero=>rfl
  | succ steps ih=>
    rw [electionAVLiteralBlockExponentRun,electionAVMixedBlockExponentRun,ih]
    apply congrArg (fun continuation=>Option.bind (electionAVMixedBlockExponentRun kind level rooted store steps) continuation)
    funext previous
    apply congrArg (fun continuation=>Option.bind (store (electionAVBlockExponentStride level kind*(steps+1))) continuation)
    funext fields
    rw [election_AV_GLOBALS_BLOCK_ENTIRE_actual_raw_CC_DD_and_PAIR_operands_preserve_native_completed_S_keys]
    rfl

attribute [local irreducible] electionAVLiteralBlockExponentOperand electionAVMixedBlockExponentOperand electionAVLiteralBlockExponentRun electionAVMixedBlockExponentRun

def electionAVLiteralBlockTwoLevel (bound level : Nat) (rooted : ElectionAVMixedArray)
    (stock : List (Option ElectionAVMixedArray)) (store : ElectionAVNetworkLevelStore ElectionAVMixedDual) : Option (ElectionAVMixedArray×ElectionAVMixedArray) :=
  if 2*level≤bound then do
    let x←(stock[2*level]?).join
    let fields←store (2*level)
    let c←electionAVLiteralDictionaryImage fields.series (electionOriginalElevenResidualLiteralKey .c)
    let d←electionAVLiteralDictionaryImage fields.series (electionOriginalElevenResidualLiteralKey .d)
    pure (x,electionAVMixedAdd c.fst [d.fst])
  else some (electionAVMixedZeroLike rooted,electionAVMixedZeroLike rooted)

theorem election_AV_GLOBALS_BLOCK_ENTIRE_actual_guarded_raw_TWO_D_keys_preserve_native_onepair_X2_and_unselected_branch
    (bound level : Nat) (rooted : ElectionAVMixedArray) (stock : List (Option ElectionAVMixedArray))
    (store : ElectionAVNetworkLevelStore ElectionAVMixedDual) :
    electionAVLiteralBlockTwoLevel bound level rooted stock store=electionAVMixedBlockTwoLevel bound level rooted stock store := by
  rw [electionAVLiteralBlockTwoLevel,electionAVMixedBlockTwoLevel]
  by_cases inside:2*level≤bound
  · rw [ite_eq_left inside,ite_eq_left inside]
    apply congrArg (fun continuation=>Option.bind ((stock[2*level]?).join) continuation)
    funext x
    apply congrArg (fun continuation=>Option.bind (store (2*level)) continuation)
    funext fields
    rw [election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key,election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key]
    rfl
  · rw [ite_eq_right inside,ite_eq_right inside]

attribute [local irreducible] electionAVLiteralBlockTwoLevel electionAVMixedBlockTwoLevel

def electionAVLiteralBlockRingFactors (rooted : ElectionAVMixedArray) (level period : Nat)
    (xd : ElectionAVMixedDual) (currentA : ElectionOriginalElevenResidual→ElectionAVMixedDual)
    (stock : List (Option ElectionAVMixedArray)) (store : ElectionAVNetworkLevelStore ElectionAVMixedDual) : Option (ElectionAVMixedDual×ElectionAVMixedDual) :=
  if period=1 then do
    let c←electionAVLiteralDictionaryImage currentA (electionOriginalElevenResidualLiteralKey .c)
    let rap←electionAVLiteralDictionaryImage currentA (electionOriginalElevenResidualLiteralKey .rap)
    let e←electionAVLiteralDictionaryImage currentA (electionOriginalElevenResidualLiteralKey .e)
    pure (electionAVMixedDualMul xd c,electionAVMixedDualMul xd (electionAVMixedDualAdd rap [e]))
  else do
    let x←(stock[level*period]?).join
    let fields←store (level*period)
    let c←electionAVLiteralDictionaryImage fields.promoted (electionOriginalElevenResidualLiteralKey .c)
    let rap←electionAVLiteralDictionaryImage fields.promoted (electionOriginalElevenResidualLiteralKey .rap)
    let e←electionAVLiteralDictionaryImage fields.promoted (electionOriginalElevenResidualLiteralKey .e)
    pure ((electionAVMixedMul x c.fst,electionAVMixedZeroLike rooted),
      (electionAVMixedMul x (electionAVMixedAdd rap.fst [e.fst]),electionAVMixedZeroLike rooted))

theorem election_AV_GLOBALS_BLOCK_ENTIRE_actual_raw_ring_E_V_keys_preserve_live_dual_and_higher_zero_derivative_cases_and_failures
    (rooted : ElectionAVMixedArray) (level period : Nat) (xd : ElectionAVMixedDual)
    (currentA : ElectionOriginalElevenResidual→ElectionAVMixedDual) (stock : List (Option ElectionAVMixedArray))
    (store : ElectionAVNetworkLevelStore ElectionAVMixedDual) :
    electionAVLiteralBlockRingFactors rooted level period xd currentA stock store=electionAVMixedBlockRingFactors rooted level period xd currentA stock store := by
  rw [electionAVLiteralBlockRingFactors,electionAVMixedBlockRingFactors]
  by_cases live:period=1
  · rw [ite_eq_left live,ite_eq_left live]
    simp only [election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key]
    rfl
  · rw [ite_eq_right live,ite_eq_right live]
    apply congrArg (fun continuation=>Option.bind ((stock[level*period]?).join) continuation)
    funext x
    apply congrArg (fun continuation=>Option.bind (store (level*period)) continuation)
    funext fields
    simp only [election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key]
    rfl

attribute [local irreducible] electionAVLiteralBlockRingFactors electionAVMixedBlockRingFactors

def electionAVLiteralBlockRingOuterRun (bound level : Nat) (rooted : ElectionAVMixedArray)
    (xd : ElectionAVMixedDual) (currentA : ElectionOriginalElevenResidual→ElectionAVMixedDual)
    (stock : List (Option ElectionAVMixedArray)) (store : ElectionAVNetworkLevelStore ElectionAVMixedDual) :
    Nat→ElectionAVMixedDual→Option ElectionAVMixedDual
  | 0,initial=>some initial
  | steps+1,initial=>do
    let previous←electionAVLiteralBlockRingOuterRun bound level rooted xd currentA stock store steps initial
    let factors←electionAVLiteralBlockRingFactors rooted level (steps+1) xd currentA stock store
    let transfer:=electionAVBlockRingTransfer (electionAVMixedNetworkDualOps rooted) factors.fst factors.snd
    pure (electionAVBlockRingInnerRun (electionAVMixedNetworkDualOps rooted) transfer (steps+1) previous
      (electionAVBlockRingTop bound level (steps+1))).snd

theorem election_AV_GLOBALS_BLOCK_ENTIRE_actual_raw_TWO_BY_TWO_ring_driver_preserves_EVERY_matrix_power_trace_weight_extra_K_ONE_and_failure
    (bound level : Nat) (rooted : ElectionAVMixedArray) (xd : ElectionAVMixedDual)
    (currentA : ElectionOriginalElevenResidual→ElectionAVMixedDual) (stock : List (Option ElectionAVMixedArray))
    (store : ElectionAVNetworkLevelStore ElectionAVMixedDual) (steps : Nat) (initial : ElectionAVMixedDual) :
    electionAVLiteralBlockRingOuterRun bound level rooted xd currentA stock store steps initial=
      electionAVMixedBlockRingOuterRun bound level rooted xd currentA stock store steps initial := by
  induction steps with
  | zero=>rfl
  | succ steps ih=>
    rw [electionAVLiteralBlockRingOuterRun,electionAVMixedBlockRingOuterRun,ih]
    apply congrArg (fun continuation=>Option.bind (electionAVMixedBlockRingOuterRun bound level rooted xd currentA stock store steps initial) continuation)
    funext previous
    rw [election_AV_GLOBALS_BLOCK_ENTIRE_actual_raw_ring_E_V_keys_preserve_live_dual_and_higher_zero_derivative_cases_and_failures]

attribute [local irreducible] electionAVLiteralBlockRingOuterRun electionAVMixedBlockRingOuterRun


def electionAVLiteralMixedBlockLevel (globals : ElectionAVLiteralGlobalTables) (bound level : Nat) (rooted : ElectionAVMixedArray)
    (stock : List (Option ElectionAVMixedArray)) (store : ElectionAVNetworkLevelStore ElectionAVMixedDual) :
    Option (ElectionAVBlockTermValues ElectionAVMixedDual) := do
  let x←(stock[level]?).join
  let fields←store level
  let sd←electionAVLiteralDictionaryBuild globals.states (electionAVLiteralDictionaryImage fields.series)
  let pd←electionAVLiteralDictionaryBuild globals.states (electionAVLiteralDictionaryImage fields.primitive)
  let hC←electionAVLiteralBlockExponentRun .cc level rooted store (bound/level)
  let hD←electionAVLiteralBlockExponentRun .dd level rooted store (bound/level)
  let mC←electionAVMixedExp hC
  let mD←electionAVMixedExp hD
  let hpair←electionAVLiteralBlockExponentRun .pair level rooted store (bound/(2*level))
  let h←electionAVMixedExp hpair
  let two←electionAVLiteralBlockTwoLevel bound level rooted stock store
  let one:=(electionAVMixedZeroLike rooted).set 0 (.inr 1)
  let xd:=(x,one)
  let c←sd (electionOriginalElevenResidualLiteralKey .c)
  let d←sd (electionOriginalElevenResidualLiteralKey .d)
  let mc:=(mC,electionAVMixedMul mC c.snd)
  let md:=(mD,electionAVMixedMul mD d.snd)
  let barPM:=electionAVMixedBlockBarPM rooted h two.snd
  let exchange:=(electionAVMixedMul two.fst barPM,electionAVMixedZeroLike rooted)
  let ring←electionAVLiteralBlockRingOuterRun bound level rooted xd fields.promoted stock store (bound/level)
    (electionAVMixedNetworkDualOps rooted).zero
  electionAVLiteralBlockTerms (electionAVMixedNetworkDualOps rooted) xd (two.fst,electionAVMixedZeroLike rooted) exchange mc md sd pd ring

theorem election_AV_GLOBALS_BLOCK_ENTIRE_actual_complete_raw_LEVEL_preserves_ALL_native_L_R_M_RM_TOTAL_outputs_and_EVERY_failure_at_ALL_inputs
    (bound level : Nat) (rooted : ElectionAVMixedArray) (stock : List (Option ElectionAVMixedArray))
    (store : ElectionAVNetworkLevelStore ElectionAVMixedDual) :
    electionAVLiteralMixedBlockLevel electionAVLiteralGlobalTables bound level rooted stock store=
      electionAVMixedBlockLevel bound level rooted stock store := by
  rw [electionAVLiteralMixedBlockLevel,electionAVMixedBlockLevel]
  apply congrArg (fun continuation=>Option.bind ((stock[level]?).join) continuation)
  funext x
  apply congrArg (fun continuation=>Option.bind (store level) continuation)
  funext fields
  have sd:=election_AV_GLOBALS_ENTIRE_actual_complete_comprehension_DERIVES_all_and_only_original_dictionary_keys
    (electionAVLiteralDictionaryImage fields.series) fields.series
    (election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key fields.series)
  have pd:=election_AV_GLOBALS_ENTIRE_actual_complete_comprehension_DERIVES_all_and_only_original_dictionary_keys
    (electionAVLiteralDictionaryImage fields.primitive) fields.primitive
    (election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key fields.primitive)
  rw [sd]
  dsimp only [Bind.bind,Pure.pure,Option.bind]
  rw [pd]
  dsimp only [Bind.bind,Pure.pure,Option.bind]
  rw [election_AV_GLOBALS_BLOCK_ENTIRE_actual_complete_raw_hC_hD_hPAIR_exponents_preserve_EVERY_read_and_native_failure,
    election_AV_GLOBALS_BLOCK_ENTIRE_actual_complete_raw_hC_hD_hPAIR_exponents_preserve_EVERY_read_and_native_failure,
    election_AV_GLOBALS_BLOCK_ENTIRE_actual_complete_raw_hC_hD_hPAIR_exponents_preserve_EVERY_read_and_native_failure,
    election_AV_GLOBALS_BLOCK_ENTIRE_actual_guarded_raw_TWO_D_keys_preserve_native_onepair_X2_and_unselected_branch,
    election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key,
    election_AV_GLOBALS_ENTIRE_actual_image_lookup_HAS_every_original_source_key]
  dsimp only [Bind.bind,Pure.pure,Option.bind]
  rw [election_AV_GLOBALS_BLOCK_ENTIRE_actual_raw_TWO_BY_TWO_ring_driver_preserves_EVERY_matrix_power_trace_weight_extra_K_ONE_and_failure]
  simp only [election_AV_GLOBALS_BLOCK_ENTIRE_actual_raw_L_plus_R_plus_M_minus_RM_retains_ALL_five_native_outputs_and_BOTH_columns]
  all_goals rfl

attribute [local irreducible] electionAVLiteralMixedBlockLevel electionAVMixedBlockLevel

def electionAVLiteralMixedBlockLevelsRun (globals : ElectionAVLiteralGlobalTables) (bound : Nat) (rooted : ElectionAVMixedArray)
    (stock : List (Option ElectionAVMixedArray)) (network : ElectionAVNetworkLevelStore ElectionAVMixedDual) :
    Nat→Option (ElectionAVBlockOutputStore ElectionAVMixedDual)
  | 0=>some (fun _=>none)
  | steps+1=>do
    let previous←electionAVLiteralMixedBlockLevelsRun globals bound rooted stock network steps
    let result←electionAVLiteralMixedBlockLevel globals bound (bound-steps) rooted stock network
    pure (electionAVBlockOutputPut previous (bound-steps) result)

theorem election_AV_GLOBALS_BLOCK_ENTIRE_actual_raw_DESCENDING_BLOCK_run_preserves_EVERY_same_NETWORK_read_out_prime_write_and_failure_at_EVERY_prefix
    (bound : Nat) (rooted : ElectionAVMixedArray) (stock : List (Option ElectionAVMixedArray))
    (network : ElectionAVNetworkLevelStore ElectionAVMixedDual) (steps : Nat) :
    electionAVLiteralMixedBlockLevelsRun electionAVLiteralGlobalTables bound rooted stock network steps=
      electionAVMixedBlockLevelsRun bound rooted stock network steps := by
  induction steps with
  | zero=>rfl
  | succ steps ih=>
    rw [electionAVLiteralMixedBlockLevelsRun,electionAVMixedBlockLevelsRun,ih]
    apply congrArg (fun continuation=>Option.bind (electionAVMixedBlockLevelsRun bound rooted stock network steps) continuation)
    funext previous
    rw [election_AV_GLOBALS_BLOCK_ENTIRE_actual_complete_raw_LEVEL_preserves_ALL_native_L_R_M_RM_TOTAL_outputs_and_EVERY_failure_at_ALL_inputs]

attribute [local irreducible] electionAVLiteralMixedBlockLevelsRun electionAVMixedBlockLevelsRun electionAVLiteralMixedNetworkLevels electionAVMixedNetworkOverrideLevels

/-- SAME actual raw-global network return is consumed before any block
level. Its X list/store feed every strict raw key and both output columns. -/
def electionAVLiteralMixedBlockOverrideLevels (env : ElectionAVLiteralGlobalEnvironment) (rooted : ElectionAVMixedArray)
    (stock : List (Option ElectionAVMixedArray)) : Option (ElectionAVBlockOutputStore ElectionAVMixedDual) := do
  let (supplied,network)←electionAVLiteralMixedNetworkLevels env rooted stock
  electionAVLiteralMixedBlockLevelsRun electionAVLiteralGlobalTables (rooted.length-1) rooted supplied network (rooted.length-1)

theorem election_AV_GLOBALS_BLOCK_ENTIRE_actual_global_NETWORK_then_WHOLE_raw_BLOCK_caller_preserves_COMPLETE_native_outcomes_and_outputs_ALL_inputs_and_stocks
    (env : ElectionAVLiteralGlobalEnvironment) (rooted : ElectionAVMixedArray) (stock : List (Option ElectionAVMixedArray)) :
    electionAVLiteralMixedBlockOverrideLevels env rooted stock=electionAVMixedBlockOverrideLevels rooted stock := by
  rw [electionAVLiteralMixedBlockOverrideLevels,electionAVMixedBlockOverrideLevels,
    election_AV_GLOBALS_MIXED_ENTIRE_actual_global_initialization_raw_STATES_SERIES_PROMOTION_and_WHOLE_NETWORK_LEVELS_preserve_ALL_native_returned_objects_or_FAILURES_AT_ALL_inputs_and_stocks]
  apply congrArg (fun continuation=>Option.bind (electionAVMixedNetworkOverrideLevels rooted stock) continuation)
  funext packet
  exact election_AV_GLOBALS_BLOCK_ENTIRE_actual_raw_DESCENDING_BLOCK_run_preserves_EVERY_same_NETWORK_read_out_prime_write_and_failure_at_EVERY_prefix _ _ _ _ _

attribute [local irreducible] electionAVLiteralMixedBlockOverrideLevels electionAVMixedBlockOverrideLevels

def electionAVLiteralMixedBlockReturnedColumns (env : ElectionAVLiteralGlobalEnvironment) (rooted : ElectionAVMixedArray)
    (stock : List (Option ElectionAVMixedArray)) : Option ((Nat→Option ElectionAVMixedArray)×(Nat→Option ElectionAVMixedArray)) :=
  (electionAVLiteralMixedBlockOverrideLevels env rooted stock).map (fun store=>(electionAVBlockOutputColumn false store,electionAVBlockOutputColumn true store))

theorem election_AV_GLOBALS_BLOCK_ENTIRE_actual_WHOLE_literal_source_returns_SAME_out_and_prime_dictionaries_including_ALL_failures
    (env : ElectionAVLiteralGlobalEnvironment) (rooted : ElectionAVMixedArray) (stock : List (Option ElectionAVMixedArray)) :
    electionAVLiteralMixedBlockReturnedColumns env rooted stock=electionAVMixedBlockReturnedColumns rooted stock := by
  rw [electionAVLiteralMixedBlockReturnedColumns,electionAVMixedBlockReturnedColumns,
    election_AV_GLOBALS_BLOCK_ENTIRE_actual_global_NETWORK_then_WHOLE_raw_BLOCK_caller_preserves_COMPLETE_native_outcomes_and_outputs_ALL_inputs_and_stocks]

/-- Full original L/R/M/RM/B specifications of the SAME actual source
level, tied to the SAME complete native output by both WORD columns. -/
def ElectionAVLiteralBlockOriginalFiveGraphModels (bound level : Nat)
    (native : ElectionAVBlockTermValues ElectionAVMixedDual) (source : ElectionAVBlockTermValues ElectionAVSourceCycleDual) : Prop :=
  ElectionAVBlockTermsModels (ElectionAVMixedNetworkDualModels bound) native source ∧
    ElectionRMTRingRootedLevelDualModels bound level source.link (electionLOriginalLiteralBareLinkBodyDual bound) ∧
    ElectionRMTRingRootedLevelDualModels bound level source.ring
      (electionRMTRootedMarkedRBaseSpecificationDictionary bound,electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary bound) ∧
    ElectionRMTRingRootedLevelDualModels bound level source.multiedge (electionMOriginalLiteralBareMultiedgeBodyDual bound) ∧
    ElectionAVNetworkWordDualSame source.incidence (electionRMOriginalBRMLevelSource false bound level,electionRMOriginalBRMLevelSource true bound level) ∧
    ElectionRMTRingRootedLevelDualModels bound level source.total (electionBOriginalLiteralBareTotalBodyDual bound)

/-- This is the entire original signed constructor -> raw-global
NETWORK -> raw-key BLOCK source, with all five independently counted
graph terms at EVERY retained level, not an assumed block grammar. -/
theorem election_AV_GLOBALS_BLOCK_ENTIRE_actual_original_signed_constructor_THROUGH_WHOLE_raw_NETWORK_BLOCK_RETURNS_ALL_original_L_R_M_RM_B_GRAPH_ports_exact_domains_and_OUT_PRIME
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) (positive : 0<bound) :
    ∃ stock native source out expected,
      electionAVSignedXStock bound (electionAVSignedXGenuineRootedInput bound)=some stock ∧
      electionAVLiteralMixedNetworkLevels env (electionAVMixedSymZeroArray bound) stock=some (stock,native) ∧
      electionAVNetworkCycleWordOverrideLevels bound (electionAVSignedXSourceStock bound)=some (electionAVSignedXSourceStock bound,source) ∧
      electionAVLiteralMixedBlockOverrideLevels env (electionAVMixedSymZeroArray bound) stock=some out ∧
      electionAVSourceBlockOverrideLevels bound (electionAVSignedXSourceStock bound)=some expected ∧
      ElectionAVBlockOutputDomain bound 0 out ∧ ElectionAVBlockOutputDomain bound 0 expected ∧
      electionAVLiteralMixedBlockReturnedColumns env (electionAVMixedSymZeroArray bound) stock=
        some (electionAVBlockOutputColumn false out,electionAVBlockOutputColumn true out) ∧
      (∀ level result,out level=some result→∃ counted,expected level=some counted ∧
        ElectionAVLiteralBlockOriginalFiveGraphModels bound level result counted) := by
  obtain ⟨stock,native,source,constructed,nDone,sDone,nModels,support,nDomain,sDomain,nSafe,sSafe,nStable,sStable,graph,ports⟩:=
    election_AV_GLOBALS_MIXED_ENTIRE_actual_original_signed_X_TO_WHOLE_raw_NETWORK_original_GRAPH_sources_STABILIZATION_ALL_WORDS_and_NO_missing_higher_reads env bound positive
  obtain ⟨actual,actualDone,actualModels⟩:=election_AV_signed_X_ENTIRE_actual_constructor_on_original_rooted_input_DERIVES_complete_SOURCE_stock bound positive
  have stockEq:stock=actual:=Option.some.inj (constructed.symm.trans actualDone)
  have stockModels:=election_AV_mixed_outer_ENTIRE_actual_signed_X_constructor_stock_models_DERIVE_complete_outer_inputs bound stock (stockEq.symm ▸actualModels)
  have width:(electionAVMixedSymZeroArray bound).length=bound+1:=List.length_replicate
  obtain ⟨out,expected,nRun,sRun,output,nOut,sOut⟩:=election_AV_block_ENTIRE_actual_descending_execution_succeeds_ALL_levels_ALL_WORDS_exact_keys
    bound (electionAVMixedSymZeroArray bound) width stock (electionAVSignedXSourceStock bound) stockModels native source nModels nDomain support bound (Nat.le_refl bound)
  have done:electionAVLiteralMixedBlockOverrideLevels env (electionAVMixedSymZeroArray bound) stock=some out:=by
    rw [electionAVLiteralMixedBlockOverrideLevels,nDone]
    dsimp only [Bind.bind,Pure.pure,Option.bind]
    rw [width,Nat.add_sub_cancel,election_AV_GLOBALS_BLOCK_ENTIRE_actual_raw_DESCENDING_BLOCK_run_preserves_EVERY_same_NETWORK_read_out_prime_write_and_failure_at_EVERY_prefix]
    exact nRun
  have sourceRun:electionAVSourceBlockOverrideLevels bound (electionAVSignedXSourceStock bound)=some expected:=by
    rw [electionAVSourceBlockOverrideLevels,sDone]
    exact sRun
  have nativeOutDomain:ElectionAVBlockOutputDomain bound 0 out:=by simpa only [Nat.sub_self] using nOut
  refine ⟨stock,native,source,out,expected,constructed,nDone,sDone,done,sourceRun,nativeOutDomain,?_,?_,?_⟩
  · simpa only [Nat.sub_self] using sOut
  · rw [electionAVLiteralMixedBlockReturnedColumns,done]
    rfl
  · intro level result present
    have limits:=(nativeOutDomain level).mp ⟨result,present⟩
    have related:=output level
    rw [present] at related
    cases found:expected level with
    | none=>rw [found] at related;cases related
    | some counted=>
      rw [found] at related
      have called:=election_RM_production_ENTIRE_actual_descending_SOURCE_retained_outputs_HAVE_same_COMPLETE_level_call
        bound (electionAVSignedXSourceStock bound) source bound expected sRun level counted found
      exact ⟨counted,rfl,related,
        election_L_production_ENTIRE_actual_COMPLETE_SOURCE_level_BOTH_link_columns_ARE_original_BODY_ROOTED_LEVEL bound level limits.1 limits.2 source sDomain graph counted called,
        election_R_production_ENTIRE_actual_COMPLETE_SOURCE_level_BOTH_ring_columns_ARE_original_GRAPH_BODY_ROOTED_LEVEL bound level limits.1 limits.2 source sDomain graph counted called,
        election_M_rooted_ENTIRE_actual_COMPLETE_SOURCE_level_BOTH_multiedge_columns_ARE_original_literal_BODY_ROOTED_LEVEL bound level limits.1 limits.2 source sDomain graph counted called,
        election_RM_production_ENTIRE_actual_COMPLETE_SOURCE_level_BOTH_columns_ARE_original_WHOLE_BRM_graph_sources bound level limits.1 limits.2 source sDomain graph counted called,
        election_B_production_ENTIRE_actual_COMPLETE_SOURCE_level_BOTH_total_columns_ARE_original_signed_BODY_ROOTED_LEVEL bound level limits.1 limits.2 source sDomain graph counted called⟩

theorem election_AV_GLOBALS_BLOCK_ENTIRE_actual_original_signed_constructor_WHOLE_raw_BLOCK_ALL_retained_TOTAL_getters_COUNT_complete_original_GRAPH_populations_at_EVERY_degree_profile_and_column
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) (positive : 0<bound) :
    ∃ stock out,
      electionAVSignedXStock bound (electionAVSignedXGenuineRootedInput bound)=some stock ∧
      electionAVLiteralMixedBlockOverrideLevels env (electionAVMixedSymZeroArray bound) stock=some out ∧
      ElectionAVBlockOutputDomain bound 0 out ∧
      ∀ level result,out level=some result→∃ levelPositive : 0<level,∀ pointed degree profile,
        electionRationalCycleGet (electionAVRingTerms (electionAVMixedRead (electionAVSourceDualColumn pointed result.total) degree))
          (unrestrictedCycleProfileWord profile)=
          if degree≤bound ∧ numericCycleProfileWeight profile=degree then
            if 1∈unrestrictedCycleProfileWord profile then 0 else
              if numericCycleProfileWeight profile≤bound ∧ NumericCycleProfileDivisible profile level then
                mkRat (electionBOriginalWholeBlockNumericSourceCount pointed (numericCycleProfileQuotient profile level levelPositive) : Int)
                  (numericCycleCentralizerFactor (numericCycleProfileQuotient profile level levelPositive)) else 0
          else 0 := by
  obtain ⟨stock,native,source,out,expected,constructed,nDone,sDone,done,sRun,nDomain,sDomain,counts⟩:=
    election_B_production_ENTIRE_original_signed_CONSTRUCTOR_NETWORK_WHOLE_NATIVE_BLOCK_override_exact_domain_ALL_retained_TOTAL_queries_HAVE_full_original_GRAPH_counts bound positive
  exact ⟨stock,out,constructed,
    (election_AV_GLOBALS_BLOCK_ENTIRE_actual_global_NETWORK_then_WHOLE_raw_BLOCK_caller_preserves_COMPLETE_native_outcomes_and_outputs_ALL_inputs_and_stocks env _ stock).trans done,nDomain,counts⟩


/-- Actual WHOLE raw block output at level1, BOTH ordinary/protected
columns and EVERY physical permutation. Zero/unit/overflow cases and
centralizer multiplication/floor/toNat remain the original ones. -/
theorem election_AV_GLOBALS_BLOCK_ENTIRE_actual_signed_constructor_WHOLE_raw_BLOCK_OUT_PRIME_INTEGER_getter_COUNTS_EVERY_original_PHYSICAL_GRAPH_population
    {U : Type} (env : ElectionAVLiteralGlobalEnvironment) (vertices : FiniteListing U) (permutation : LabelIso U U)
    (bound : Nat) (positive : 0<bound) :
    ∃ stock out result,
      electionAVSignedXStock bound (electionAVSignedXGenuineRootedInput bound)=some stock ∧
      electionAVLiteralMixedBlockOverrideLevels env (electionAVMixedSymZeroArray bound) stock=some out ∧
      ElectionAVBlockOutputDomain bound 0 out ∧ out 1=some result ∧
      electionAVLiteralMixedBlockReturnedColumns env (electionAVMixedSymZeroArray bound) stock=
        some (electionAVBlockOutputColumn false out,electionAVBlockOutputColumn true out) ∧
      ∀ pointed,
        (electionRationalCycleGet (electionAVRingTerms (electionAVMixedRead (electionAVSourceDualColumn pointed result.total) vertices.elements.length))
          (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))*
          (electionSourceCycleCentralizer (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation)) : Rat)).floor.toNat=
          if 1∈unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation) then 0 else
            if vertices.elements.length≤bound then
              (if pointed then finiteCardinality ⟨electionNetworkIntrinsicProtectedFixedGraphListing unitListing vertices permutation⟩
               else finiteCardinality ⟨electionBlockTreeOriginalFixedMarkedGraphListing vertices permutation⟩) else 0 := by
  obtain ⟨stock,native,source,out,expected,constructed,nDone,sDone,done,sRun,nDomain,sDomain,models⟩:=
    election_B_L_production_ENTIRE_original_signed_CONSTRUCTOR_NETWORK_WHOLE_NATIVE_BLOCK_override_ALL_levels_BOTH_original_link_TOTAL_count_sources_exact_domain bound positive
  have rawDone:electionAVLiteralMixedBlockOverrideLevels env (electionAVMixedSymZeroArray bound) stock=some out:=
    (election_AV_GLOBALS_BLOCK_ENTIRE_actual_global_NETWORK_then_WHOLE_raw_BLOCK_caller_preserves_COMPLETE_native_outcomes_and_outputs_ALL_inputs_and_stocks env _ stock).trans done
  obtain ⟨result,present⟩:=(nDomain 1).mpr ⟨by omega,by omega⟩
  have counts:=models 1 result present
  have selected (pointed : Bool) : ElectionAVMixedArrayModels bound (electionAVSourceDualColumn pointed result.total) (electionBOriginalTotalLevelSource pointed bound 1):=by
    cases pointed with
    | false=>exact counts.2.2.1
    | true=>exact counts.2.2.2
  refine ⟨stock,out,result,constructed,rawDone,nDomain,present,?_,?_⟩
  · rw [electionAVLiteralMixedBlockReturnedColumns,rawDone]
    rfl
  · intro pointed
    have getter:=election_B_production_ENTIRE_actual_native_TOTAL_physical_WORD_getter_EQUALS_original_SOURCE_WITH_overflow
      pointed bound 1 (by omega) _ (selected pointed) (actualPermutationNumericProfile vertices permutation)
    rw [actual_permutation_numeric_profile_weight] at getter
    rw [getter,election_source_cycle_centralizer_ENTIRE_numeric_profile]
    exact election_B_level_ENTIRE_actual_literal_TOTAL_BOTH_columns_level_ONE_native_INTEGER_FULL_original_PHYSICAL_GRAPH_counts_EVERY_N pointed vertices permutation bound

end


section

/-- The actual numeric branch of mixed Python dispatch. This retains
every rational cell and its physical position, including all zeroes. -/
def electionAVRationalArray (values : RationalPolynomial) : ElectionAVMixedArray :=
  values.map Sum.inr

theorem election_AV_numeric_dispatch_ENTIRE_read (values : RationalPolynomial) (n : Nat) :
    electionAVMixedRead (electionAVRationalArray values) n=.inr (rationalPolynomialRead values n) := by
  induction values generalizing n with
  | nil=>rfl
  | cons a values ih=>cases n with
    | zero=>rfl
    | succ n=>exact ih n

theorem election_AV_numeric_dispatch_ENTIRE_set (values : RationalPolynomial) (n : Nat) (value : Rat) :
    (electionAVRationalArray values).set n (.inr value)=electionAVRationalArray (values.set n value) := by
  induction values generalizing n with
  | nil=>rfl
  | cons a values ih=>cases n with
    | zero=>rfl
    | succ n=>exact congrArg (List.cons (.inr a)) (ih n)

theorem election_AV_numeric_dispatch_ENTIRE_zero_like (values : RationalPolynomial) :
    electionAVMixedZeroLike (electionAVRationalArray values)=electionAVRationalArray (electionAVSourcePolynomialZeroLike values) := by
  rw [electionAVMixedZeroLike,election_AV_numeric_dispatch_ENTIRE_read]
  simp only [electionAVRationalArray,electionAVSourcePolynomialZeroLike,List.map_map,Function.comp_def,electionAVRingMul,Rat.mul_zero]

theorem election_AV_numeric_dispatch_ENTIRE_sum (values : List Rat) :
    electionAVMixedSum (values.map Sum.inr)=.inr values.sum := by
  have fold (xs : List Rat) (a : Rat) :
      (xs.map Sum.inr).foldl electionAVRingAdd (.inr a)=.inr (a+xs.sum) := by
    induction xs generalizing a with
    | nil=>simp only [List.map_nil,List.foldl_nil,List.sum_nil,Rat.add_zero]
    | cons x xs ih=>
      simp only [List.map_cons,List.foldl_cons,electionAVRingAdd,ih,List.sum_cons,Rat.add_assoc]
  simpa only [electionAVMixedSum,Rat.zero_add] using fold values 0

theorem election_AV_numeric_dispatch_ENTIRE_add (first : RationalPolynomial) (rest : List RationalPolynomial) :
    electionAVMixedAdd (electionAVRationalArray first) (rest.map electionAVRationalArray)=
      electionAVRationalArray (electionAVSourcePolynomialAdd first rest) := by
  have width:(electionAVRationalArray first).length=first.length:=List.length_map _
  rw [electionAVMixedAdd,width]
  change List.ofFn _=(List.ofFn (fun i : Fin first.length=>((first::rest).map (fun a=>rationalPolynomialRead a i.val)).sum)).map Sum.inr
  rw [List.map_ofFn]
  congr 1
  funext i
  have cells : ((electionAVRationalArray first)::rest.map electionAVRationalArray).map
      (fun a=>electionAVMixedRead a i.val)=((first::rest).map (fun a=>rationalPolynomialRead a i.val)).map Sum.inr := by
    change ((first::rest).map electionAVRationalArray).map _=_
    simp only [List.map_map,Function.comp_def,election_AV_numeric_dispatch_ENTIRE_read]
  rw [cells,election_AV_numeric_dispatch_ENTIRE_sum]
  rfl

theorem election_AV_numeric_dispatch_ENTIRE_scale (values : RationalPolynomial) (scalar : Rat) :
    electionAVMixedScale (electionAVRationalArray values) scalar=
      electionAVRationalArray (electionAVSourcePolynomialScale values scalar) := by
  simp only [electionAVMixedScale,electionAVSourcePolynomialScale,electionAVRationalArray,List.map_map,Function.comp_def,electionAVRingMul]

theorem election_AV_numeric_dispatch_ENTIRE_add_at (values : RationalPolynomial) (n : Nat) (value : Rat) :
    electionAVMixedAddAt (electionAVRationalArray values) n (.inr value)=
      electionAVRationalArray (rationalPolynomialAddAt values n value) := by
  rw [electionAVMixedAddAt,election_AV_numeric_dispatch_ENTIRE_read,electionAVRingAdd,election_AV_numeric_dispatch_ENTIRE_set]
  rfl

theorem election_AV_numeric_dispatch_ENTIRE_mul_row (width i : Nat) (first last out : RationalPolynomial) :
    electionAVMixedMulRow width i (electionAVRationalArray first) (electionAVRationalArray last) (electionAVRationalArray out)=
      electionAVRationalArray (electionAVSourcePolynomialMulRow width i first last out) := by
  have fold (js : List Nat) (stored : RationalPolynomial) :
      js.foldl (fun s j=>if electionAVRingBool (electionAVMixedRead (electionAVRationalArray last) j)=false then s else
        electionAVMixedAddAt s (i+j) (electionAVRingMul (electionAVMixedRead (electionAVRationalArray first) i)
          (electionAVMixedRead (electionAVRationalArray last) j))) (electionAVRationalArray stored)=
      electionAVRationalArray (js.foldl (fun s j=>if rationalPolynomialRead last j=0 then s else
        rationalPolynomialAddAt s (i+j) (rationalPolynomialRead first i*rationalPolynomialRead last j)) stored) := by
    induction js generalizing stored with
    | nil=>rfl
    | cons j js ih=>
      simp only [List.foldl_cons,election_AV_numeric_dispatch_ENTIRE_read,electionAVRingBool,electionAVRingMul]
      by_cases zero:rationalPolynomialRead last j=0
      · simp only [zero,ne_eq,not_true_eq_false,decide_false,ite_true]
        simpa only [election_AV_numeric_dispatch_ENTIRE_read,electionAVRingBool,electionAVRingMul] using ih stored
      · simp only [zero,ne_eq,not_false_eq_true,decide_true,Bool.true_eq_false,ite_false,
          election_AV_numeric_dispatch_ENTIRE_add_at]
        simpa only [election_AV_numeric_dispatch_ENTIRE_read,electionAVRingBool,electionAVRingMul] using ih (rationalPolynomialAddAt stored (i+j) (rationalPolynomialRead first i*rationalPolynomialRead last j))
  unfold electionAVMixedMulRow electionAVSourcePolynomialMulRow
  rw [election_AV_numeric_dispatch_ENTIRE_read]
  by_cases zero:rationalPolynomialRead first i=0
  · simp only [zero,electionAVRingBool,ne_eq,not_true_eq_false,decide_false,ite_true]
  · simp only [zero,electionAVRingBool,ne_eq,not_false_eq_true,decide_true,Bool.true_eq_false,ite_false]
    simpa only [election_AV_numeric_dispatch_ENTIRE_read,electionAVRingBool] using fold (List.range (width-i)) out

theorem election_AV_numeric_dispatch_ENTIRE_mul (first last : RationalPolynomial) :
    electionAVMixedMul (electionAVRationalArray first) (electionAVRationalArray last)=
      electionAVRationalArray (electionAVSourcePolynomialMul first last) := by
  have fold (is : List Nat) (out : RationalPolynomial) :
      is.foldl (fun s i=>electionAVMixedMulRow first.length i (electionAVRationalArray first) (electionAVRationalArray last) s)
        (electionAVRationalArray out)=
      electionAVRationalArray (is.foldl (fun s i=>electionAVSourcePolynomialMulRow first.length i first last s) out) := by
    induction is generalizing out with
    | nil=>rfl
    | cons i is ih=>rw [List.foldl_cons,List.foldl_cons,election_AV_numeric_dispatch_ENTIRE_mul_row,ih]
  simp only [electionAVMixedMul,electionAVRationalArray,List.length_map]
  change (List.range first.length).foldl _ (electionAVMixedZeroLike (electionAVRationalArray first))=_
  rw [election_AV_numeric_dispatch_ENTIRE_zero_like]
  exact fold _ _

theorem election_AV_numeric_dispatch_ENTIRE_exp_step (content stored : RationalPolynomial) (n : Nat) (positive : 0<n) :
    electionAVMixedExpStep (electionAVRationalArray content) (electionAVRationalArray stored) n=
      some (electionAVRationalArray (electionAVSourcePolynomialExpStep content stored n)) := by
  have nonzero:(n:Rat)≠0:=fun same=>Nat.ne_of_gt positive (Rat.natCast_eq_zero_iff.mp same)
  have numerator:electionAVMixedExpNumerator (electionAVRationalArray content) (electionAVRationalArray stored) n=
      .inr (((List.range n).map (fun index=>((index+1:Nat):Rat)*rationalPolynomialRead content (index+1)*
        rationalPolynomialRead stored (n-(index+1)))).sum) := by
    have term (index : Nat) : electionAVMixedExpTerm (electionAVRationalArray content) (electionAVRationalArray stored) n index=
        .inr (((index+1:Nat):Rat)*rationalPolynomialRead content (index+1)*rationalPolynomialRead stored (n-(index+1))) := by
      rw [electionAVMixedExpTerm,election_AV_numeric_dispatch_ENTIRE_read,election_AV_numeric_dispatch_ENTIRE_read,electionAVRingMul,electionAVRingMul]
    unfold electionAVMixedExpNumerator
    rw [show electionAVMixedExpTerm (electionAVRationalArray content) (electionAVRationalArray stored) n=
      (fun index=>.inr (((index+1:Nat):Rat)*rationalPolynomialRead content (index+1)*rationalPolynomialRead stored (n-(index+1)))) from funext term]
    have combined:=election_AV_numeric_dispatch_ENTIRE_sum ((List.range n).map (fun index=>((index+1:Nat):Rat)*rationalPolynomialRead content (index+1)*rationalPolynomialRead stored (n-(index+1))))
    simpa only [List.map_map,Function.comp_def] using combined
  rw [electionAVMixedExpStep,numerator,electionAVRingDiv,ite_eq_right nonzero]
  simp only [Option.map_some,election_AV_numeric_dispatch_ENTIRE_set,electionAVSourcePolynomialExpStep]

theorem election_AV_numeric_dispatch_ENTIRE_exp_states (content : RationalPolynomial) (nonempty : content≠[]) (steps : Nat) :
    electionAVMixedExpState (electionAVRationalArray content) steps=
      some (electionAVRationalArray (electionAVSourcePolynomialExpState content steps)) := by
  induction steps with
  | zero=>
    have mapped:electionAVRationalArray content≠[]:=by
      intro h
      have len:=congrArg List.length h
      simp only [electionAVRationalArray,List.length_map,List.length_nil] at len
      exact nonempty (List.length_eq_zero_iff.mp len)
    rw [electionAVMixedExpState,electionAVMixedExpInit,ite_eq_right mapped,
      election_AV_numeric_dispatch_ENTIRE_zero_like,election_AV_numeric_dispatch_ENTIRE_set]
    rfl
  | succ steps ih=>
    rw [electionAVMixedExpState,ih,Option.bind_some,election_AV_numeric_dispatch_ENTIRE_exp_step _ _ _ (by omega)]
    rfl

theorem election_AV_numeric_dispatch_ENTIRE_exp (content : RationalPolynomial) (nonempty : content≠[]) :
    electionAVMixedExp (electionAVRationalArray content)=some (electionAVRationalArray (electionAVSourcePolynomialExp content)) := by
  simp only [electionAVMixedExp,electionAVRationalArray,List.length_map]
  exact election_AV_numeric_dispatch_ENTIRE_exp_states content nonempty _

theorem election_AV_numeric_dispatch_ENTIRE_xk_states (values : RationalPolynomial) (period steps : Nat) :
    electionAVMixedXkState (electionAVRationalArray values) period steps=
      electionAVRationalArray (electionAVSourcePolynomialXkState values period steps) := by
  induction steps with
  | zero=>exact election_AV_numeric_dispatch_ENTIRE_zero_like values
  | succ steps ih=>rw [electionAVMixedXkState,electionAVSourcePolynomialXkState,ih,
      election_AV_numeric_dispatch_ENTIRE_read,election_AV_numeric_dispatch_ENTIRE_set]

theorem election_AV_numeric_dispatch_ENTIRE_xk (values : RationalPolynomial) (period : Nat) (positive : 0<period) :
    electionAVMixedXk (electionAVRationalArray values) period=
      some (electionAVRationalArray (electionAVSourcePolynomialXk values period)) := by
  rw [electionAVMixedXk,ite_eq_right (Nat.ne_of_gt positive)]
  by_cases empty:values=[]
  · subst values
    simp only [electionAVRationalArray,List.map_nil,ite_true,electionAVSourcePolynomialXk,List.length_nil,Nat.zero_sub,Nat.zero_div,
      Nat.zero_add,electionAVSourcePolynomialXkState,electionAVSourcePolynomialZeroLike,List.set_nil]
  · have mapped:electionAVRationalArray values≠[]:=by
      intro h
      have len:=congrArg List.length h
      simp only [electionAVRationalArray,List.length_map,List.length_nil] at len
      exact empty (List.length_eq_zero_iff.mp len)
    rw [ite_eq_right mapped]
    have width:(electionAVRationalArray values).length=values.length:=List.length_map _
    rw [width,election_AV_numeric_dispatch_ENTIRE_xk_states]
    rfl


theorem election_AV_numeric_dispatch_ENTIRE_equal (first last : RationalPolynomial) :
    electionAVMixedEqual (electionAVRationalArray first) (electionAVRationalArray last)=decide (first=last) := by
  have width (values : RationalPolynomial) : (electionAVRationalArray values).length=values.length:=List.length_map _
  apply Bool.eq_iff_iff.mpr
  simp only [electionAVMixedEqual,width,election_AV_numeric_dispatch_ENTIRE_read,
    election_AV_mixed_ring_ENTIRE_actual_EQUAL_rational_branch_IS_numeric_equality,
    Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨length,cells⟩
    apply List.ext_getElem length
    intro n inside other
    rw [List.getElem_eq_getD 0,List.getElem_eq_getD 0]
    exact cells n inside
  · intro same
    subst last
    exact ⟨rfl,fun _ _=>rfl⟩

def electionAVRationalDual (values : ElectionAVSourcePolynomialDual) : ElectionAVMixedDual :=
  (electionAVRationalArray values.fst,electionAVRationalArray values.snd)

theorem election_AV_numeric_dispatch_ENTIRE_dual_add (first : ElectionAVSourcePolynomialDual) (rest : List ElectionAVSourcePolynomialDual) :
    electionAVMixedDualAdd (electionAVRationalDual first) (rest.map electionAVRationalDual)=
      electionAVRationalDual (electionAVSourcePolynomialDualAdd first rest) := by
  simp only [electionAVMixedDualAdd,electionAVRationalDual,electionAVSourcePolynomialDualAdd,List.map_map,Function.comp_def]
  exact Prod.ext
    (by simpa only [List.map_map,Function.comp_def] using election_AV_numeric_dispatch_ENTIRE_add first.fst (rest.map Prod.fst))
    (by simpa only [List.map_map,Function.comp_def] using election_AV_numeric_dispatch_ENTIRE_add first.snd (rest.map Prod.snd))

theorem election_AV_numeric_dispatch_ENTIRE_dual_scale (values : ElectionAVSourcePolynomialDual) (scalar : Rat) :
    electionAVMixedDualScale (electionAVRationalDual values) scalar=
      electionAVRationalDual (electionAVSourcePolynomialDualScale values scalar) := by
  simp only [electionAVMixedDualScale,electionAVRationalDual,electionAVSourcePolynomialDualScale,
    election_AV_numeric_dispatch_ENTIRE_scale]

theorem election_AV_numeric_dispatch_ENTIRE_dual_mul (first last : ElectionAVSourcePolynomialDual) :
    electionAVMixedDualMul (electionAVRationalDual first) (electionAVRationalDual last)=
      electionAVRationalDual (electionAVSourcePolynomialDualMul first last) := by
  simp only [electionAVMixedDualMul,electionAVRationalDual,electionAVSourcePolynomialDualMul,
    election_AV_numeric_dispatch_ENTIRE_mul]
  exact congrArg (Prod.mk _) (election_AV_numeric_dispatch_ENTIRE_add _ [_])

theorem election_AV_numeric_dispatch_ENTIRE_dual_operations (rooted : RationalPolynomial) :
    ElectionAVNetworkDualOpsModels (electionAVNetworkPolynomialDualOps rooted)
      (electionAVMixedNetworkDualOps (electionAVRationalArray rooted)) (fun a b=>b=electionAVRationalDual a) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact Prod.ext (election_AV_numeric_dispatch_ENTIRE_zero_like rooted) (election_AV_numeric_dispatch_ENTIRE_zero_like rooted)
  · exact Prod.ext (by
      change (electionAVMixedZeroLike (electionAVRationalArray rooted)).set 0 (.inr 1)=electionAVRationalArray ((electionAVSourcePolynomialZeroLike rooted).set 0 1)
      rw [election_AV_numeric_dispatch_ENTIRE_zero_like,election_AV_numeric_dispatch_ENTIRE_set])
      (election_AV_numeric_dispatch_ENTIRE_zero_like rooted)
  · intro a b xs ys same related
    subst b
    have mapped:ys=xs.map electionAVRationalDual:=by
      induction related with
      | nil=>rfl
      | cons head tail ih=>rw [head,ih];rfl
    subst ys
    exact election_AV_numeric_dispatch_ENTIRE_dual_add a xs
  · intro a b same scalar
    subst b
    exact election_AV_numeric_dispatch_ENTIRE_dual_scale a scalar
  · intro a b c d ac bd
    subst c
    subst d
    exact election_AV_numeric_dispatch_ENTIRE_dual_mul a b

def electionAVRationalSnapshot (result : ElectionAVNetworkSnapshotResult ElectionAVSourcePolynomialDual) :
    ElectionAVNetworkSnapshotResult ElectionAVMixedDual :=
  {primitive:=fun q=>electionAVRationalDual (result.primitive q),promoted:=fun q=>electionAVRationalDual (result.promoted q),
    joined:=fun q=>electionAVRationalDual (result.joined q),next:=fun q=>electionAVRationalDual (result.next q)}

theorem election_AV_numeric_dispatch_ENTIRE_derived_snapshot (rooted : RationalPolynomial)
    (xd mc md : ElectionAVSourcePolynomialDual) (current : ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual) :
    electionAVNetworkSnapshotDerived (electionAVMixedNetworkDualOps (electionAVRationalArray rooted))
      (electionAVRationalDual xd) (electionAVRationalDual mc) (electionAVRationalDual md) (fun q=>electionAVRationalDual (current q))=
      electionAVRationalSnapshot (electionAVNetworkSnapshotDerived (electionAVNetworkPolynomialDualOps rooted) xd mc md current) := by
  have related:=election_AV_network_snapshot_ENTIRE_derived_P_A_D_new_preserves_ALL_four_families
    (election_AV_numeric_dispatch_ENTIRE_dual_operations rooted) xd mc md _ _ _ current _ rfl rfl rfl (fun _=>rfl)
  generalize electionAVNetworkSnapshotDerived (electionAVNetworkPolynomialDualOps rooted) xd mc md current=first at *
  generalize electionAVNetworkSnapshotDerived (electionAVMixedNetworkDualOps (electionAVRationalArray rooted))
    (electionAVRationalDual xd) (electionAVRationalDual mc) (electionAVRationalDual md) (fun q=>electionAVRationalDual (current q))=last at *
  cases first
  cases last
  obtain ⟨p,a,d,n⟩:=related
  dsimp only [ElectionAVNetworkSnapshotModels] at p a d n
  have hp:=funext p
  have ha:=funext a
  have hd:=funext d
  have hn:=funext n
  cases hp
  cases ha
  cases hd
  cases hn
  rfl

theorem election_AV_numeric_dispatch_ENTIRE_network_exponent (rooted current : RationalPolynomial)
    (earlier : Nat→RationalPolynomial) (level steps : Nat) :
    electionAVMixedNetworkExponent (electionAVRationalArray rooted) (electionAVRationalArray current)
      (fun d=>electionAVRationalArray (earlier d)) level steps=
      electionAVRationalArray (electionAVNetworkPolynomialExponent rooted current earlier level steps) := by
  induction steps with
  | zero=>exact election_AV_numeric_dispatch_ENTIRE_zero_like rooted
  | succ steps ih=>
    rw [electionAVMixedNetworkExponent,electionAVNetworkPolynomialExponent,ih]
    unfold electionAVSourceMDSelectedOperand
    split <;> rw [election_AV_numeric_dispatch_ENTIRE_scale] <;>
      exact election_AV_numeric_dispatch_ENTIRE_add _ [_]

theorem election_AV_numeric_dispatch_ENTIRE_network_exponent_width (rooted current : RationalPolynomial)
    (earlier : Nat→RationalPolynomial) (level steps : Nat) :
    (electionAVNetworkPolynomialExponent rooted current earlier level steps).length=rooted.length := by
  induction steps with
  | zero=>simp only [electionAVNetworkPolynomialExponent,electionAVSourcePolynomialZeroLike,List.length_map]
  | succ steps ih=>simp only [electionAVNetworkPolynomialExponent,electionAVSourcePolynomialAdd,List.length_ofFn,ih]

attribute [local irreducible] electionAVNetworkSnapshotDerived electionAVMixedNetworkDualOps electionAVNetworkPolynomialDualOps electionAVNetworkPolynomialExponent electionAVMixedNetworkExponent electionAVSourcePolynomialExp electionAVMixedExp electionAVMixedMul electionAVSourcePolynomialMul

/-- Complete computed numeric snapshot: actual hC/hD and both EXPs,
all eleven states and all four P/A/D/new dictionaries. -/
theorem election_AV_numeric_dispatch_ENTIRE_network_snapshot (bound level : Nat) (rooted articulation : RationalPolynomial)
    (nonempty : rooted≠[]) (current : ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual)
    (earlier : Nat→ElectionOriginalElevenResidual→RationalPolynomial) :
    electionAVMixedNetworkSnapshot bound level (electionAVRationalArray rooted) (electionAVRationalArray articulation)
      (fun q=>electionAVRationalDual (current q)) (fun d q=>electionAVRationalArray (earlier d q))=
      some (electionAVRationalSnapshot (electionAVNetworkPolynomialSnapshot bound level rooted articulation current earlier)) := by
  have expNonempty (q : ElectionOriginalElevenResidual) :
      electionAVNetworkPolynomialExponent rooted (current q).fst (fun d=>earlier d q) level (bound/level)≠[]:=by
    intro empty
    have width:=election_AV_numeric_dispatch_ENTIRE_network_exponent_width rooted (current q).fst (fun d=>earlier d q) level (bound/level)
    rw [empty,List.length_nil] at width
    exact nonempty (List.length_eq_zero_iff.mp width.symm)
  rw [electionAVMixedNetworkSnapshot,electionAVNetworkPolynomialSnapshot]
  simp only [electionAVRationalDual,election_AV_numeric_dispatch_ENTIRE_network_exponent,election_AV_numeric_dispatch_ENTIRE_exp _ (expNonempty _),
    Bind.bind,Pure.pure,Option.bind,election_AV_numeric_dispatch_ENTIRE_zero_like,election_AV_numeric_dispatch_ENTIRE_set,
    election_AV_numeric_dispatch_ENTIRE_mul]
  exact congrArg some (election_AV_numeric_dispatch_ENTIRE_derived_snapshot rooted
    (articulation,(electionAVSourcePolynomialZeroLike rooted).set 0 1)
    (electionAVSourcePolynomialExp (electionAVNetworkPolynomialExponent rooted (current .c).fst (fun d=>earlier d .c) level (bound/level)),
      electionAVSourcePolynomialMul (electionAVSourcePolynomialExp (electionAVNetworkPolynomialExponent rooted (current .c).fst (fun d=>earlier d .c) level (bound/level))) (current .c).snd)
    (electionAVSourcePolynomialExp (electionAVNetworkPolynomialExponent rooted (current .d).fst (fun d=>earlier d .d) level (bound/level)),
      electionAVSourcePolynomialMul (electionAVSourcePolynomialExp (electionAVNetworkPolynomialExponent rooted (current .d).fst (fun d=>earlier d .d) level (bound/level))) (current .d).snd) current)


section

attribute [local irreducible] electionAVMixedNetworkSnapshot electionAVNetworkPolynomialSnapshot

theorem election_AV_numeric_dispatch_ENTIRE_network_stop
    (first last : ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual) :
    electionAVMixedNetworkStop (fun q=>electionAVRationalDual (first q)) (fun q=>electionAVRationalDual (last q))=
      electionAVNetworkPolynomialStop first last := by
  apply Bool.eq_iff_iff.mpr
  simp only [electionAVMixedNetworkStop,electionAVNetworkPolynomialStop,electionAVRationalDual,
    election_AV_numeric_dispatch_ENTIRE_equal,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨left,right⟩ q member
    exact Prod.ext (left q member) (right q member)
  · intro same
    exact ⟨fun q member=>congrArg Prod.fst (same q member),fun q member=>congrArg Prod.snd (same q member)⟩

def electionAVRationalInnerResult (result : ElectionAVNetworkInnerRunResult ElectionAVSourcePolynomialDual) :
    ElectionAVNetworkInnerRunResult ElectionAVMixedDual :=
  {series:=fun q=>electionAVRationalDual (result.series q),primitive:=fun q=>electionAVRationalDual (result.primitive q),
    promoted:=fun q=>electionAVRationalDual (result.promoted q),iterations:=result.iterations,stable:=result.stable}

/-- Whole numeric N+3 driver, including both-column early exit and
the saved P/A from before the final S update. No fixed point is assumed. -/
theorem election_AV_numeric_dispatch_ENTIRE_network_run (bound level : Nat) (rooted articulation : RationalPolynomial)
    (nonempty : rooted≠[]) (earlier : Nat→ElectionOriginalElevenResidual→RationalPolynomial) (fuel : Nat)
    (current primitive promoted : ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual) :
    electionAVMixedNetworkRun bound level (electionAVRationalArray rooted) (electionAVRationalArray articulation)
      (fun d q=>electionAVRationalArray (earlier d q)) fuel (fun q=>electionAVRationalDual (current q))
      (fun q=>electionAVRationalDual (primitive q)) (fun q=>electionAVRationalDual (promoted q))=
      some (electionAVRationalInnerResult (electionAVNetworkPolynomialRun bound level rooted articulation earlier fuel current primitive promoted)) := by
  induction fuel generalizing current primitive promoted with
  | zero=>rfl
  | succ fuel ih=>
    rw [electionAVMixedNetworkRun,election_AV_numeric_dispatch_ENTIRE_network_snapshot _ _ _ _ nonempty]
    simp only [Bind.bind,Pure.pure,Option.bind,electionAVRationalSnapshot,election_AV_numeric_dispatch_ENTIRE_network_stop]
    rw [electionAVNetworkPolynomialRun]
    split
    · rfl
    · rw [ih]
      rfl

attribute [local irreducible] electionAVMixedNetworkRun electionAVNetworkPolynomialRun

theorem election_AV_numeric_dispatch_ENTIRE_network_level (bound level : Nat) (rooted articulation : RationalPolynomial)
    (nonempty : rooted≠[]) (earlier : Nat→ElectionOriginalElevenResidual→RationalPolynomial) :
    electionAVMixedNetworkLevelLoop bound level (electionAVRationalArray rooted) (electionAVRationalArray articulation)
      (fun d q=>electionAVRationalArray (earlier d q))=
      some (electionAVRationalInnerResult (electionAVNetworkPolynomialLevelLoop bound level rooted articulation earlier)) := by
  unfold electionAVMixedNetworkLevelLoop electionAVNetworkPolynomialLevelLoop
  have zero:(electionAVMixedNetworkDualOps (electionAVRationalArray rooted)).zero=
      electionAVRationalDual (electionAVNetworkPolynomialDualOps rooted).zero:=
    (election_AV_numeric_dispatch_ENTIRE_dual_operations rooted).zero
  rw [zero]
  exact election_AV_numeric_dispatch_ENTIRE_network_run bound level rooted articulation nonempty earlier _ _ _ _

def electionAVRationalNetworkStore (store : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) :
    ElectionAVNetworkLevelStore ElectionAVMixedDual := fun level=>(store level).map electionAVRationalInnerResult

theorem election_AV_numeric_dispatch_ENTIRE_network_stored_series (rooted : RationalPolynomial)
    (store : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (level : Nat) (q : ElectionOriginalElevenResidual) :
    electionAVNetworkStoredSeries (electionAVMixedNetworkDualOps (electionAVRationalArray rooted)).zero
      (electionAVRationalNetworkStore store) level q=
      electionAVRationalDual (electionAVNetworkStoredSeries (electionAVNetworkPolynomialDualOps rooted).zero store level q) := by
  unfold electionAVNetworkStoredSeries electionAVRationalNetworkStore
  cases found:store level with
  | none=>exact (election_AV_numeric_dispatch_ENTIRE_dual_operations rooted).zero
  | some result=>rfl

theorem election_AV_numeric_dispatch_ENTIRE_network_put (store : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual)
    (level : Nat) (result : ElectionAVNetworkInnerRunResult ElectionAVSourcePolynomialDual) :
    electionAVNetworkLevelStorePut (electionAVRationalNetworkStore store) level (electionAVRationalInnerResult result)=
      electionAVRationalNetworkStore (electionAVNetworkLevelStorePut store level result) := by
  funext key
  by_cases same:key=level <;> simp only [electionAVNetworkLevelStorePut,electionAVRationalNetworkStore,same,ite_true,ite_false,Option.map_some]

/-- All descending writes, arbitrary raw stocks and missing-X
outcomes. The two executions use their own complete source driver. -/
theorem election_AV_numeric_dispatch_ENTIRE_network_outer (bound : Nat) (rooted : RationalPolynomial) (nonempty : rooted≠[])
    (stock : List (Option RationalPolynomial)) (remaining : Nat) (store : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) :
    electionAVMixedNetworkOuterRun bound (electionAVRationalArray rooted) (stock.map (Option.map electionAVRationalArray)) remaining
      (electionAVRationalNetworkStore store)=
      (electionAVNetworkPolynomialOuterRun bound rooted stock remaining store).map electionAVRationalNetworkStore := by
  induction remaining generalizing store with
  | zero=>rfl
  | succ d ih=>
    rw [electionAVMixedNetworkOuterRun,electionAVNetworkPolynomialOuterRun]
    have lookup:((stock.map (Option.map electionAVRationalArray))[d+1]?).join=
        ((stock[d+1]?).join).map electionAVRationalArray:=by
      simp only [List.getElem?_map]
      cases stock[d+1]? with
      | none=>rfl
      | some value=>cases value <;> rfl
    rw [lookup]
    cases found:(stock[d+1]?).join with
    | none=>rfl
    | some x=>
      simp only [Option.map_some,Bind.bind,Option.bind]
      have step:electionAVMixedNetworkStoredStep bound (electionAVRationalArray rooted) (d+1) (electionAVRationalArray x)
          (electionAVRationalNetworkStore store)=some (electionAVRationalInnerResult
            (electionAVNetworkPolynomialLevelLoop bound (d+1) rooted x
              (fun level q=>(electionAVNetworkStoredSeries (electionAVNetworkPolynomialDualOps rooted).zero store level q).fst))) := by
        unfold electionAVMixedNetworkStoredStep
        simp only [election_AV_numeric_dispatch_ENTIRE_network_stored_series,electionAVRationalDual]
        exact election_AV_numeric_dispatch_ENTIRE_network_level bound (d+1) rooted x nonempty _
      rw [step]
      dsimp only [Option.bind]
      rw [election_AV_numeric_dispatch_ENTIRE_network_put,ih]

attribute [local irreducible] electionAVMixedNetworkOuterRun electionAVNetworkPolynomialOuterRun

/-- The literal default comprehension executes _av_xk in ascending
order and retains its partial failure before the network call. -/
def electionAVLiteralDefaultXStock (rooted : ElectionAVMixedArray) : Option (List (Option ElectionAVMixedArray)) := do
  let values←(List.range (rooted.length-1)).mapM (fun d=>electionAVMixedXk rooted (d+1))
  pure (none::values.map some)

theorem election_AV_numeric_dispatch_ENTIRE_actual_default_X (rooted : RationalPolynomial) :
    electionAVLiteralDefaultXStock (electionAVRationalArray rooted)=
      some ((electionAVNetworkPolynomialXStock rooted none).map (Option.map electionAVRationalArray)) := by
  have sequence (ds : List Nat) : ds.mapM (fun d=>electionAVMixedXk (electionAVRationalArray rooted) (d+1))=
      some (ds.map (fun d=>electionAVRationalArray (electionAVSourcePolynomialXk rooted (d+1)))) := by
    induction ds with
    | nil=>rfl
    | cons d ds ih=>
      rw [List.mapM_cons,election_AV_numeric_dispatch_ENTIRE_xk rooted (d+1) (by omega),ih]
      simp only [List.map_cons]
      rfl
  rw [electionAVLiteralDefaultXStock]
  have width:(electionAVRationalArray rooted).length=rooted.length:=List.length_map _
  rw [width,sequence]
  simp only [Bind.bind,Pure.pure,Option.bind,electionAVNetworkPolynomialXStock,List.map_cons,List.map_map,Option.map_none,Option.map_some,Function.comp_def]

def electionAVLiteralMixedDefaultNetworkLevels (env : ElectionAVLiteralGlobalEnvironment) (rooted : ElectionAVMixedArray) :
    Option (List (Option ElectionAVMixedArray)×ElectionAVNetworkLevelStore ElectionAVMixedDual) := do
  let stock←electionAVLiteralDefaultXStock rooted
  if rooted=[] then none else electionAVLiteralMixedNetworkLevels env rooted stock

/-- Entire actual scalar/default network: generated X plus every
SV/SD/PV/PD/AV/AD cell, saved snapshots, stop flags and iteration counts. -/
theorem election_AV_numeric_dispatch_ENTIRE_actual_default_WHOLE_raw_NETWORK (env : ElectionAVLiteralGlobalEnvironment)
    (rooted : RationalPolynomial) (nonempty : rooted≠[]) :
    electionAVLiteralMixedDefaultNetworkLevels env (electionAVRationalArray rooted)=
      (electionAVNetworkPolynomialLevels rooted none).map (fun pair=>
        (pair.fst.map (Option.map electionAVRationalArray),electionAVRationalNetworkStore pair.snd)) := by
  rw [electionAVLiteralMixedDefaultNetworkLevels,election_AV_numeric_dispatch_ENTIRE_actual_default_X]
  dsimp only [Bind.bind,Pure.pure,Option.bind]
  have mapped:electionAVRationalArray rooted≠[]:=by
    intro empty
    have length:=congrArg List.length empty
    simp only [electionAVRationalArray,List.length_map,List.length_nil] at length
    exact nonempty (List.length_eq_zero_iff.mp length)
  rw [ite_eq_right mapped]
  rw [election_AV_GLOBALS_MIXED_ENTIRE_actual_global_initialization_raw_STATES_SERIES_PROMOTION_and_WHOLE_NETWORK_LEVELS_preserve_ALL_native_returned_objects_or_FAILURES_AT_ALL_inputs_and_stocks,
    electionAVMixedNetworkOverrideLevels,electionAVNetworkPolynomialLevels]
  have width:(electionAVRationalArray rooted).length=rooted.length:=List.length_map _
  rw [width]
  change (electionAVMixedNetworkOuterRun (rooted.length-1) (electionAVRationalArray rooted) _ (rooted.length-1)
    (electionAVRationalNetworkStore (fun _=>none))).map _=_
  rw [election_AV_numeric_dispatch_ENTIRE_network_outer _ _ nonempty]
  simp only [Option.map_map,Function.comp_def]

end

def electionAVPolynomialBlockExponentOperand (kind : ElectionAVBlockExponentKind)
    (fields : ElectionAVNetworkInnerRunResult ElectionAVSourcePolynomialDual) : RationalPolynomial :=
  match kind with
  | .cc=>(fields.series .c).fst
  | .dd=>(fields.series .d).fst
  | .pair=>electionAVSourcePolynomialAdd (fields.series .c).fst [(fields.series .d).fst]


def electionAVPolynomialBlockExponentRun (kind : ElectionAVBlockExponentKind) (level : Nat) (rooted : RationalPolynomial)
    (store : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) : Nat→Option RationalPolynomial
  | 0=>some (electionAVSourcePolynomialZeroLike rooted)
  | steps+1=>do
    let previous←electionAVPolynomialBlockExponentRun kind level rooted store steps
    let fields←store (electionAVBlockExponentStride level kind*(steps+1))
    return electionAVSourcePolynomialAdd previous [electionAVSourcePolynomialScale (electionAVPolynomialBlockExponentOperand kind fields) (electionAVBlockExponentWeight kind (steps+1))]


def electionAVPolynomialBlockTwoLevel (bound level : Nat) (rooted : RationalPolynomial)
    (stock : List (Option RationalPolynomial)) (store : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) :
    Option (RationalPolynomial×RationalPolynomial) :=
  if 2*level≤bound then do
    let x←(stock[2*level]?).join
    let fields←store (2*level)
    return (x,electionAVSourcePolynomialAdd (fields.series .c).fst [(fields.series .d).fst])
  else some (electionAVSourcePolynomialZeroLike rooted,electionAVSourcePolynomialZeroLike rooted)


def electionAVPolynomialBlockRingFactors (rooted : RationalPolynomial) (level period : Nat)
    (xd : ElectionAVSourcePolynomialDual) (currentA : ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual)
    (stock : List (Option RationalPolynomial)) (store : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) : Option (ElectionAVSourcePolynomialDual×ElectionAVSourcePolynomialDual) :=
  if period=1 then some
    (electionAVSourcePolynomialDualMul xd (currentA .c),electionAVSourcePolynomialDualMul xd (electionAVSourcePolynomialDualAdd (currentA .rap) [currentA .e]))
  else do
    let x←(stock[level*period]?).join
    let fields←store (level*period)
    return ((electionAVSourcePolynomialMul x (fields.promoted .c).fst,electionAVSourcePolynomialZeroLike rooted),
      (electionAVSourcePolynomialMul x (electionAVSourcePolynomialAdd (fields.promoted .rap).fst [(fields.promoted .e).fst]),electionAVSourcePolynomialZeroLike rooted))


def electionAVPolynomialBlockRingOuterRun (bound level : Nat) (rooted : RationalPolynomial)
    (xd : ElectionAVSourcePolynomialDual) (currentA : ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual)
    (stock : List (Option RationalPolynomial)) (store : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) :
    Nat→ElectionAVSourcePolynomialDual→Option ElectionAVSourcePolynomialDual
  | 0,initial=>some initial
  | steps+1,initial=>do
    let previous←electionAVPolynomialBlockRingOuterRun bound level rooted xd currentA stock store steps initial
    let factors←electionAVPolynomialBlockRingFactors rooted level (steps+1) xd currentA stock store
    let transfer:=electionAVBlockRingTransfer (electionAVNetworkPolynomialDualOps rooted) factors.fst factors.snd
    return (electionAVBlockRingInnerRun (electionAVNetworkPolynomialDualOps rooted) transfer (steps+1) previous
      (electionAVBlockRingTop bound level (steps+1))).snd


def electionAVPolynomialBlockBarPM (rooted h onepair : RationalPolynomial) : RationalPolynomial :=
  let one:=(electionAVSourcePolynomialZeroLike rooted).set 0 1
  electionAVSourcePolynomialAdd (electionAVSourcePolynomialScale h 2) [electionAVSourcePolynomialScale one (-2),electionAVSourcePolynomialScale onepair (mkRat (-1) 2)]


def electionAVPolynomialBlockLevel (bound level : Nat) (rooted : RationalPolynomial)
    (stock : List (Option RationalPolynomial)) (store : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) :
    Option (ElectionAVBlockTermValues ElectionAVSourcePolynomialDual) := do
  let x←(stock[level]?).join
  let fields←store level
  let hC←electionAVPolynomialBlockExponentRun .cc level rooted store (bound/level)
  let hD←electionAVPolynomialBlockExponentRun .dd level rooted store (bound/level)
  let mC:=electionAVSourcePolynomialExp hC
  let mD:=electionAVSourcePolynomialExp hD
  let hpair←electionAVPolynomialBlockExponentRun .pair level rooted store (bound/(2*level))
  let h:=electionAVSourcePolynomialExp hpair
  let two←electionAVPolynomialBlockTwoLevel bound level rooted stock store
  let one:=(electionAVSourcePolynomialZeroLike rooted).set 0 1
  let xd:=(x,one)
  let mc:=(mC,electionAVSourcePolynomialMul mC (fields.series .c).snd)
  let md:=(mD,electionAVSourcePolynomialMul mD (fields.series .d).snd)
  let barPM:=electionAVPolynomialBlockBarPM rooted h two.snd
  let exchange:=(electionAVSourcePolynomialMul two.fst barPM,electionAVSourcePolynomialZeroLike rooted)
  let ring←electionAVPolynomialBlockRingOuterRun bound level rooted xd fields.promoted stock store (bound/level)
    (electionAVNetworkPolynomialDualOps rooted).zero
  return electionAVBlockLiteralTerms (electionAVNetworkPolynomialDualOps rooted) xd
    (two.fst,electionAVSourcePolynomialZeroLike rooted) exchange mc md fields.series fields.primitive ring


def electionAVPolynomialBlockLevelsRun (bound : Nat) (rooted : RationalPolynomial)
    (stock : List (Option RationalPolynomial)) (network : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) :
    Nat→Option (ElectionAVBlockOutputStore ElectionAVSourcePolynomialDual)
  | 0=>some (fun _=>none)
  | steps+1=>do
    let previous←electionAVPolynomialBlockLevelsRun bound rooted stock network steps
    let result←electionAVPolynomialBlockLevel bound (bound-steps) rooted stock network
    return electionAVBlockOutputPut previous (bound-steps) result


theorem election_AV_numeric_dispatch_ENTIRE_option_bind_map {A B C : Type} (value : Option A) (f : A→B) (g : B→Option C) :
    (value.map f).bind g=value.bind (fun a=>g (f a)) := by cases value <;> rfl

theorem election_AV_numeric_dispatch_ENTIRE_option_map_bind {A B C : Type} (value : Option A) (f : A→Option B) (g : B→C) :
    (value.bind f).map g=value.bind (fun a=>(f a).map g) := by cases value <;> rfl

theorem election_AV_numeric_dispatch_ENTIRE_stock_lookup (stock : List (Option RationalPolynomial)) (level : Nat) :
    ((stock.map (Option.map electionAVRationalArray))[level]?).join=
      ((stock[level]?).join).map electionAVRationalArray := by
  simp only [List.getElem?_map]
  cases stock[level]? with
  | none=>rfl
  | some value=>cases value <;> rfl

theorem election_AV_numeric_dispatch_ENTIRE_block_operand (kind : ElectionAVBlockExponentKind)
    (fields : ElectionAVNetworkInnerRunResult ElectionAVSourcePolynomialDual) :
    electionAVMixedBlockExponentOperand kind (electionAVRationalInnerResult fields)=
      electionAVRationalArray (electionAVPolynomialBlockExponentOperand kind fields) := by
  cases kind with
  | cc=>rfl
  | dd=>rfl
  | pair=>exact election_AV_numeric_dispatch_ENTIRE_add _ [_]

theorem election_AV_numeric_dispatch_ENTIRE_block_exponent (kind : ElectionAVBlockExponentKind) (level : Nat) (rooted : RationalPolynomial)
    (store : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (steps : Nat) :
    electionAVMixedBlockExponentRun kind level (electionAVRationalArray rooted) (electionAVRationalNetworkStore store) steps=
      (electionAVPolynomialBlockExponentRun kind level rooted store steps).map electionAVRationalArray := by
  induction steps with
  | zero=>exact congrArg some (election_AV_numeric_dispatch_ENTIRE_zero_like rooted)
  | succ steps ih=>
    rw [electionAVMixedBlockExponentRun,electionAVPolynomialBlockExponentRun,ih]
    change Option.bind _ _=Option.map _ (Option.bind _ _)
    rw [election_AV_numeric_dispatch_ENTIRE_option_bind_map,election_AV_numeric_dispatch_ENTIRE_option_map_bind]
    apply congrArg (fun continuation=>Option.bind (electionAVPolynomialBlockExponentRun kind level rooted store steps) continuation)
    funext previous
    change Option.bind ((store (electionAVBlockExponentStride level kind*(steps+1))).map electionAVRationalInnerResult) _=_
    rw [election_AV_numeric_dispatch_ENTIRE_option_bind_map]
    cases store (electionAVBlockExponentStride level kind*(steps+1)) with
    | none=>rfl
    | some fields=>
      simp only [Option.bind_some,election_AV_numeric_dispatch_ENTIRE_block_operand,
        election_AV_numeric_dispatch_ENTIRE_scale]
      exact congrArg some (election_AV_numeric_dispatch_ENTIRE_add _ [_])

theorem election_AV_numeric_dispatch_ENTIRE_block_exponent_width (kind : ElectionAVBlockExponentKind) (level : Nat) (rooted : RationalPolynomial)
    (store : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (steps : Nat) (result : RationalPolynomial)
    (done : electionAVPolynomialBlockExponentRun kind level rooted store steps=some result) : result.length=rooted.length := by
  induction steps generalizing result with
  | zero=>
    cases done
    exact List.length_map _
  | succ steps ih=>
    rw [electionAVPolynomialBlockExponentRun] at done
    cases first:electionAVPolynomialBlockExponentRun kind level rooted store steps with
    | none=>rw [first] at done;cases done
    | some previous=>
      rw [first] at done
      cases found:store (electionAVBlockExponentStride level kind*(steps+1)) with
      | none=>simp only [Bind.bind,Pure.pure,Option.bind,found] at done;cases done
      | some fields=>
        simp only [Bind.bind,Pure.pure,Option.bind,found] at done
        cases done
        exact (List.length_ofFn).trans (ih _ first)

theorem election_AV_numeric_dispatch_ENTIRE_block_two (bound level : Nat) (rooted : RationalPolynomial)
    (stock : List (Option RationalPolynomial)) (store : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) :
    electionAVMixedBlockTwoLevel bound level (electionAVRationalArray rooted) (stock.map (Option.map electionAVRationalArray))
      (electionAVRationalNetworkStore store)=
      (electionAVPolynomialBlockTwoLevel bound level rooted stock store).map (fun pair=>(electionAVRationalArray pair.fst,electionAVRationalArray pair.snd)) := by
  rw [electionAVMixedBlockTwoLevel,electionAVPolynomialBlockTwoLevel]
  split
  · rw [election_AV_numeric_dispatch_ENTIRE_stock_lookup]
    change Option.bind _ _=Option.map _ (Option.bind _ _)
    rw [election_AV_numeric_dispatch_ENTIRE_option_bind_map,election_AV_numeric_dispatch_ENTIRE_option_map_bind]
    apply congrArg (fun continuation=>Option.bind ((stock[2*level]?).join) continuation)
    funext x
    change Option.bind ((store (2*level)).map electionAVRationalInnerResult) _=_
    cases store (2*level) with
    | none=>rfl
    | some fields=>exact congrArg some (congrArg (Prod.mk _) (election_AV_numeric_dispatch_ENTIRE_add _ [_]))
  · exact congrArg some (Prod.ext (election_AV_numeric_dispatch_ENTIRE_zero_like rooted) (election_AV_numeric_dispatch_ENTIRE_zero_like rooted))

theorem election_AV_numeric_dispatch_ENTIRE_block_ring_factors (rooted : RationalPolynomial) (level period : Nat)
    (xd : ElectionAVSourcePolynomialDual) (currentA : ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual)
    (stock : List (Option RationalPolynomial)) (store : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) :
    electionAVMixedBlockRingFactors (electionAVRationalArray rooted) level period (electionAVRationalDual xd)
      (fun q=>electionAVRationalDual (currentA q)) (stock.map (Option.map electionAVRationalArray)) (electionAVRationalNetworkStore store)=
      (electionAVPolynomialBlockRingFactors rooted level period xd currentA stock store).map
        (fun pair=>(electionAVRationalDual pair.fst,electionAVRationalDual pair.snd)) := by
  rw [electionAVMixedBlockRingFactors,electionAVPolynomialBlockRingFactors]
  split
  · simp only [election_AV_numeric_dispatch_ENTIRE_dual_mul,Option.map_some]
    have added:=election_AV_numeric_dispatch_ENTIRE_dual_add (currentA .rap) [currentA .e]
    simp only [List.map_cons,List.map_nil] at added
    rw [added,election_AV_numeric_dispatch_ENTIRE_dual_mul]
  · rw [election_AV_numeric_dispatch_ENTIRE_stock_lookup]
    change Option.bind _ _=Option.map _ (Option.bind _ _)
    rw [election_AV_numeric_dispatch_ENTIRE_option_bind_map,election_AV_numeric_dispatch_ENTIRE_option_map_bind]
    apply congrArg (fun continuation=>Option.bind ((stock[level*period]?).join) continuation)
    funext x
    change Option.bind ((store (level*period)).map electionAVRationalInnerResult) _=_
    cases store (level*period) with
    | none=>rfl
    | some fields=>
      simp only [Option.map_some,Option.bind_some,electionAVRationalInnerResult,electionAVRationalDual]
      have added:=election_AV_numeric_dispatch_ENTIRE_add (fields.promoted .rap).fst [(fields.promoted .e).fst]
      simp only [List.map_cons,List.map_nil] at added
      rw [added]
      simp only [Bind.bind,Pure.pure,Option.bind,Option.map_some,election_AV_numeric_dispatch_ENTIRE_mul,election_AV_numeric_dispatch_ENTIRE_zero_like]

theorem election_AV_numeric_dispatch_ENTIRE_block_ring_inner (rooted : RationalPolynomial) (empty occupied initial : ElectionAVSourcePolynomialDual)
    (period steps : Nat) :
    (electionAVBlockRingInnerRun (electionAVMixedNetworkDualOps (electionAVRationalArray rooted))
      (electionAVBlockRingTransfer (electionAVMixedNetworkDualOps (electionAVRationalArray rooted))
        (electionAVRationalDual empty) (electionAVRationalDual occupied)) period (electionAVRationalDual initial) steps).snd=
      electionAVRationalDual (electionAVBlockRingInnerRun (electionAVNetworkPolynomialDualOps rooted)
        (electionAVBlockRingTransfer (electionAVNetworkPolynomialDualOps rooted) empty occupied) period initial steps).snd := by
  have ops:=election_AV_numeric_dispatch_ENTIRE_dual_operations rooted
  exact (election_AV_ring_matrix_ENTIRE_complete_actual_INNER_loop_models_ALL_partial_powers_and_FULL_trace ops _ _
    (election_AV_ring_matrix_ENTIRE_actual_TRANSFER_models_EVERY_cell_BOTH_columns ops _ _ _ _ rfl rfl) period _ _ rfl steps).2

theorem election_AV_numeric_dispatch_ENTIRE_block_ring (bound level : Nat) (rooted : RationalPolynomial)
    (xd : ElectionAVSourcePolynomialDual) (currentA : ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual)
    (stock : List (Option RationalPolynomial)) (store : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual)
    (steps : Nat) (initial : ElectionAVSourcePolynomialDual) :
    electionAVMixedBlockRingOuterRun bound level (electionAVRationalArray rooted) (electionAVRationalDual xd)
      (fun q=>electionAVRationalDual (currentA q)) (stock.map (Option.map electionAVRationalArray)) (electionAVRationalNetworkStore store)
      steps (electionAVRationalDual initial)=
      (electionAVPolynomialBlockRingOuterRun bound level rooted xd currentA stock store steps initial).map electionAVRationalDual := by
  induction steps with
  | zero=>rfl
  | succ steps ih=>
    rw [electionAVMixedBlockRingOuterRun,electionAVPolynomialBlockRingOuterRun,ih]
    change Option.bind _ _=Option.map _ (Option.bind _ _)
    rw [election_AV_numeric_dispatch_ENTIRE_option_bind_map,election_AV_numeric_dispatch_ENTIRE_option_map_bind]
    apply congrArg (fun continuation=>Option.bind (electionAVPolynomialBlockRingOuterRun bound level rooted xd currentA stock store steps initial) continuation)
    funext previous
    rw [election_AV_numeric_dispatch_ENTIRE_block_ring_factors]
    cases electionAVPolynomialBlockRingFactors rooted level (steps+1) xd currentA stock store with
    | none=>rfl
    | some factors=>exact congrArg some (election_AV_numeric_dispatch_ENTIRE_block_ring_inner rooted _ _ _ _ _)

theorem election_AV_numeric_dispatch_ENTIRE_block_bar (rooted h onepair : RationalPolynomial) :
    electionAVMixedBlockBarPM (electionAVRationalArray rooted) (electionAVRationalArray h) (electionAVRationalArray onepair)=
      electionAVRationalArray (electionAVPolynomialBlockBarPM rooted h onepair) := by
  rw [electionAVMixedBlockBarPM,electionAVPolynomialBlockBarPM,election_AV_numeric_dispatch_ENTIRE_zero_like,election_AV_numeric_dispatch_ENTIRE_set]
  simp only [election_AV_numeric_dispatch_ENTIRE_scale]
  exact election_AV_numeric_dispatch_ENTIRE_add _ [_,_]


def electionAVRationalBlockTerms (result : ElectionAVBlockTermValues ElectionAVSourcePolynomialDual) :
    ElectionAVBlockTermValues ElectionAVMixedDual :=
  ⟨electionAVRationalDual result.link,electionAVRationalDual result.ring,electionAVRationalDual result.multiedge,
    electionAVRationalDual result.incidence,electionAVRationalDual result.total⟩

theorem election_AV_numeric_dispatch_ENTIRE_block_terms (rooted : RationalPolynomial)
    (xd x2 exchange mc md ring : ElectionAVSourcePolynomialDual) (s p : ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual) :
    electionAVBlockLiteralTerms (electionAVMixedNetworkDualOps (electionAVRationalArray rooted))
      (electionAVRationalDual xd) (electionAVRationalDual x2) (electionAVRationalDual exchange) (electionAVRationalDual mc)
      (electionAVRationalDual md) (fun q=>electionAVRationalDual (s q)) (fun q=>electionAVRationalDual (p q)) (electionAVRationalDual ring)=
      electionAVRationalBlockTerms (electionAVBlockLiteralTerms (electionAVNetworkPolynomialDualOps rooted) xd x2 exchange mc md s p ring) := by
  have related:=election_AV_block_ENTIRE_actual_L_plus_R_plus_M_minus_RM_ALL_five_outputs_model_BOTH_WORD_columns
    (election_AV_numeric_dispatch_ENTIRE_dual_operations rooted) xd x2 exchange mc md ring _ _ _ _ _ _ s p _ _
      rfl rfl rfl rfl rfl rfl (fun _=>rfl) (fun _=>rfl)
  generalize electionAVBlockLiteralTerms (electionAVNetworkPolynomialDualOps rooted) xd x2 exchange mc md s p ring=first at *
  generalize electionAVBlockLiteralTerms (electionAVMixedNetworkDualOps (electionAVRationalArray rooted))
    (electionAVRationalDual xd) (electionAVRationalDual x2) (electionAVRationalDual exchange) (electionAVRationalDual mc)
    (electionAVRationalDual md) (fun q=>electionAVRationalDual (s q)) (fun q=>electionAVRationalDual (p q)) (electionAVRationalDual ring)=last at *
  cases first
  cases last
  obtain ⟨l,r,m,i,t⟩:=related
  cases l
  cases r
  cases m
  cases i
  cases t
  rfl

attribute [local irreducible] electionAVBlockLiteralTerms electionAVMixedBlockExponentRun electionAVPolynomialBlockExponentRun
  electionAVMixedBlockRingOuterRun electionAVPolynomialBlockRingOuterRun electionAVMixedBlockTwoLevel electionAVPolynomialBlockTwoLevel
  electionAVMixedBlockBarPM electionAVPolynomialBlockBarPM

/-- A complete scalar block level retains every rational value in
all five terms and both columns, including every partial lookup failure. -/
theorem election_AV_numeric_dispatch_ENTIRE_block_level (bound level : Nat) (rooted : RationalPolynomial) (nonempty : rooted≠[])
    (stock : List (Option RationalPolynomial)) (store : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) :
    electionAVMixedBlockLevel bound level (electionAVRationalArray rooted) (stock.map (Option.map electionAVRationalArray))
      (electionAVRationalNetworkStore store)=
      (electionAVPolynomialBlockLevel bound level rooted stock store).map electionAVRationalBlockTerms := by
  have expNonempty (kind : ElectionAVBlockExponentKind) (steps : Nat) (result : RationalPolynomial)
      (done : electionAVPolynomialBlockExponentRun kind level rooted store steps=some result) : result≠[]:=by
    intro empty
    have width:=election_AV_numeric_dispatch_ENTIRE_block_exponent_width kind level rooted store steps result done
    rw [empty,List.length_nil] at width
    exact nonempty (List.length_eq_zero_iff.mp width.symm)
  rw [electionAVMixedBlockLevel,electionAVPolynomialBlockLevel,election_AV_numeric_dispatch_ENTIRE_stock_lookup]
  change Option.bind _ _=Option.map _ (Option.bind _ _)
  rw [election_AV_numeric_dispatch_ENTIRE_option_bind_map,election_AV_numeric_dispatch_ENTIRE_option_map_bind]
  apply congrArg (fun continuation=>Option.bind ((stock[level]?).join) continuation)
  funext x
  change Option.bind ((store level).map electionAVRationalInnerResult) _=Option.map _ (Option.bind (store level) _)
  rw [election_AV_numeric_dispatch_ENTIRE_option_bind_map,election_AV_numeric_dispatch_ENTIRE_option_map_bind]
  apply congrArg (fun continuation=>Option.bind (store level) continuation)
  funext fields
  rw [election_AV_numeric_dispatch_ENTIRE_block_exponent]
  cases hcDone:electionAVPolynomialBlockExponentRun .cc level rooted store (bound/level) with
  | none=>rfl
  | some hc=>
    dsimp only [Option.map,Bind.bind,Pure.pure,Option.bind]
    rw [election_AV_numeric_dispatch_ENTIRE_block_exponent]
    cases hdDone:electionAVPolynomialBlockExponentRun .dd level rooted store (bound/level) with
    | none=>rfl
    | some hd=>
      dsimp only [Option.map,Bind.bind,Pure.pure,Option.bind]
      rw [election_AV_numeric_dispatch_ENTIRE_exp hc (expNonempty .cc _ _ hcDone),
        election_AV_numeric_dispatch_ENTIRE_exp hd (expNonempty .dd _ _ hdDone)]
      dsimp only [Bind.bind,Pure.pure,Option.bind]
      rw [election_AV_numeric_dispatch_ENTIRE_block_exponent]
      cases hpDone:electionAVPolynomialBlockExponentRun .pair level rooted store (bound/(2*level)) with
      | none=>rfl
      | some hp=>
        dsimp only [Option.map,Bind.bind,Pure.pure,Option.bind]
        rw [election_AV_numeric_dispatch_ENTIRE_exp hp (expNonempty .pair _ _ hpDone)]
        dsimp only [Bind.bind,Pure.pure,Option.bind]
        rw [election_AV_numeric_dispatch_ENTIRE_block_two]
        change Option.bind _ _=Option.map _ (Option.bind _ _)
        rw [election_AV_numeric_dispatch_ENTIRE_option_bind_map,election_AV_numeric_dispatch_ENTIRE_option_map_bind]
        apply congrArg (fun continuation=>Option.bind (electionAVPolynomialBlockTwoLevel bound level rooted stock store) continuation)
        funext two
        simp only [electionAVRationalInnerResult,electionAVRationalDual,election_AV_numeric_dispatch_ENTIRE_zero_like,
          election_AV_numeric_dispatch_ENTIRE_set,election_AV_numeric_dispatch_ENTIRE_mul,election_AV_numeric_dispatch_ENTIRE_block_bar]
        change Option.bind (electionAVMixedBlockRingOuterRun bound level (electionAVRationalArray rooted)
          (electionAVRationalDual (x,(electionAVSourcePolynomialZeroLike rooted).set 0 1))
          (fun q=>electionAVRationalDual (fields.promoted q)) (stock.map (Option.map electionAVRationalArray)) (electionAVRationalNetworkStore store)
          (bound/level) (electionAVMixedNetworkDualOps (electionAVRationalArray rooted)).zero) _=_
        rw [(election_AV_numeric_dispatch_ENTIRE_dual_operations rooted).zero,election_AV_numeric_dispatch_ENTIRE_block_ring]
        change Option.bind _ _=Option.map _ (Option.bind _ _)
        rw [election_AV_numeric_dispatch_ENTIRE_option_bind_map,election_AV_numeric_dispatch_ENTIRE_option_map_bind]
        apply congrArg (fun continuation=>Option.bind (electionAVPolynomialBlockRingOuterRun bound level rooted
          (x,(electionAVSourcePolynomialZeroLike rooted).set 0 1) fields.promoted stock store (bound/level)
          (electionAVNetworkPolynomialDualOps rooted).zero) continuation)
        funext ring
        exact congrArg some (election_AV_numeric_dispatch_ENTIRE_block_terms rooted
          (x,(electionAVSourcePolynomialZeroLike rooted).set 0 1)
          (two.fst,electionAVSourcePolynomialZeroLike rooted)
          (electionAVSourcePolynomialMul two.fst (electionAVPolynomialBlockBarPM rooted (electionAVSourcePolynomialExp hp) two.snd),electionAVSourcePolynomialZeroLike rooted)
          (electionAVSourcePolynomialExp hc,electionAVSourcePolynomialMul (electionAVSourcePolynomialExp hc) (fields.series .c).snd)
          (electionAVSourcePolynomialExp hd,electionAVSourcePolynomialMul (electionAVSourcePolynomialExp hd) (fields.series .d).snd)
          ring fields.series fields.primitive)

attribute [local irreducible] electionAVMixedBlockLevel electionAVPolynomialBlockLevel

def electionAVRationalBlockStore (store : ElectionAVBlockOutputStore ElectionAVSourcePolynomialDual) :
    ElectionAVBlockOutputStore ElectionAVMixedDual := fun level=>(store level).map electionAVRationalBlockTerms

theorem election_AV_numeric_dispatch_ENTIRE_block_put (store : ElectionAVBlockOutputStore ElectionAVSourcePolynomialDual)
    (level : Nat) (result : ElectionAVBlockTermValues ElectionAVSourcePolynomialDual) :
    electionAVBlockOutputPut (electionAVRationalBlockStore store) level (electionAVRationalBlockTerms result)=
      electionAVRationalBlockStore (electionAVBlockOutputPut store level result) := by
  funext key
  by_cases same:key=level <;>
    simp only [electionAVBlockOutputPut,electionAVRationalBlockStore,same,ite_true,ite_false,Option.map_some]

theorem election_AV_numeric_dispatch_ENTIRE_block_run (bound : Nat) (rooted : RationalPolynomial) (nonempty : rooted≠[])
    (stock : List (Option RationalPolynomial)) (network : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (steps : Nat) :
    electionAVMixedBlockLevelsRun bound (electionAVRationalArray rooted) (stock.map (Option.map electionAVRationalArray))
      (electionAVRationalNetworkStore network) steps=
      (electionAVPolynomialBlockLevelsRun bound rooted stock network steps).map electionAVRationalBlockStore := by
  induction steps with
  | zero=>rfl
  | succ steps ih=>
    rw [electionAVMixedBlockLevelsRun,electionAVPolynomialBlockLevelsRun,ih]
    change Option.bind _ _=Option.map _ (Option.bind _ _)
    rw [election_AV_numeric_dispatch_ENTIRE_option_bind_map,election_AV_numeric_dispatch_ENTIRE_option_map_bind]
    apply congrArg (fun continuation=>Option.bind (electionAVPolynomialBlockLevelsRun bound rooted stock network steps) continuation)
    funext previous
    rw [election_AV_numeric_dispatch_ENTIRE_block_level _ _ _ nonempty]
    cases electionAVPolynomialBlockLevel bound (bound-steps) rooted stock network with
    | none=>rfl
    | some result=>exact congrArg some (election_AV_numeric_dispatch_ENTIRE_block_put previous _ result)

attribute [local irreducible] electionAVMixedBlockLevelsRun electionAVPolynomialBlockLevelsRun

/-- Actual default caller: X is generated before the shared network,
which is consumed once by the entire descending raw block evaluator. -/
def electionAVLiteralMixedDefaultBlockLevels (env : ElectionAVLiteralGlobalEnvironment) (rooted : ElectionAVMixedArray) :
    Option (ElectionAVBlockOutputStore ElectionAVMixedDual) := do
  let (stock,network)←electionAVLiteralMixedDefaultNetworkLevels env rooted
  electionAVLiteralMixedBlockLevelsRun electionAVLiteralGlobalTables (rooted.length-1) rooted stock network (rooted.length-1)

def electionAVPolynomialDefaultBlockLevels (rooted : RationalPolynomial) :
    Option (ElectionAVBlockOutputStore ElectionAVSourcePolynomialDual) := do
  let (stock,network)←electionAVNetworkPolynomialLevels rooted none
  electionAVPolynomialBlockLevelsRun (rooted.length-1) rooted stock network (rooted.length-1)

/-- Complete numeric DEFAULT _av_block_levels(rooted), with no
provided X, network result, grammar, count or successful output premise. -/
theorem election_AV_numeric_dispatch_ENTIRE_actual_DEFAULT_WHOLE_raw_BLOCK (env : ElectionAVLiteralGlobalEnvironment)
    (rooted : RationalPolynomial) (nonempty : rooted≠[]) :
    electionAVLiteralMixedDefaultBlockLevels env (electionAVRationalArray rooted)=
      (electionAVPolynomialDefaultBlockLevels rooted).map electionAVRationalBlockStore := by
  rw [electionAVLiteralMixedDefaultBlockLevels,electionAVPolynomialDefaultBlockLevels,
    election_AV_numeric_dispatch_ENTIRE_actual_default_WHOLE_raw_NETWORK _ _ nonempty]
  change Option.bind _ _=Option.map _ (Option.bind _ _)
  rw [election_AV_numeric_dispatch_ENTIRE_option_bind_map,election_AV_numeric_dispatch_ENTIRE_option_map_bind]
  apply congrArg (fun continuation=>Option.bind (electionAVNetworkPolynomialLevels rooted none) continuation)
  funext pair
  rcases pair with ⟨stock,network⟩
  dsimp only
  rw [election_AV_GLOBALS_BLOCK_ENTIRE_actual_raw_DESCENDING_BLOCK_run_preserves_EVERY_same_NETWORK_read_out_prime_write_and_failure_at_EVERY_prefix]
  have width:(electionAVRationalArray rooted).length=rooted.length:=List.length_map _
  rw [width]
  exact election_AV_numeric_dispatch_ENTIRE_block_run _ _ nonempty _ _ _

def electionAVLiteralMixedDefaultBlockReturnedColumns (env : ElectionAVLiteralGlobalEnvironment) (rooted : ElectionAVMixedArray) :
    Option ((Nat→Option ElectionAVMixedArray)×(Nat→Option ElectionAVMixedArray)) :=
  (electionAVLiteralMixedDefaultBlockLevels env rooted).map (fun store=>(electionAVBlockOutputColumn false store,electionAVBlockOutputColumn true store))

theorem election_AV_numeric_dispatch_ENTIRE_actual_DEFAULT_WHOLE_raw_BLOCK_OUT_and_PRIME (env : ElectionAVLiteralGlobalEnvironment)
    (rooted : RationalPolynomial) (nonempty : rooted≠[]) :
    electionAVLiteralMixedDefaultBlockReturnedColumns env (electionAVRationalArray rooted)=
      (electionAVPolynomialDefaultBlockLevels rooted).map (fun store=>
        (fun level=>(electionAVBlockOutputColumn false store level).map electionAVRationalArray,
         fun level=>(electionAVBlockOutputColumn true store level).map electionAVRationalArray)) := by
  rw [electionAVLiteralMixedDefaultBlockReturnedColumns,election_AV_numeric_dispatch_ENTIRE_actual_DEFAULT_WHOLE_raw_BLOCK _ _ nonempty,Option.map_map]
  apply congrArg (fun observe=>Option.map observe (electionAVPolynomialDefaultBlockLevels rooted))
  funext store
  apply Prod.ext <;> funext level <;>
    simp only [Function.comp_def] <;>
    unfold electionAVBlockOutputColumn electionAVRationalBlockStore <;>
    cases store level <;> rfl

theorem election_AV_numeric_dispatch_ENTIRE_actual_EMPTY_default_NETWORK_BLOCK_and_return_FAILURES
    (env : ElectionAVLiteralGlobalEnvironment) :
    electionAVLiteralMixedDefaultNetworkLevels env []=none ∧
      electionAVLiteralMixedDefaultBlockLevels env []=none ∧
      electionAVLiteralMixedDefaultBlockReturnedColumns env []=none := by
  exact ⟨rfl,rfl,rfl⟩


theorem election_AV_numeric_dispatch_ENTIRE_block_exponent_succeeds (bound level : Nat) (positive : 0<level)
    (kind : ElectionAVBlockExponentKind) (rooted : RationalPolynomial) (store : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 store) (steps : Nat)
    (within : steps≤bound/electionAVBlockExponentStride level kind) :
    ∃ result,electionAVPolynomialBlockExponentRun kind level rooted store steps=some result := by
  have stridePositive:0<electionAVBlockExponentStride level kind:=by
    cases kind <;> simp only [electionAVBlockExponentStride] <;> omega
  induction steps with
  | zero=>exact ⟨_,by rw [electionAVPolynomialBlockExponentRun]⟩
  | succ steps ih=>
    obtain ⟨previous,done⟩:=ih (by omega)
    have reached:electionAVBlockExponentStride level kind*(steps+1)≤bound:=by
      simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le stridePositive).mp within
    obtain ⟨fields,present⟩:=(domain _).mpr ⟨Nat.mul_pos stridePositive (by omega),reached⟩
    rw [electionAVPolynomialBlockExponentRun,done]
    simp only [Bind.bind,Pure.pure,Option.bind,present]
    exact ⟨_,rfl⟩

theorem election_AV_numeric_dispatch_ENTIRE_block_two_succeeds (bound level : Nat) (positive : 0<level)
    (rooted : RationalPolynomial) (stock : List (Option RationalPolynomial))
    (stockPresent : ∀ key,0<key→key≤bound→∃ x,(stock[key]?).join=some x)
    (store : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (domain : ElectionAVNetworkLevelStoreDomain bound 0 store) :
    ∃ result,electionAVPolynomialBlockTwoLevel bound level rooted stock store=some result := by
  rw [electionAVPolynomialBlockTwoLevel]
  split
  · rename_i within
    obtain ⟨x,xRead⟩:=stockPresent (2*level) (by omega) within
    obtain ⟨fields,present⟩:=(domain (2*level)).mpr ⟨by omega,within⟩
    simp only [xRead,Bind.bind,Pure.pure,Option.bind,present]
    exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

theorem election_AV_numeric_dispatch_ENTIRE_block_ring_succeeds (bound level : Nat) (positive : 0<level)
    (rooted : RationalPolynomial) (xd : ElectionAVSourcePolynomialDual) (currentA : ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual)
    (stock : List (Option RationalPolynomial)) (stockPresent : ∀ key,0<key→key≤bound→∃ x,(stock[key]?).join=some x)
    (store : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (domain : ElectionAVNetworkLevelStoreDomain bound 0 store)
    (steps : Nat) (within : steps≤bound/level) (initial : ElectionAVSourcePolynomialDual) :
    ∃ result,electionAVPolynomialBlockRingOuterRun bound level rooted xd currentA stock store steps initial=some result := by
  induction steps with
  | zero=>exact ⟨_,by rw [electionAVPolynomialBlockRingOuterRun]⟩
  | succ steps ih=>
    obtain ⟨previous,done⟩:=ih (by omega)
    have reached:level*(steps+1)≤bound:=by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le positive).mp within
    have factors:∃ pair,electionAVPolynomialBlockRingFactors rooted level (steps+1) xd currentA stock store=some pair:=by
      rw [electionAVPolynomialBlockRingFactors]
      split
      · exact ⟨_,rfl⟩
      · obtain ⟨x,xRead⟩:=stockPresent (level*(steps+1)) (Nat.mul_pos positive (by omega)) reached
        obtain ⟨fields,present⟩:=(domain _).mpr ⟨Nat.mul_pos positive (by omega),reached⟩
        simp only [xRead,Bind.bind,Pure.pure,Option.bind,present]
        exact ⟨_,rfl⟩
    obtain ⟨pair,factorDone⟩:=factors
    rw [electionAVPolynomialBlockRingOuterRun,done]
    simp only [Bind.bind,Pure.pure,Option.bind,factorDone]
    exact ⟨_,rfl⟩

theorem election_AV_numeric_dispatch_ENTIRE_block_level_succeeds (bound level : Nat) (positive : 0<level) (within : level≤bound)
    (rooted : RationalPolynomial) (stock : List (Option RationalPolynomial))
    (stockPresent : ∀ key,0<key→key≤bound→∃ x,(stock[key]?).join=some x)
    (store : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (domain : ElectionAVNetworkLevelStoreDomain bound 0 store) :
    ∃ result,electionAVPolynomialBlockLevel bound level rooted stock store=some result := by
  obtain ⟨x,xRead⟩:=stockPresent level positive within
  obtain ⟨fields,present⟩:=(domain level).mpr ⟨positive,within⟩
  obtain ⟨hc,cDone⟩:=election_AV_numeric_dispatch_ENTIRE_block_exponent_succeeds bound level positive .cc rooted store domain (bound/level) (Nat.le_refl _)
  obtain ⟨hd,dDone⟩:=election_AV_numeric_dispatch_ENTIRE_block_exponent_succeeds bound level positive .dd rooted store domain (bound/level) (Nat.le_refl _)
  obtain ⟨hp,pDone⟩:=election_AV_numeric_dispatch_ENTIRE_block_exponent_succeeds bound level positive .pair rooted store domain (bound/(2*level)) (Nat.le_refl _)
  obtain ⟨two,tDone⟩:=election_AV_numeric_dispatch_ENTIRE_block_two_succeeds bound level positive rooted stock stockPresent store domain
  obtain ⟨ring,rDone⟩:=election_AV_numeric_dispatch_ENTIRE_block_ring_succeeds bound level positive rooted
    (x,(electionAVSourcePolynomialZeroLike rooted).set 0 1) fields.promoted stock stockPresent store domain
    (bound/level) (Nat.le_refl _) (electionAVNetworkPolynomialDualOps rooted).zero
  simp only [electionAVPolynomialBlockLevel,xRead,present,cDone,dDone,pDone,tDone,rDone,Bind.bind,Pure.pure,Option.bind]
  exact ⟨_,rfl⟩

theorem election_AV_numeric_dispatch_ENTIRE_block_run_succeeds_EXACT_domain (bound : Nat) (rooted : RationalPolynomial)
    (stock : List (Option RationalPolynomial)) (stockPresent : ∀ key,0<key→key≤bound→∃ x,(stock[key]?).join=some x)
    (network : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (domain : ElectionAVNetworkLevelStoreDomain bound 0 network)
    (steps : Nat) (within : steps≤bound) :
    ∃ out,electionAVPolynomialBlockLevelsRun bound rooted stock network steps=some out ∧ ElectionAVBlockOutputDomain bound (bound-steps) out := by
  induction steps with
  | zero=>
    refine ⟨(fun _=>none),by rw [electionAVPolynomialBlockLevelsRun],?_⟩
    intro key
    constructor
    · rintro ⟨r,h⟩;cases h
    · intro limits;omega
  | succ steps ih=>
    obtain ⟨previous,pDone,pDomain⟩:=ih (by omega)
    obtain ⟨result,rDone⟩:=election_AV_numeric_dispatch_ENTIRE_block_level_succeeds bound (bound-steps) (by omega) (by omega) rooted stock stockPresent network domain
    refine ⟨electionAVBlockOutputPut previous (bound-steps) result,?_,?_⟩
    · rw [electionAVPolynomialBlockLevelsRun,pDone]
      simp only [Bind.bind,Pure.pure,Option.bind,rDone]
    · have d:=election_AV_block_ENTIRE_descending_write_has_EXACT_updated_source_domain bound (bound-steps) (by omega) (by omega) previous pDomain result
      have subtraction:bound-steps-1=bound-(steps+1):=by omega
      simpa only [subtraction] using d

/-- Genuine original rooted input, generated default X, actual
shared network and complete scalar block output, with exact domains.
The NETWORK retains its protected original graph-count meaning; the
scalar BLOCK's final original-count identification remains separate. -/
theorem election_AV_numeric_dispatch_ENTIRE_original_rooted_SOURCE_actual_DEFAULT_NETWORK_and_WHOLE_raw_BLOCK
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) :
    let rooted:=electionAVCycleDegreeVector bound (electionBlockTreeActualRootedArticulationSource bound)
    ∃ network out,
      electionAVLiteralMixedDefaultNetworkLevels env (electionAVRationalArray rooted)=
        some ((electionAVNetworkPolynomialXStock rooted none).map (Option.map electionAVRationalArray),electionAVRationalNetworkStore network) ∧
      ElectionAVNetworkLevelStoreDomain bound 0 network ∧ ElectionAVNetworkStoredOriginalGraphCounts bound network ∧
      electionAVLiteralMixedDefaultBlockLevels env (electionAVRationalArray rooted)=some (electionAVRationalBlockStore out) ∧
      ElectionAVBlockOutputDomain bound 0 out ∧ ElectionAVBlockOutputDomain bound 0 (electionAVRationalBlockStore out) ∧
      electionAVLiteralMixedDefaultBlockReturnedColumns env (electionAVRationalArray rooted)=some
        (fun level=>(electionAVBlockOutputColumn false out level).map electionAVRationalArray,
         fun level=>(electionAVBlockOutputColumn true out level).map electionAVRationalArray) := by
  dsimp only
  let rooted:=electionAVCycleDegreeVector bound (electionBlockTreeActualRootedArticulationSource bound)
  have model:=election_AV_projection_ENTIRE_original_sparse_SOURCE_vector_ALL_degrees bound (electionBlockTreeActualRootedArticulationSource bound)
  have width:rooted.length=bound+1:=model.1
  have nonempty:rooted≠[]:=by intro empty;rw [empty,List.length_nil] at width;omega
  have cutoff:rooted.length-1=bound:=by rw [width];omega
  obtain ⟨network,nDone,nDomain,counts⟩:=election_AV_network_genuine_ENTIRE_original_rooted_SOURCE_VECTOR_actual_NETWORK_LEVELS_computes_original_graph_counts bound
  have stockModels:=election_AV_network_outer_ENTIRE_actual_default_X_stock_models_FULL_source_Adams_stock bound rooted
    (electionBlockTreeActualRootedArticulationSource bound) model
    (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound)
  have stockPresent:∀ key,0<key→key≤bound→∃ x,((electionAVNetworkPolynomialXStock rooted none)[key]?).join=some x:=by
    intro key positive within
    obtain ⟨x,sx,xRead,_,_,_⟩:=stockModels.2.2.2.2 key positive within
    exact ⟨x,xRead⟩
  obtain ⟨out,bDone,bDomain⟩:=election_AV_numeric_dispatch_ENTIRE_block_run_succeeds_EXACT_domain bound rooted _ stockPresent network nDomain bound (Nat.le_refl _)
  have whole:electionAVPolynomialDefaultBlockLevels rooted=some out:=by
    rw [electionAVPolynomialDefaultBlockLevels,nDone]
    dsimp only [Bind.bind,Pure.pure,Option.bind]
    rw [cutoff]
    exact bDone
  have networkDone:=election_AV_numeric_dispatch_ENTIRE_actual_default_WHOLE_raw_NETWORK env rooted nonempty
  rw [nDone] at networkDone
  have blockDone:=election_AV_numeric_dispatch_ENTIRE_actual_DEFAULT_WHOLE_raw_BLOCK env rooted nonempty
  rw [whole] at blockDone
  have columns:=election_AV_numeric_dispatch_ENTIRE_actual_DEFAULT_WHOLE_raw_BLOCK_OUT_and_PRIME env rooted nonempty
  rw [whole] at columns
  have outputDomain:ElectionAVBlockOutputDomain bound 0 out:=by simpa only [Nat.sub_self] using bDomain
  refine ⟨network,out,networkDone,nDomain,counts,blockDone,outputDomain,?_,columns⟩
  intro key
  rw [←outputDomain key]
  constructor
  · rintro ⟨result,present⟩
    unfold electionAVRationalBlockStore at present
    cases found:out key with
    | none=>rw [found] at present;cases present
    | some actual=>exact ⟨actual,rfl⟩
  · rintro ⟨result,present⟩
    exact ⟨electionAVRationalBlockTerms result,by unfold electionAVRationalBlockStore;rw [present];rfl⟩

theorem election_AV_numeric_dispatch_ENTIRE_actual_PRIVATE_ZERO_CUTOFF_returns_EMPTY_out_PRIME_without_inventing_level_ONE
    (env : ElectionAVLiteralGlobalEnvironment) :
    electionAVLiteralMixedDefaultBlockReturnedColumns env (electionAVRationalArray [0])=
      some ((fun _=>none),(fun _=>none)) := by
  rw [election_AV_numeric_dispatch_ENTIRE_actual_DEFAULT_WHOLE_raw_BLOCK_OUT_and_PRIME env [0] (by intro h;cases h)]
  have empty:electionAVPolynomialDefaultBlockLevels [0]=some (fun _=>none):=by
    rw [electionAVPolynomialDefaultBlockLevels,electionAVNetworkPolynomialLevels]
    change Option.bind ((electionAVNetworkPolynomialOuterRun 0 [0] (electionAVNetworkPolynomialXStock [0] none) 0 (fun _=>none)).map _) _=_
    rw [electionAVNetworkPolynomialOuterRun]
    dsimp only [Option.map_some,Bind.bind,Pure.pure,Option.bind]
    change electionAVPolynomialBlockLevelsRun 0 [0] (electionAVNetworkPolynomialXStock [0] none) (fun _=>none) 0=some (fun _=>none)
    rw [electionAVPolynomialBlockLevelsRun]
  rw [empty]
  rfl

end


section

theorem election_AV_scalar_degree_ENTIRE_add (bound : Nat) (a b : RationalPolynomial) (s t : ElectionRationalCycleTable)
    (left : RationalPolynomialModels bound a (electionAVCycleDegreeSeries s))
    (right : RationalPolynomialModels bound b (electionAVCycleDegreeSeries t)) :
    RationalPolynomialModels bound (electionAVSourcePolynomialAdd a [b])
      (electionAVCycleDegreeSeries (electionRationalCycleAdd bound [s,t])) := by
  apply election_AV_projection_ENTIRE_actual_VECTOR_ADD_models_FULL_sparse_SOURCE bound a [b] s [t] left rfl
  intro i inside
  have zero:i=0:=by
    have small:i<1:=by simpa only [List.length_singleton] using inside
    omega
  subst i
  exact right

/-- Completed scalar and sparse NETWORK stores are read together;
no desired higher graph count or nonmissing lookup is a premise. -/
theorem election_AV_scalar_degree_ENTIRE_completed_NETWORK_read (bound level : Nat) (positive : 0<level) (within : level≤bound)
    (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (source : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (models : ElectionAVNetworkStoredLevelsModels bound native source) (domain : ElectionAVNetworkLevelStoreDomain bound 0 native) :
    ∃ a b,native level=some a ∧ source level=some b ∧
      ElectionAVNetworkInnerRunModels (ElectionAVSourcePolynomialDualModels bound) a b := by
  obtain ⟨a,present⟩:=(domain level).mpr ⟨positive,within⟩
  have related:=models level
  rw [present] at related
  cases found:source level with
  | none=>rw [found] at related;cases related
  | some b=>exact ⟨a,b,present,rfl,by simpa only [found] using related⟩

theorem election_AV_scalar_degree_ENTIRE_block_operand (bound : Nat) (kind : ElectionAVBlockExponentKind)
    (native : ElectionAVNetworkInnerRunResult ElectionAVSourcePolynomialDual) (source : ElectionAVNetworkInnerRunResult ElectionAVSourceCycleDual)
    (models : ElectionAVNetworkInnerRunModels (ElectionAVSourcePolynomialDualModels bound) native source)
    (positive : ∀ q,ElectionRationalCycleMinimumDegree 1 (source.series q).fst) :
    RationalPolynomialModels bound (electionAVPolynomialBlockExponentOperand kind native)
      (electionAVCycleDegreeSeries (electionAVSourceBlockExponentOperand bound kind source)) ∧
      ElectionRationalCycleMinimumDegree 1 (electionAVSourceBlockExponentOperand bound kind source) := by
  cases kind with
  | cc=>exact ⟨(models.1 .c).1,positive .c⟩
  | dd=>exact ⟨(models.1 .d).1,positive .d⟩
  | pair=>
    refine ⟨election_AV_scalar_degree_ENTIRE_add bound _ _ _ _ (models.1 .c).1 (models.1 .d).1,?_⟩
    apply election_rational_cycle_ENTIRE_add_minimum_degree
    intro table member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact positive .c
    · exact positive .d

/-- Every partial CC/DD/pair loop models the sparse source at all
degrees through the cutoff, and derives the positive EXP domain. -/
theorem election_AV_scalar_degree_ENTIRE_block_exponents (bound level : Nat) (positive : 0<level)
    (kind : ElectionAVBlockExponentKind) (rooted : RationalPolynomial) (width : rooted.length=bound+1)
    (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (source : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (models : ElectionAVNetworkStoredLevelsModels bound native source) (domain : ElectionAVNetworkLevelStoreDomain bound 0 native)
    (sourcePositive : ElectionAVNetworkStoredLevelsPositive source) :
    ∀ steps,steps≤bound/electionAVBlockExponentStride level kind→∃ a b,
      electionAVPolynomialBlockExponentRun kind level rooted native steps=some a ∧
      electionAVSourceBlockExponentRun bound kind level source steps=some b ∧
      RationalPolynomialModels bound a (electionAVCycleDegreeSeries b) ∧ ElectionRationalCycleMinimumDegree 1 b := by
  have stridePositive:0<electionAVBlockExponentStride level kind:=by
    cases kind <;> simp only [electionAVBlockExponentStride] <;> omega
  intro steps
  induction steps with
  | zero=>
    intro _
    exact ⟨_,[],rfl,rfl,election_AV_source_arithmetic_ENTIRE_zero_like_ALL_cells bound rooted width,
      fun _ absent=>False.elim (List.not_mem_nil absent)⟩
  | succ steps ih=>
    intro within
    obtain ⟨a,b,nDone,sDone,model,lower⟩:=ih (by omega)
    have reached:electionAVBlockExponentStride level kind*(steps+1)≤bound:=by
      simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le stridePositive).mp within
    obtain ⟨nf,sf,nRead,sRead,related⟩:=election_AV_scalar_degree_ENTIRE_completed_NETWORK_read bound _
      (Nat.mul_pos stridePositive (by omega)) reached native source models domain
    have operand:=election_AV_scalar_degree_ENTIRE_block_operand bound kind nf sf related (sourcePositive _ sf sRead)
    have weighted:=election_AV_projection_ENTIRE_actual_VECTOR_SCALE_models_FULL_sparse_SOURCE bound _ _ operand.1 (electionAVBlockExponentWeight kind (steps+1))
    have sum:=election_AV_scalar_degree_ENTIRE_add bound _ _ _ _ model weighted
    refine ⟨_,_,?_,?_,sum,?_⟩
    · rw [electionAVPolynomialBlockExponentRun,nDone,nRead];rfl
    · rw [electionAVSourceBlockExponentRun,sDone,sRead];rfl
    · apply election_rational_cycle_ENTIRE_add_minimum_degree
      intro table member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl
      · exact lower
      · exact election_rational_cycle_ENTIRE_scale_minimum_degree bound 1 _ operand.2 _

theorem election_AV_scalar_degree_ENTIRE_two_level (bound level : Nat) (positive : 0<level)
    (rooted : RationalPolynomial) (width : rooted.length=bound+1)
    (nativeX : List (Option RationalPolynomial)) (sourceX : List (Option ElectionRationalCycleTable))
    (xModels : ElectionAVNetworkXStockModels bound nativeX sourceX)
    (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (source : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (models : ElectionAVNetworkStoredLevelsModels bound native source) (domain : ElectionAVNetworkLevelStoreDomain bound 0 native) :
    ∃ a b,electionAVPolynomialBlockTwoLevel bound level rooted nativeX native=some a ∧
      electionAVSourceBlockTwoLevel bound level sourceX source=some b ∧
      RationalPolynomialModels bound a.fst (electionAVCycleDegreeSeries b.fst) ∧
      RationalPolynomialModels bound a.snd (electionAVCycleDegreeSeries b.snd) := by
  by_cases inside:2*level≤bound
  · obtain ⟨x,sx,nRead,sRead,xModel,_⟩:=xModels.2.2.2.2 (2*level) (by omega) inside
    obtain ⟨nf,sf,nFields,sFields,related⟩:=election_AV_scalar_degree_ENTIRE_completed_NETWORK_read bound (2*level) (by omega) inside native source models domain
    refine ⟨(x,electionAVSourcePolynomialAdd (nf.series .c).fst [(nf.series .d).fst]),
      (sx,electionRationalCycleAdd bound [(sf.series .c).fst,(sf.series .d).fst]),
      ?_,?_,xModel,election_AV_scalar_degree_ENTIRE_add bound _ _ _ _ (related.1 .c).1 (related.1 .d).1⟩
    · rw [electionAVPolynomialBlockTwoLevel,ite_eq_left inside,nRead,nFields];rfl
    · rw [electionAVSourceBlockTwoLevel,ite_eq_left inside,sRead,sFields];rfl
  · have zero:=election_AV_source_arithmetic_ENTIRE_zero_like_ALL_cells bound rooted width
    exact ⟨_,_,by rw [electionAVPolynomialBlockTwoLevel,ite_eq_right inside],by rw [electionAVSourceBlockTwoLevel,ite_eq_right inside],zero,zero⟩

theorem election_AV_scalar_degree_ENTIRE_ring_factors (bound level period : Nat) (positive : 0<level) (term : period∈List.range (bound/level+1))
    (rooted : RationalPolynomial) (width : rooted.length=bound+1)
    (xd : ElectionAVSourcePolynomialDual) (sx : ElectionAVSourceCycleDual)
    (currentA : ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual) (sourceA : ElectionOriginalElevenResidual→ElectionAVSourceCycleDual)
    (xModel : ElectionAVSourcePolynomialDualModels bound xd sx)
    (aModels : ∀ q,ElectionAVSourcePolynomialDualModels bound (currentA q) (sourceA q))
    (nativeX : List (Option RationalPolynomial)) (sourceX : List (Option ElectionRationalCycleTable))
    (stockModels : ElectionAVNetworkXStockModels bound nativeX sourceX)
    (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (source : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (models : ElectionAVNetworkStoredLevelsModels bound native source) (domain : ElectionAVNetworkLevelStoreDomain bound 0 native)
    (periodPositive : 0<period) :
    ∃ a b,electionAVPolynomialBlockRingFactors rooted level period xd currentA nativeX native=some a ∧
      electionAVSourceBlockRingFactors bound level period sx sourceA sourceX source=some b ∧
      ElectionAVSourcePolynomialDualModels bound a.fst b.fst ∧ ElectionAVSourcePolynomialDualModels bound a.snd b.snd := by
  have ops:=election_AV_network_snapshot_ENTIRE_actual_VECTOR_dual_operations_model_source_operations bound rooted width
  by_cases one:period=1
  · subst period
    exact ⟨_,_,rfl,rfl,ops.mul _ _ _ _ xModel (aModels .c),
      ops.mul _ _ _ _ xModel (ops.add _ _ _ _ (aModels .rap) (.cons (aModels .e) .nil))⟩
  · have within:period≤bound/level:=by have low:=List.mem_range.mp term;omega
    have reached:level*period≤bound:=by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le positive).mp within
    obtain ⟨x,sx,nRead,sRead,xWords,_⟩:=stockModels.2.2.2.2 (level*period) (Nat.mul_pos positive periodPositive) reached
    obtain ⟨a,b,nFields,sFields,related⟩:=election_AV_scalar_degree_ENTIRE_completed_NETWORK_read bound (level*period)
      (Nat.mul_pos positive periodPositive) reached native source models domain
    have sum:=election_AV_scalar_degree_ENTIRE_add bound _ _ _ _ (related.2.2.1 .rap).1 (related.2.2.1 .e).1
    have emptyModel:=election_AV_projection_ENTIRE_actual_VECTOR_MUL_models_FULL_sparse_SOURCE bound _ _ _ _ xWords (related.2.2.1 .c).1
    have occupiedModel:=election_AV_projection_ENTIRE_actual_VECTOR_MUL_models_FULL_sparse_SOURCE bound _ _ _ _ xWords sum
    have zero:=election_AV_source_arithmetic_ENTIRE_zero_like_ALL_cells bound rooted width
    refine ⟨((electionAVSourcePolynomialMul x (a.promoted .c).fst,electionAVSourcePolynomialZeroLike rooted),
      (electionAVSourcePolynomialMul x (electionAVSourcePolynomialAdd (a.promoted .rap).fst [(a.promoted .e).fst]),electionAVSourcePolynomialZeroLike rooted)),
      ((electionRationalCycleMul bound sx (b.promoted .c).fst,[]),
      (electionRationalCycleMul bound sx (electionRationalCycleAdd bound [(b.promoted .rap).fst,(b.promoted .e).fst]),[])),
      ?_,?_,⟨emptyModel,zero⟩,⟨occupiedModel,zero⟩⟩
    · rw [electionAVPolynomialBlockRingFactors,ite_eq_right one,nRead,nFields];rfl
    · rw [electionAVSourceBlockRingFactors,ite_eq_right one,sRead,sFields];rfl

/-- The actual k/m driver, including the extra k=1 derivative
position, all powers, traces and totient fractions, at every cutoff. -/
theorem election_AV_scalar_degree_ENTIRE_ring (bound level : Nat) (positive : 0<level)
    (rooted : RationalPolynomial) (width : rooted.length=bound+1)
    (xd : ElectionAVSourcePolynomialDual) (sx : ElectionAVSourceCycleDual)
    (currentA : ElectionOriginalElevenResidual→ElectionAVSourcePolynomialDual) (sourceA : ElectionOriginalElevenResidual→ElectionAVSourceCycleDual)
    (xModel : ElectionAVSourcePolynomialDualModels bound xd sx)
    (aModels : ∀ q,ElectionAVSourcePolynomialDualModels bound (currentA q) (sourceA q))
    (nativeX : List (Option RationalPolynomial)) (sourceX : List (Option ElectionRationalCycleTable))
    (stockModels : ElectionAVNetworkXStockModels bound nativeX sourceX)
    (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (source : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (models : ElectionAVNetworkStoredLevelsModels bound native source) (domain : ElectionAVNetworkLevelStoreDomain bound 0 native)
    (initial : ElectionAVSourcePolynomialDual) (sourceInitial : ElectionAVSourceCycleDual)
    (initialModel : ElectionAVSourcePolynomialDualModels bound initial sourceInitial) :
    ∀ steps,steps≤bound/level→∃ a b,
      electionAVPolynomialBlockRingOuterRun bound level rooted xd currentA nativeX native steps initial=some a ∧
      electionAVSourceBlockRingOuterRun bound level sx sourceA sourceX source steps sourceInitial=some b ∧
      ElectionAVSourcePolynomialDualModels bound a b := by
  have ops:=election_AV_network_snapshot_ENTIRE_actual_VECTOR_dual_operations_model_source_operations bound rooted width
  intro steps
  induction steps with
  | zero=>intro _;exact ⟨initial,sourceInitial,rfl,rfl,initialModel⟩
  | succ steps ih=>
    intro within
    obtain ⟨previous,sourcePrevious,nDone,sDone,previousModel⟩:=ih (by omega)
    have term:steps+1∈List.range (bound/level+1):=List.mem_range.mpr (by omega)
    obtain ⟨factors,sourceFactors,nFactors,sFactors,emptyModel,occupiedModel⟩:=election_AV_scalar_degree_ENTIRE_ring_factors
      bound level (steps+1) positive term rooted width xd sx currentA sourceA xModel aModels nativeX sourceX stockModels native source models domain (by omega)
    have transferModel:=election_AV_ring_matrix_ENTIRE_actual_TRANSFER_models_EVERY_cell_BOTH_columns ops _ _ _ _ emptyModel occupiedModel
    have resultModel:=(election_AV_ring_matrix_ENTIRE_complete_actual_INNER_loop_models_ALL_partial_powers_and_FULL_trace ops _ _
      transferModel (steps+1) previous sourcePrevious previousModel (electionAVBlockRingTop bound level (steps+1))).2
    refine ⟨_,_,?_,?_,resultModel⟩
    · rw [electionAVPolynomialBlockRingOuterRun,nDone,nFactors];rfl
    · rw [electionAVSourceBlockRingOuterRun,sDone,sFactors];rfl


theorem election_AV_scalar_degree_ENTIRE_add_list (bound : Nat) (a : RationalPolynomial) (s : ElectionRationalCycleTable)
    (rest : List RationalPolynomial) (others : List ElectionRationalCycleTable)
    (first : RationalPolynomialModels bound a (electionAVCycleDegreeSeries s))
    (related : ElectionAVNetworkRelatedLists (fun v t=>RationalPolynomialModels bound v (electionAVCycleDegreeSeries t)) rest others) :
    RationalPolynomialModels bound (electionAVSourcePolynomialAdd a rest)
      (electionAVCycleDegreeSeries (electionRationalCycleAdd bound (s::others))) := by
  apply election_AV_projection_ENTIRE_actual_VECTOR_ADD_models_FULL_sparse_SOURCE bound a rest s others first
    (election_AV_network_snapshot_related_lists_length related)
  intro i inside
  exact election_AV_network_snapshot_related_lists_actual_get related i inside _

theorem election_AV_scalar_degree_ENTIRE_barPM (bound : Nat) (rooted : RationalPolynomial) (width : rooted.length=bound+1)
    (h pair : RationalPolynomial) (sourceH sourcePair : ElectionRationalCycleTable)
    (hModel : RationalPolynomialModels bound h (electionAVCycleDegreeSeries sourceH))
    (pairModel : RationalPolynomialModels bound pair (electionAVCycleDegreeSeries sourcePair)) :
    RationalPolynomialModels bound (electionAVPolynomialBlockBarPM rooted h pair)
      (electionAVCycleDegreeSeries (electionAVSourceBlockBarPM bound sourceH sourcePair)) := by
  have ops:=election_AV_network_snapshot_ENTIRE_actual_VECTOR_dual_operations_model_source_operations bound rooted width
  have a:=election_AV_projection_ENTIRE_actual_VECTOR_SCALE_models_FULL_sparse_SOURCE bound _ _ hModel 2
  have b:=election_AV_projection_ENTIRE_actual_VECTOR_SCALE_models_FULL_sparse_SOURCE bound _ _ ops.one.1 (-2)
  have c:=election_AV_projection_ENTIRE_actual_VECTOR_SCALE_models_FULL_sparse_SOURCE bound _ _ pairModel (mkRat (-1) 2)
  exact election_AV_scalar_degree_ENTIRE_add_list bound _ _ _ _ a (.cons b (.cons c .nil))

/-- Whole scalar level, all five source terms and BOTH columns.
Every EXP input is derived from actual completed network writes. -/
theorem election_AV_scalar_degree_ENTIRE_level_ALL_five_terms (bound level : Nat) (positive : 0<level) (within : level≤bound)
    (rooted : RationalPolynomial) (width : rooted.length=bound+1)
    (nativeX : List (Option RationalPolynomial)) (sourceX : List (Option ElectionRationalCycleTable))
    (stockModels : ElectionAVNetworkXStockModels bound nativeX sourceX)
    (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (source : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (models : ElectionAVNetworkStoredLevelsModels bound native source) (domain : ElectionAVNetworkLevelStoreDomain bound 0 native)
    (sourcePositive : ElectionAVNetworkStoredLevelsPositive source) :
    ∃ result expected,electionAVPolynomialBlockLevel bound level rooted nativeX native=some result ∧
      electionAVSourceBlockLevel bound level sourceX source=some expected ∧
      ElectionAVBlockTermsModels (ElectionAVSourcePolynomialDualModels bound) result expected := by
  have ops:=election_AV_network_snapshot_ENTIRE_actual_VECTOR_dual_operations_model_source_operations bound rooted width
  obtain ⟨x,sx,nRead,sRead,xModel,_⟩:=stockModels.2.2.2.2 level positive within
  obtain ⟨nf,sf,nFields,sFields,related⟩:=election_AV_scalar_degree_ENTIRE_completed_NETWORK_read bound level positive within native source models domain
  have xdModel:ElectionAVSourcePolynomialDualModels bound (x,(electionAVSourcePolynomialZeroLike rooted).set 0 1)
      (sx,electionRationalCycleOne):=⟨xModel,ops.one.1⟩
  obtain ⟨hC,sC,nC,sCdone,cModel,cPositive⟩:=election_AV_scalar_degree_ENTIRE_block_exponents
    bound level positive .cc rooted width native source models domain sourcePositive (bound/level) (Nat.le_refl _)
  obtain ⟨hD,sD,nD,sDdone,dModel,dPositive⟩:=election_AV_scalar_degree_ENTIRE_block_exponents
    bound level positive .dd rooted width native source models domain sourcePositive (bound/level) (Nat.le_refl _)
  have mcModel:=election_AV_exp_projection_ENTIRE_literal_STORED_VECTOR_EXP_models_FULL_sparse_SOURCE bound hC sC cModel cPositive
  have mdModel:=election_AV_exp_projection_ENTIRE_literal_STORED_VECTOR_EXP_models_FULL_sparse_SOURCE bound hD sD dModel dPositive
  obtain ⟨hp,sp,nHP,sHP,hpModel,hpPositive⟩:=election_AV_scalar_degree_ENTIRE_block_exponents
    bound level positive .pair rooted width native source models domain sourcePositive (bound/(2*level)) (Nat.le_refl _)
  have hModel:=election_AV_exp_projection_ENTIRE_literal_STORED_VECTOR_EXP_models_FULL_sparse_SOURCE bound hp sp hpModel hpPositive
  obtain ⟨two,stwo,nTwo,sTwo,twoModel,pairModel⟩:=election_AV_scalar_degree_ENTIRE_two_level
    bound level positive rooted width nativeX sourceX stockModels native source models domain
  have barModel:=election_AV_scalar_degree_ENTIRE_barPM bound rooted width _ two.snd _ stwo.snd hModel pairModel
  have exchangeModel:=election_AV_projection_ENTIRE_actual_VECTOR_MUL_models_FULL_sparse_SOURCE bound _ _ _ _ twoModel barModel
  have exchangePacket:ElectionAVSourcePolynomialDualModels bound
      (electionAVSourcePolynomialMul two.fst (electionAVPolynomialBlockBarPM rooted (electionAVSourcePolynomialExp hp) two.snd),electionAVSourcePolynomialZeroLike rooted)
      (electionRationalCycleMul bound stwo.fst (electionAVSourceBlockBarPM bound (electionRationalCycleExp0 bound sp) stwo.snd),[]):=
    ⟨exchangeModel,ops.zero.1⟩
  have twoPacket:ElectionAVSourcePolynomialDualModels bound (two.fst,electionAVSourcePolynomialZeroLike rooted) (stwo.fst,[]):=⟨twoModel,ops.zero.1⟩
  have mcDual:ElectionAVSourcePolynomialDualModels bound
      (electionAVSourcePolynomialExp hC,electionAVSourcePolynomialMul (electionAVSourcePolynomialExp hC) (nf.series .c).snd)
      (electionRationalCycleExp0 bound sC,electionRationalCycleMul bound (electionRationalCycleExp0 bound sC) (sf.series .c).snd):=
    ⟨mcModel,election_AV_projection_ENTIRE_actual_VECTOR_MUL_models_FULL_sparse_SOURCE bound _ _ _ _ mcModel (related.1 .c).2⟩
  have mdDual:ElectionAVSourcePolynomialDualModels bound
      (electionAVSourcePolynomialExp hD,electionAVSourcePolynomialMul (electionAVSourcePolynomialExp hD) (nf.series .d).snd)
      (electionRationalCycleExp0 bound sD,electionRationalCycleMul bound (electionRationalCycleExp0 bound sD) (sf.series .d).snd):=
    ⟨mdModel,election_AV_projection_ENTIRE_actual_VECTOR_MUL_models_FULL_sparse_SOURCE bound _ _ _ _ mdModel (related.1 .d).2⟩
  obtain ⟨ring,sring,nRing,sRing,ringModel⟩:=election_AV_scalar_degree_ENTIRE_ring bound level positive rooted width
    _ _ nf.promoted sf.promoted xdModel related.2.2.1 nativeX sourceX stockModels native source models domain
    _ _ ops.zero (bound/level) (Nat.le_refl _)
  have sourceRing:electionAVSourceBlockRingOuterRun bound level (sx,electionRationalCycleOne) sf.promoted sourceX source (bound/level) ([],[])=some sring:=sRing
  have output:=election_AV_block_ENTIRE_actual_L_plus_R_plus_M_minus_RM_ALL_five_outputs_model_BOTH_WORD_columns ops
    _ _ _ _ _ ring _ _ _ _ _ sring nf.series nf.primitive sf.series sf.primitive
    xdModel twoPacket exchangePacket mcDual mdDual ringModel related.1 related.2.1
  refine ⟨_,_,?_,?_,output⟩
  · simp only [electionAVPolynomialBlockLevel,nRead,nFields,nC,nD,nHP,nTwo,nRing,Bind.bind,Option.bind,Pure.pure]
  · simp only [electionAVSourceBlockLevel,sRead,sFields,sCdone,sDdone,sHP,sTwo,sourceRing,Bind.bind,Option.bind,Pure.pure]

attribute [local irreducible] electionAVPolynomialBlockLevel electionAVSourceBlockLevel

/-- Every descending prefix, all five outputs, BOTH degree columns
and exact keys, before joining the whole caller. -/
theorem election_AV_scalar_degree_ENTIRE_descending_ALL_terms (bound : Nat) (rooted : RationalPolynomial) (width : rooted.length=bound+1)
    (nativeX : List (Option RationalPolynomial)) (sourceX : List (Option ElectionRationalCycleTable))
    (stockModels : ElectionAVNetworkXStockModels bound nativeX sourceX)
    (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (source : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual)
    (models : ElectionAVNetworkStoredLevelsModels bound native source) (domain : ElectionAVNetworkLevelStoreDomain bound 0 native)
    (sourcePositive : ElectionAVNetworkStoredLevelsPositive source) :
    ∀ steps,steps≤bound→∃ out expected,electionAVPolynomialBlockLevelsRun bound rooted nativeX native steps=some out ∧
      electionAVSourceBlockLevelsRun bound sourceX source steps=some expected ∧
      ElectionAVBlockOutputModels (ElectionAVSourcePolynomialDualModels bound) out expected ∧
      ElectionAVBlockOutputDomain bound (bound-steps) out ∧ ElectionAVBlockOutputDomain bound (bound-steps) expected := by
  intro steps
  induction steps with
  | zero=>
    intro _
    have emptyDomain {Dual : Type} : ElectionAVBlockOutputDomain bound bound (fun _=>none (α:=ElectionAVBlockTermValues Dual)):=by
      intro key
      constructor
      · rintro ⟨result,impossible⟩;cases impossible
      · intro impossible;omega
    exact ⟨_,_,rfl,rfl,(fun _=>True.intro),emptyDomain,emptyDomain⟩
  | succ steps ih=>
    intro within
    obtain ⟨previous,sourcePrevious,nPrevious,sPrevious,previousModel,nDomain,sDomain⟩:=ih (by omega)
    obtain ⟨result,expected,nLevel,sLevel,levelModel⟩:=election_AV_scalar_degree_ENTIRE_level_ALL_five_terms
      bound (bound-steps) (by omega) (by omega) rooted width nativeX sourceX stockModels native source models domain sourcePositive
    refine ⟨_,_,?_,?_,election_AV_block_ENTIRE_descending_write_preserves_ALL_five_term_models
      previous sourcePrevious previousModel (bound-steps) result expected levelModel,?_,?_⟩
    · rw [electionAVPolynomialBlockLevelsRun,nPrevious,nLevel];rfl
    · rw [electionAVSourceBlockLevelsRun,sPrevious,sLevel];rfl
    · have updated:=election_AV_block_ENTIRE_descending_write_has_EXACT_updated_source_domain bound (bound-steps) (by omega) (by omega) previous nDomain result
      have subtract:bound-steps-1=bound-(steps+1):=by omega
      simpa only [subtract] using updated
    · have updated:=election_AV_block_ENTIRE_descending_write_has_EXACT_updated_source_domain bound (bound-steps) (by omega) (by omega) sourcePrevious sDomain expected
      have subtract:bound-steps-1=bound-(steps+1):=by omega
      simpa only [subtract] using updated

attribute [local irreducible] electionAVPolynomialBlockLevelsRun electionAVSourceBlockLevelsRun

/-- Independent sparse default caller: its own X, numerical stop,
NETWORK stores and all sparse block operations. -/
def electionAVScalarSourceDefaultBlockLevels (bound : Nat) (rooted : ElectionRationalCycleTable) :
    Option (ElectionAVBlockOutputStore ElectionAVSourceCycleDual) := do
  let (stock,network)←electionAVNetworkCycleLevels bound rooted none
  electionAVSourceBlockLevelsRun bound stock network bound

theorem election_AV_scalar_degree_ENTIRE_DEFAULT_complete_callers (bound : Nat) (rooted : RationalPolynomial)
    (source : ElectionRationalCycleTable) (model : RationalPolynomialModels bound rooted (electionAVCycleDegreeSeries source))
    (positive : ElectionRationalCycleMinimumDegree 1 source) :
    ∃ out expected,electionAVPolynomialDefaultBlockLevels rooted=some out ∧
      electionAVScalarSourceDefaultBlockLevels bound source=some expected ∧
      ElectionAVBlockOutputModels (ElectionAVSourcePolynomialDualModels bound) out expected ∧
      ElectionAVBlockOutputDomain bound 0 out ∧ ElectionAVBlockOutputDomain bound 0 expected := by
  obtain ⟨native,stored,nDone,sDone,xModels,models,sourcePositive,nDomain,sDomain⟩:=
    election_AV_network_outer_ENTIRE_actual_default_LEVELS_caller_succeeds_models_independent_source_ALL_seven_outputs bound rooted source model positive
  obtain ⟨out,expected,nRun,sRun,output,nOut,sOut⟩:=election_AV_scalar_degree_ENTIRE_descending_ALL_terms bound rooted model.1 _ _ xModels
    native stored models nDomain sourcePositive bound (Nat.le_refl _)
  have cutoff:rooted.length-1=bound:=by rw [model.1];omega
  refine ⟨out,expected,?_,?_,output,?_,?_⟩
  · rw [electionAVPolynomialDefaultBlockLevels,nDone]
    dsimp only [Bind.bind,Option.bind]
    rw [cutoff]
    exact nRun
  · rw [electionAVScalarSourceDefaultBlockLevels,sDone]
    exact sRun
  · simpa only [Nat.sub_self] using nOut
  · simpa only [Nat.sub_self] using sOut


theorem election_AV_scalar_degree_ENTIRE_embedded_dual_getters (bound : Nat) (native : ElectionAVSourcePolynomialDual)
    (source : ElectionAVSourceCycleDual) (model : ElectionAVSourcePolynomialDualModels bound native source) :
    ∀ pointed n,n≤bound→electionAVMixedRead (electionAVSourceDualColumn pointed (electionAVRationalDual native)) n=
      .inr (electionAVCycleDegreeSeries (electionAVSourceDualColumn pointed source) n) := by
  intro pointed n within
  cases pointed with
  | false=>exact (election_AV_numeric_dispatch_ENTIRE_read native.fst n).trans (congrArg Sum.inr (model.1.2 n within))
  | true=>exact (election_AV_numeric_dispatch_ENTIRE_read native.snd n).trans (congrArg Sum.inr (model.2.2 n within))

theorem election_AV_scalar_degree_ENTIRE_embedded_ALL_five_term_getters (bound : Nat)
    (native : ElectionAVBlockTermValues ElectionAVSourcePolynomialDual) (source : ElectionAVBlockTermValues ElectionAVSourceCycleDual)
    (models : ElectionAVBlockTermsModels (ElectionAVSourcePolynomialDualModels bound) native source) :
    ElectionAVBlockTermsModels (fun a b=>∀ pointed n,n≤bound→
      electionAVMixedRead (electionAVSourceDualColumn pointed a) n=.inr (electionAVCycleDegreeSeries (electionAVSourceDualColumn pointed b) n))
      (electionAVRationalBlockTerms native) source :=
  ⟨election_AV_scalar_degree_ENTIRE_embedded_dual_getters bound _ _ models.1,
   election_AV_scalar_degree_ENTIRE_embedded_dual_getters bound _ _ models.2.1,
   election_AV_scalar_degree_ENTIRE_embedded_dual_getters bound _ _ models.2.2.1,
   election_AV_scalar_degree_ENTIRE_embedded_dual_getters bound _ _ models.2.2.2.1,
   election_AV_scalar_degree_ENTIRE_embedded_dual_getters bound _ _ models.2.2.2.2⟩

theorem election_AV_scalar_degree_ENTIRE_output_store_ALL_five_getters (bound : Nat)
    (native : ElectionAVBlockOutputStore ElectionAVSourcePolynomialDual) (source : ElectionAVBlockOutputStore ElectionAVSourceCycleDual)
    (models : ElectionAVBlockOutputModels (ElectionAVSourcePolynomialDualModels bound) native source) :
    ElectionAVBlockOutputModels (fun a b=>∀ pointed n,n≤bound→
      electionAVMixedRead (electionAVSourceDualColumn pointed a) n=.inr (electionAVCycleDegreeSeries (electionAVSourceDualColumn pointed b) n))
      (electionAVRationalBlockStore native) source := by
  intro level
  have related:=models level
  unfold electionAVRationalBlockStore
  cases n:native level <;> cases s:source level
  · exact True.intro
  · simp only [n,s] at related
  · simp only [n,s] at related
  · simp only [n,s] at related
    exact election_AV_scalar_degree_ENTIRE_embedded_ALL_five_term_getters bound _ _ related

theorem election_AV_scalar_degree_ENTIRE_OUT_PRIME_degree_getters_and_absences (bound : Nat)
    (native : ElectionAVBlockOutputStore ElectionAVSourcePolynomialDual) (source : ElectionAVBlockOutputStore ElectionAVSourceCycleDual)
    (models : ElectionAVBlockOutputModels (ElectionAVSourcePolynomialDualModels bound) native source) :
    ∀ pointed level n,n≤bound→
      (electionAVBlockOutputColumn pointed (electionAVRationalBlockStore native) level).map (fun a=>electionAVMixedRead a n)=
      (electionAVBlockOutputColumn pointed source level).map (fun b=>.inr (electionAVCycleDegreeSeries b n)) := by
  intro pointed level n within
  have related:=models level
  unfold electionAVBlockOutputColumn electionAVRationalBlockStore
  cases a:native level <;> cases b:source level
  · rfl
  · simp only [a,b] at related
  · simp only [a,b] at related
  · simp only [a,b] at related
    have total:=election_AV_scalar_degree_ENTIRE_embedded_dual_getters bound _ _ related.2.2.2.2 pointed n within
    cases pointed <;> exact congrArg some total

/-- Actual default raw caller through BOTH returned dictionaries:
all five terms preserve EVERY scalar degree coefficient at EVERY
cutoff. Sparse data are computed independently from the actual input. -/
theorem election_AV_scalar_degree_ENTIRE_actual_DEFAULT_raw_BLOCK_ALL_five_terms_OUT_PRIME_coefficients
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) (rooted : RationalPolynomial)
    (source : ElectionRationalCycleTable) (model : RationalPolynomialModels bound rooted (electionAVCycleDegreeSeries source))
    (positive : ElectionRationalCycleMinimumDegree 1 source) :
    ∃ out expected,electionAVLiteralMixedDefaultBlockLevels env (electionAVRationalArray rooted)=some (electionAVRationalBlockStore out) ∧
      electionAVScalarSourceDefaultBlockLevels bound source=some expected ∧
      ElectionAVBlockOutputDomain bound 0 out ∧ ElectionAVBlockOutputDomain bound 0 expected ∧
      ElectionAVBlockOutputModels (fun a b=>∀ pointed n,n≤bound→electionAVMixedRead (electionAVSourceDualColumn pointed a) n=
        .inr (electionAVCycleDegreeSeries (electionAVSourceDualColumn pointed b) n)) (electionAVRationalBlockStore out) expected ∧
      electionAVLiteralMixedDefaultBlockReturnedColumns env (electionAVRationalArray rooted)=some
        (fun level=>(electionAVBlockOutputColumn false out level).map electionAVRationalArray,
         fun level=>(electionAVBlockOutputColumn true out level).map electionAVRationalArray) ∧
      ∀ pointed level n,n≤bound→
        (electionAVBlockOutputColumn pointed (electionAVRationalBlockStore out) level).map (fun a=>electionAVMixedRead a n)=
        (electionAVBlockOutputColumn pointed expected level).map (fun b=>.inr (electionAVCycleDegreeSeries b n)) := by
  obtain ⟨out,expected,nDone,sDone,models,nDomain,sDomain⟩:=election_AV_scalar_degree_ENTIRE_DEFAULT_complete_callers bound rooted source model positive
  have nonempty:rooted≠[]:=by
    intro empty
    have width:=model.1
    rw [empty,List.length_nil] at width
    omega
  refine ⟨out,expected,?_,sDone,nDomain,sDomain,election_AV_scalar_degree_ENTIRE_output_store_ALL_five_getters bound out expected models,?_,
    election_AV_scalar_degree_ENTIRE_OUT_PRIME_degree_getters_and_absences bound out expected models⟩
  · rw [election_AV_numeric_dispatch_ENTIRE_actual_DEFAULT_WHOLE_raw_BLOCK env rooted nonempty,nDone]
    rfl
  · rw [election_AV_numeric_dispatch_ENTIRE_actual_DEFAULT_WHOLE_raw_BLOCK_OUT_and_PRIME env rooted nonempty,nDone]
    rfl

/-- Genuine original rooted SOURCE input. There is no grammar,
network-stock model, higher count, sparse block result or successful
native result premise. Final unrestricted original BLOCK count
identification remains a separate obligation. -/
theorem election_AV_scalar_degree_ENTIRE_genuine_original_rooted_SOURCE_TO_actual_WHOLE_raw_BLOCK_ALL_five_getters_AND_OUT_PRIME
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) :
    let source:=electionBlockTreeActualRootedArticulationSource bound
    let rooted:=electionAVCycleDegreeVector bound source
    ∃ out expected,electionAVLiteralMixedDefaultBlockLevels env (electionAVRationalArray rooted)=some (electionAVRationalBlockStore out) ∧
      electionAVScalarSourceDefaultBlockLevels bound source=some expected ∧
      ElectionAVBlockOutputDomain bound 0 out ∧ ElectionAVBlockOutputDomain bound 0 expected ∧
      ElectionAVBlockOutputModels (fun a b=>∀ pointed n,n≤bound→electionAVMixedRead (electionAVSourceDualColumn pointed a) n=
        .inr (electionAVCycleDegreeSeries (electionAVSourceDualColumn pointed b) n)) (electionAVRationalBlockStore out) expected ∧
      electionAVLiteralMixedDefaultBlockReturnedColumns env (electionAVRationalArray rooted)=some
        (fun level=>(electionAVBlockOutputColumn false out level).map electionAVRationalArray,
         fun level=>(electionAVBlockOutputColumn true out level).map electionAVRationalArray) ∧
      ∀ pointed level n,n≤bound→
        (electionAVBlockOutputColumn pointed (electionAVRationalBlockStore out) level).map (fun a=>electionAVMixedRead a n)=
        (electionAVBlockOutputColumn pointed expected level).map (fun b=>.inr (electionAVCycleDegreeSeries b n)) :=
  election_AV_scalar_degree_ENTIRE_actual_DEFAULT_raw_BLOCK_ALL_five_terms_OUT_PRIME_coefficients env bound _ _
    (election_AV_projection_ENTIRE_original_sparse_SOURCE_vector_ALL_degrees bound _)
    (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound)

end


section

/-- The fields are independently counted original graph stocks.
Only execution metadata is copied; block arithmetic never reads it. -/
noncomputable def electionAVOriginalGraphPortFields (bound level iterations : Nat) (stable : Bool) :
    ElectionAVNetworkInnerRunResult ElectionAVSourceCycleDual :=
  {series:=electionAVNetworkGenuineAdamsSeries bound level,
    primitive:=fun q=>electionAVNetworkAdamsDualSource bound level ((electionAVNetworkGenuineDerived bound).primitive q),
    promoted:=fun q=>electionAVNetworkAdamsDualSource bound level ((electionAVNetworkGenuineDerived bound).promoted q),iterations,stable}

/-- Exact retained keys and timing metadata of the actual network,
with all mathematical fields replaced by their original counted stocks. -/
noncomputable def electionAVOriginalGraphPortStore (bound : Nat) (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) :
    ElectionAVNetworkLevelStore ElectionAVSourceCycleDual :=
  fun level=>(native level).map (fun result=>electionAVOriginalGraphPortFields bound level result.iterations result.stable)

theorem election_AV_original_graph_ports_ENTIRE_actual_NETWORK_count_meanings_DERIVE_ALL_source_fields
    (bound : Nat) (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual)
    (counts : ElectionAVNetworkStoredOriginalGraphCounts bound native) :
    ElectionAVNetworkStoredLevelsModels bound native (electionAVOriginalGraphPortStore bound native) := by
  intro level
  unfold electionAVOriginalGraphPortStore
  cases found:native level with
  | none=>exact True.intro
  | some result=>
    have meaning:=counts level result found
    refine ⟨?_,meaning.2.2.1,?_,rfl,rfl⟩
    · intro q
      change ElectionAVSourcePolynomialDualModels bound (result.series q) (electionAVNetworkGenuineAdamsSeries bound level q)
      rw [meaning.2.1]
      exact ⟨election_AV_projection_ENTIRE_original_sparse_SOURCE_vector_ALL_degrees bound _,
        election_AV_projection_ENTIRE_original_sparse_SOURCE_vector_ALL_degrees bound _⟩
    · intro q
      change ElectionAVSourcePolynomialDualModels bound (result.promoted q)
        (electionAVNetworkAdamsDualSource bound level ((electionAVNetworkGenuineDerived bound).promoted q))
      rw [election_AV_network_genuine_ENTIRE_actual_snapshot_A_IS_protected_original_WHOLE_A_SOURCE]
      exact meaning.2.2.2 q

theorem election_AV_original_graph_ports_ENTIRE_actual_retained_domain_and_positive_EXP_inputs_DERIVED
    (bound : Nat) (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 native) :
    ElectionAVNetworkLevelStoreDomain bound 0 (electionAVOriginalGraphPortStore bound native) ∧
      ElectionAVNetworkStoredLevelsPositive (electionAVOriginalGraphPortStore bound native) := by
  have same:∀ key,(∃ result,electionAVOriginalGraphPortStore bound native key=some result)↔(∃ result,native key=some result):=by
    intro key
    unfold electionAVOriginalGraphPortStore
    cases found:native key with
    | none=>constructor <;> rintro ⟨result,impossible⟩ <;> cases impossible
    | some result=>exact ⟨fun _=>⟨result,rfl⟩,fun _=>⟨_,rfl⟩⟩
  refine ⟨fun key=>(same key).trans (domain key),?_⟩
  intro level result present q
  have limits:=(domain level).mp ((same level).mp ⟨result,present⟩)
  unfold electionAVOriginalGraphPortStore at present
  cases found:native level with
  | none=>rw [found] at present;cases present
  | some actual=>
    rw [found] at present
    cases present
    exact election_AV_network_genuine_ENTIRE_ALL_positive_Adams_S_stocks_have_positive_degree bound level limits.1 q

/-- ALL block operands and returned terms are now joined to original
NETWORK graph stocks, not just to an uncounted sparse loop result. -/
theorem election_AV_original_graph_ports_ENTIRE_actual_genuine_rooted_NETWORK_TO_WHOLE_raw_BLOCK_ALL_five_original_PORT_degree_getters
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) :
    let source:=electionBlockTreeActualRootedArticulationSource bound
    let rooted:=electionAVCycleDegreeVector bound source
    ∃ native out expected,
      electionAVNetworkPolynomialLevels rooted none=some (electionAVNetworkPolynomialXStock rooted none,native) ∧
      ElectionAVNetworkStoredOriginalGraphCounts bound native ∧
      electionAVLiteralMixedDefaultBlockLevels env (electionAVRationalArray rooted)=some (electionAVRationalBlockStore out) ∧
      electionAVSourceBlockLevelsRun bound (electionAVNetworkCycleXStock bound source none) (electionAVOriginalGraphPortStore bound native) bound=some expected ∧
      ElectionAVBlockOutputDomain bound 0 out ∧ ElectionAVBlockOutputDomain bound 0 expected ∧
      ElectionAVBlockOutputModels (fun a b=>∀ pointed n,n≤bound→electionAVMixedRead (electionAVSourceDualColumn pointed a) n=
        .inr (electionAVCycleDegreeSeries (electionAVSourceDualColumn pointed b) n)) (electionAVRationalBlockStore out) expected ∧
      electionAVLiteralMixedDefaultBlockReturnedColumns env (electionAVRationalArray rooted)=some
        (fun level=>(electionAVBlockOutputColumn false out level).map electionAVRationalArray,
         fun level=>(electionAVBlockOutputColumn true out level).map electionAVRationalArray) ∧
      ∀ pointed level n,n≤bound→
        (electionAVBlockOutputColumn pointed (electionAVRationalBlockStore out) level).map (fun a=>electionAVMixedRead a n)=
        (electionAVBlockOutputColumn pointed expected level).map (fun b=>.inr (electionAVCycleDegreeSeries b n)) := by
  dsimp only
  let source:=electionBlockTreeActualRootedArticulationSource bound
  let rooted:=electionAVCycleDegreeVector bound source
  have model:=election_AV_projection_ENTIRE_original_sparse_SOURCE_vector_ALL_degrees bound source
  have positive:=election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound
  have nonempty:rooted≠[]:=by
    intro empty
    have width:rooted.length=bound+1:=model.1
    rw [empty,List.length_nil] at width
    omega
  obtain ⟨native,nDone,nDomain,counts⟩:=election_AV_network_genuine_ENTIRE_original_rooted_SOURCE_VECTOR_actual_NETWORK_LEVELS_computes_original_graph_counts bound
  have xModels:=election_AV_network_outer_ENTIRE_actual_default_X_stock_models_FULL_source_Adams_stock bound rooted source model positive
  have sourceModels:=election_AV_original_graph_ports_ENTIRE_actual_NETWORK_count_meanings_DERIVE_ALL_source_fields bound native counts
  have sourceDomain:=election_AV_original_graph_ports_ENTIRE_actual_retained_domain_and_positive_EXP_inputs_DERIVED bound native nDomain
  obtain ⟨out,expected,nRun,sRun,output,nOut,sOut⟩:=election_AV_scalar_degree_ENTIRE_descending_ALL_terms bound rooted model.1 _ _ xModels
    native (electionAVOriginalGraphPortStore bound native) sourceModels nDomain sourceDomain.2 bound (Nat.le_refl _)
  have cutoff:rooted.length-1=bound:=by rw [model.1];omega
  have nativeDone:electionAVPolynomialDefaultBlockLevels rooted=some out:=by
    rw [electionAVPolynomialDefaultBlockLevels,nDone]
    dsimp only [Bind.bind,Option.bind]
    rw [cutoff]
    exact nRun
  refine ⟨native,out,expected,nDone,counts,?_,sRun,?_,?_,
    election_AV_scalar_degree_ENTIRE_output_store_ALL_five_getters bound out expected output,?_,
    election_AV_scalar_degree_ENTIRE_OUT_PRIME_degree_getters_and_absences bound out expected output⟩
  · rw [election_AV_numeric_dispatch_ENTIRE_actual_DEFAULT_WHOLE_raw_BLOCK env rooted nonempty,nativeDone]
    rfl
  · simpa only [Nat.sub_self] using nOut
  · simpa only [Nat.sub_self] using sOut
  · rw [election_AV_numeric_dispatch_ENTIRE_actual_DEFAULT_WHOLE_raw_BLOCK_OUT_and_PRIME env rooted nonempty,nativeDone]
    rfl


/-- Articulation substitution followed by Adams, with every original
cycle word retained. This is the unrestricted scalar branch's map. -/
def electionAVUnrestrictedRootedLevelSource (bound level : Nat) (raw : ElectionRationalCycleTable) : ElectionRationalCycleTable :=
  electionRationalCycleAdams bound (electionRationalCycleCompose bound raw
    (electionBlockTreeActualRootedArticulationSource bound)) level

theorem election_AV_unrestricted_rooted_ENTIRE_preserves_WORD_equality (bound level : Nat)
    (first last : ElectionRationalCycleTable) (same : ElectionAVNetworkWordSame first last) :
    ElectionAVNetworkWordSame (electionAVUnrestrictedRootedLevelSource bound level first)
      (electionAVUnrestrictedRootedLevelSource bound level last) := by
  intro observe
  simp only [electionAVUnrestrictedRootedLevelSource,election_rational_cycle_ENTIRE_Adams_observation,
    election_rational_cycle_ENTIRE_compose_observation]
  exact same _

theorem election_AV_unrestricted_rooted_ENTIRE_zero (bound level : Nat) :
    ElectionAVNetworkWordSame (electionAVUnrestrictedRootedLevelSource bound level []) [] := by intro observe;rfl

theorem election_AV_unrestricted_rooted_ENTIRE_one (bound level : Nat) :
    ElectionAVNetworkWordSame (electionAVUnrestrictedRootedLevelSource bound level electionRationalCycleOne) electionRationalCycleOne := by
  intro observe
  rw [electionAVUnrestrictedRootedLevelSource,election_rational_cycle_ENTIRE_Adams_observation,
    election_rational_cycle_ENTIRE_compose_one_observation]
  change 1*(if 0*level≤bound then observe [] else 0)+0=1*observe []+0
  rw [Nat.zero_mul,ite_eq_left (Nat.zero_le bound)]

theorem election_AV_unrestricted_rooted_ENTIRE_add (bound level : Nat) (positive : 0<level) (tables : List ElectionRationalCycleTable) :
    ElectionAVNetworkWordSame (electionAVUnrestrictedRootedLevelSource bound level (electionRationalCycleAdd bound tables))
      (electionRationalCycleAdd bound (tables.map (electionAVUnrestrictedRootedLevelSource bound level))) := by
  let composed:=tables.map (fun table=>electionRationalCycleCompose bound table (electionBlockTreeActualRootedArticulationSource bound))
  intro observe
  rw [electionAVUnrestrictedRootedLevelSource,election_rational_cycle_ENTIRE_Adams_observation]
  have first:=election_ring_rooted_trace_ENTIRE_actual_ARTICULATION_COMPOSE_ADD_IS_complete_ADD_of_COMPOSE_sources bound tables
    (fun word=>if word.sum*level≤bound then observe (electionPowerSumAdamsKey level word) else 0)
  refine first.trans ?_
  rw [←election_rational_cycle_ENTIRE_Adams_observation]
  have mapped:tables.map (electionAVUnrestrictedRootedLevelSource bound level)=
      composed.map (fun table=>electionRationalCycleAdams bound table level):=by
    simp only [composed,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro table _
    rfl
  rw [mapped]
  exact election_AV_network_genuine_ENTIRE_Adams_ADD_complete_observation bound level positive composed observe

theorem election_AV_unrestricted_rooted_ENTIRE_scale (bound level : Nat) (positive : 0<level)
    (table : ElectionRationalCycleTable) (scalar : Rat) :
    ElectionAVNetworkWordSame (electionAVUnrestrictedRootedLevelSource bound level (electionRationalCycleScale bound table scalar))
      (electionRationalCycleScale bound (electionAVUnrestrictedRootedLevelSource bound level table) scalar) := by
  let inner:=electionBlockTreeActualRootedArticulationSource bound
  let composed:=electionRationalCycleCompose bound table inner
  have composeScale:ElectionAVNetworkWordSame (electionRationalCycleCompose bound (electionRationalCycleScale bound table scalar) inner)
      (electionRationalCycleScale bound composed scalar):=by
    intro observe
    exact (election_rational_cycle_ENTIRE_compose_scale_observation bound table inner
      (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound) scalar observe).trans
      (election_rational_cycle_ENTIRE_scale_bounded_observation bound composed (election_rational_cycle_ENTIRE_compose_bounded _ _ _) scalar observe).symm
  intro observe
  rw [electionAVUnrestrictedRootedLevelSource,election_rational_cycle_ENTIRE_Adams_observation]
  refine (composeScale _).trans ?_
  refine (election_rational_cycle_ENTIRE_Adams_observation bound (electionRationalCycleScale bound composed scalar) level observe).symm.trans ?_
  exact election_AV_network_genuine_ENTIRE_Adams_SCALE_complete_observation bound level positive composed scalar observe

theorem election_AV_unrestricted_rooted_ENTIRE_mul (bound level : Nat) (positive : 0<level)
    (first last : ElectionRationalCycleTable) :
    ElectionAVNetworkWordSame (electionAVUnrestrictedRootedLevelSource bound level (electionRationalCycleMul bound first last))
      (electionRationalCycleMul bound (electionAVUnrestrictedRootedLevelSource bound level first)
        (electionAVUnrestrictedRootedLevelSource bound level last)) := by
  let inner:=electionBlockTreeActualRootedArticulationSource bound
  let a:=electionRationalCycleCompose bound first inner
  let b:=electionRationalCycleCompose bound last inner
  have composed:=election_rational_cycle_ENTIRE_compose_Cauchy_product_observation bound first last inner
    (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound)
  intro observe
  rw [electionAVUnrestrictedRootedLevelSource,election_rational_cycle_ENTIRE_Adams_observation]
  refine (composed _).trans ?_
  refine (election_rational_cycle_ENTIRE_Adams_observation bound (electionRationalCycleMul bound a b) level observe).symm.trans ?_
  exact election_rational_cycle_ENTIRE_Adams_Cauchy_product_observation bound a b level positive observe

def ElectionAVUnrestrictedRootedDualModels (bound level : Nat) (actual raw : ElectionAVSourceCycleDual) : Prop :=
  ElectionAVNetworkWordSame actual.fst (electionAVUnrestrictedRootedLevelSource bound level raw.fst) ∧
    ElectionAVNetworkWordSame actual.snd (electionAVUnrestrictedRootedLevelSource bound level raw.snd)

theorem election_AV_unrestricted_rooted_ENTIRE_ALL_dual_operations
    (bound level : Nat) (positive : 0<level) :
    ElectionAVNetworkDualOpsModels (electionAVNetworkCycleDualOps bound) (electionAVNetworkCycleDualOps bound)
      (ElectionAVUnrestrictedRootedDualModels bound level) := by
  have zero:=election_AV_unrestricted_rooted_ENTIRE_zero bound level
  have one:=election_AV_unrestricted_rooted_ENTIRE_one bound level
  refine ⟨⟨fun o=>(zero o).symm,fun o=>(zero o).symm⟩,⟨fun o=>(one o).symm,fun o=>(zero o).symm⟩,?_,?_,?_⟩
  · intro a b xs ys first related
    have rows (pointed : Bool) : ElectionAVNetworkRelatedLists ElectionAVNetworkWordSame
        (xs.map (electionAVSourceDualColumn pointed))
        (ys.map (fun raw=>electionAVUnrestrictedRootedLevelSource bound level (electionAVSourceDualColumn pointed raw))) := by
      induction related with
      | nil=>exact .nil
      | cons head rest ih=>cases pointed <;> exact .cons (by first | exact head.1 | exact head.2) ih
    constructor
    · have added:=election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations bound _ _ (.cons first.1 (rows false))
      intro observe
      exact (added observe).trans (by
        simpa only [List.map_cons,List.map_map,Function.comp_def,electionAVSourceDualColumn,electionAVNetworkCycleDualOps,electionAVSourceCycleDualAdd] using
          (election_AV_unrestricted_rooted_ENTIRE_add bound level positive (b.fst::ys.map Prod.fst) observe).symm)
    · have added:=election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations bound _ _ (.cons first.2 (rows true))
      intro observe
      exact (added observe).trans (by
        simpa only [List.map_cons,List.map_map,Function.comp_def,electionAVSourceDualColumn,electionAVNetworkCycleDualOps,electionAVSourceCycleDualAdd] using
          (election_AV_unrestricted_rooted_ENTIRE_add bound level positive (b.snd::ys.map Prod.snd) observe).symm)
  · intro a b same scalar
    constructor
    · intro observe
      exact (election_AV_word_identification_ENTIRE_SCALE_preserves_ALL_WORD_observations bound _ _ same.1 scalar observe).trans
        (election_AV_unrestricted_rooted_ENTIRE_scale bound level positive b.fst scalar observe).symm
    · intro observe
      exact (election_AV_word_identification_ENTIRE_SCALE_preserves_ALL_WORD_observations bound _ _ same.2 scalar observe).trans
        (election_AV_unrestricted_rooted_ENTIRE_scale bound level positive b.snd scalar observe).symm
  · intro a b c d first second
    constructor
    · intro observe
      exact (election_AV_word_identification_ENTIRE_MUL_preserves_ALL_WORD_observations bound _ _ _ _ first.1 second.1 observe).trans
        (election_AV_unrestricted_rooted_ENTIRE_mul bound level positive c.fst d.fst observe).symm
    · have firstTerm:=election_AV_word_identification_ENTIRE_MUL_preserves_ALL_WORD_observations bound _ _ _ _ first.2 second.1
      have secondTerm:=election_AV_word_identification_ENTIRE_MUL_preserves_ALL_WORD_observations bound _ _ _ _ first.1 second.2
      have actualSum:=election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations bound _ _ (.cons firstTerm (.cons secondTerm .nil))
      have transformSum:=election_AV_unrestricted_rooted_ENTIRE_add bound level positive
        [electionRationalCycleMul bound c.snd d.fst,electionRationalCycleMul bound c.fst d.snd]
      have transformTerms:=election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations bound _ _
        (.cons (election_AV_unrestricted_rooted_ENTIRE_mul bound level positive c.snd d.fst)
          (.cons (election_AV_unrestricted_rooted_ENTIRE_mul bound level positive c.fst d.snd) .nil))
      intro observe
      exact (actualSum observe).trans ((transformSum observe).trans (transformTerms observe)).symm



attribute [local irreducible] electionBlockTreeActualRootedArticulationSource

theorem election_AV_unrestricted_rooted_ENTIRE_boundary (bound period level : Nat) (positive : 0<level)
    (periodPositive : 0<period) (within : period≤bound) :
    ElectionAVNetworkWordSame (electionAVUnrestrictedRootedLevelSource bound level (electionRMTRingRawBoundaryMonomial period 1))
      (electionRationalCycleAdams bound (electionBlockTreeActualRootedArticulationSource bound) (period*level)) := by
  have atom:=election_ring_rooted_trace_ENTIRE_actual_boundary_vertex_ARTICULATION_COMPOSE_IS_genuine_X_Adams bound period periodPositive within
  intro observe
  have composed:=election_rational_cycle_ENTIRE_Adams_composition_observation bound
    (electionBlockTreeActualRootedArticulationSource bound) period level positive observe
  rw [election_rational_cycle_ENTIRE_Adams_observation] at composed
  rw [electionAVUnrestrictedRootedLevelSource,election_rational_cycle_ENTIRE_Adams_observation]
  exact (atom (fun word=>if word.sum*level≤bound then observe (electionPowerSumAdamsKey level word) else 0)).trans composed

theorem election_AV_unrestricted_rooted_ENTIRE_two_boundary_outside_IS_zero (bound level : Nat) (outside : ¬2*level≤bound) :
    ElectionAVNetworkWordSame [] (electionAVUnrestrictedRootedLevelSource bound level (electionRMTRingRawBoundaryMonomial 2 1)) := by
  have degree:ElectionRationalCycleMinimumDegree 2 (electionRMTRingRawBoundaryMonomial 2 1):=by
    intro entry member
    have same:=List.mem_singleton.mp member
    subst entry
    simp only [List.replicate_succ,List.replicate_zero,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega
  have composed:=election_rational_cycle_ENTIRE_compose_minimum_degree bound 2 (electionRMTRingRawBoundaryMonomial 2 1)
    (electionBlockTreeActualRootedArticulationSource bound) degree
    (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound)
  have lower:ElectionRationalCycleMinimumDegree (level*2) (electionAVUnrestrictedRootedLevelSource bound level (electionRMTRingRawBoundaryMonomial 2 1)):=by
    intro entry member
    obtain ⟨original,present,same⟩:=List.mem_map.mp (List.mem_filter.mp member).1
    subst entry
    rw [election_power_sum_adams_ENTIRE_key_weight]
    exact (Nat.mul_comm level 2) ▸ Nat.mul_le_mul_right level (composed original (List.mem_filter.mp present).1)
  intro observe
  exact (election_rational_cycle_ENTIRE_minimum_above_cutoff_observation bound (level*2) _
    (election_rational_cycle_ENTIRE_clean_bounded _ _) lower (by omega) observe).symm

theorem election_AV_unrestricted_rooted_ENTIRE_default_source_X_lookup (bound level : Nat) (positive : 0<level) (within : level≤bound) :
    ((electionAVNetworkCycleXStock bound (electionBlockTreeActualRootedArticulationSource bound) none)[level]?).join=
      some (electionRationalCycleAdams bound (electionBlockTreeActualRootedArticulationSource bound) level) := by
  cases level with
  | zero=>omega
  | succ d=>simp [electionAVNetworkCycleXStock,show d<bound from by omega]

/-- The selected and unselected X[2*d] branches retain the genuine
unrestricted two-cycle boundary in every complete source-level call. -/
theorem election_AV_unrestricted_rooted_ENTIRE_actual_TWO_level_boundary (bound level : Nat) (positive : 0<level)
    (store : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual) (domain : ElectionAVNetworkLevelStoreDomain bound 0 store)
    (two : ElectionRationalCycleTable×ElectionRationalCycleTable)
    (done : electionAVSourceBlockTwoLevel bound level (electionAVNetworkCycleXStock bound (electionBlockTreeActualRootedArticulationSource bound) none) store=some two) :
    ElectionAVNetworkWordSame two.fst (electionAVUnrestrictedRootedLevelSource bound level (electionRMTRingRawBoundaryMonomial 2 1)) := by
  by_cases within:2*level≤bound
  · obtain ⟨fields,read⟩:=(domain (2*level)).mpr ⟨by omega,within⟩
    have xRead:=election_AV_unrestricted_rooted_ENTIRE_default_source_X_lookup bound (2*level) (by omega) within
    rw [electionAVSourceBlockTwoLevel,ite_eq_left within,xRead,read] at done
    rw [←Option.some.inj done]
    exact fun observe=>(election_AV_unrestricted_rooted_ENTIRE_boundary bound 2 level positive (by omega) (by omega) observe).symm
  · rw [electionAVSourceBlockTwoLevel,ite_eq_right within] at done
    rw [←Option.some.inj done]
    exact election_AV_unrestricted_rooted_ENTIRE_two_boundary_outside_IS_zero bound level within

/-- BOTH unrestricted link columns of the SAME complete source
result are the articulation/Adams transforms of the count-proved
original two-pole link BODY. No network grammar is a premise. -/
theorem election_AV_unrestricted_rooted_ENTIRE_actual_COMPLETE_source_LINK_BOTH_original_BODY_columns
    (bound level : Nat) (positive : 0<level) (within : level≤bound)
    (store : ElectionAVNetworkLevelStore ElectionAVSourceCycleDual) (domain : ElectionAVNetworkLevelStoreDomain bound 0 store)
    (result : ElectionAVBlockTermValues ElectionAVSourceCycleDual)
    (done : electionAVSourceBlockLevel bound level (electionAVNetworkCycleXStock bound (electionBlockTreeActualRootedArticulationSource bound) none) store=some result) :
    ElectionAVUnrestrictedRootedDualModels bound level result.link (electionLOriginalLiteralBareLinkBodyDual bound) := by
  obtain ⟨fields,read⟩:=(domain level).mpr ⟨positive,within⟩
  have xRead:=election_AV_unrestricted_rooted_ENTIRE_default_source_X_lookup bound level positive within
  obtain ⟨hc,hd,hp,two,ring,_,_,_,twoRun,_,literal⟩:=
    election_block_source_ENTIRE_successful_COMPLETE_level_HAS_all_actual_schedule_witnesses_and_literal_FIVE_outputs bound level _ store _ fields xRead read result done
  have xModel:ElectionAVNetworkWordSame
      (electionRationalCycleAdams bound (electionBlockTreeActualRootedArticulationSource bound) level)
      (electionAVUnrestrictedRootedLevelSource bound level (electionRMTRingRawBoundaryMonomial 1 1)):=by
    intro observe
    simpa only [Nat.one_mul] using (election_AV_unrestricted_rooted_ENTIRE_boundary bound 1 level positive (by omega) (by omega) observe).symm
  have xd:ElectionAVUnrestrictedRootedDualModels bound level
      (electionRationalCycleAdams bound (electionBlockTreeActualRootedArticulationSource bound) level,electionRationalCycleOne)
      (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne):=
    ⟨xModel,fun observe=>(election_AV_unrestricted_rooted_ENTIRE_one bound level observe).symm⟩
  have twoModel:ElectionAVUnrestrictedRootedDualModels bound level (two.fst,[]) (electionRMTRingRawBoundaryMonomial 2 1,[]):=
    ⟨election_AV_unrestricted_rooted_ENTIRE_actual_TWO_level_boundary bound level positive store domain two twoRun,
      fun observe=>(election_AV_unrestricted_rooted_ENTIRE_zero bound level observe).symm⟩
  have ops:=election_AV_unrestricted_rooted_ENTIRE_ALL_dual_operations bound level positive
  rw [literal]
  exact ops.scale _ _ (ops.add _ _ _ _ (ops.mul _ _ _ _ xd xd) (.cons twoModel .nil)) (mkRat 1 2)

/-- Whole actual scalar default caller; the link component now has
the original count-proved link BODY source in BOTH columns, at EVERY
retained level and EVERY containing cutoff. Other block terms keep
their genuine original NETWORK-port meaning from the preceding join. -/
theorem election_AV_unrestricted_rooted_ENTIRE_genuine_original_input_WHOLE_raw_BLOCK_LINK_getters_original_BODY_ARTICULATION_ADAMS
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) :
    let source:=electionBlockTreeActualRootedArticulationSource bound
    let rooted:=electionAVCycleDegreeVector bound source
    ∃ out,electionAVLiteralMixedDefaultBlockLevels env (electionAVRationalArray rooted)=some (electionAVRationalBlockStore out) ∧
      ElectionAVBlockOutputDomain bound 0 out ∧
      ∀ level result,out level=some result→∃ _positive : 0<level,∀ pointed n,n≤bound→
        electionAVMixedRead (electionAVSourceDualColumn pointed (electionAVRationalDual result.link)) n=
          .inr (electionAVCycleDegreeSeries (electionAVUnrestrictedRootedLevelSource bound level
            (electionAVSourceDualColumn pointed (electionLOriginalLiteralBareLinkBodyDual bound))) n) := by
  dsimp only
  obtain ⟨native,out,expected,nDone,counts,rawDone,sRun,nOut,sOut,models,columns,getters⟩:=
    election_AV_original_graph_ports_ENTIRE_actual_genuine_rooted_NETWORK_TO_WHOLE_raw_BLOCK_ALL_five_original_PORT_degree_getters env bound
  have nDomain:ElectionAVNetworkLevelStoreDomain bound 0 native:=by
    obtain ⟨counted,done,domain,_⟩:=election_AV_network_genuine_ENTIRE_original_rooted_SOURCE_VECTOR_actual_NETWORK_LEVELS_computes_original_graph_counts bound
    have same:native=counted:=congrArg Prod.snd (Option.some.inj (nDone.symm.trans done))
    exact same.symm ▸ domain
  have sourceDomain:=(election_AV_original_graph_ports_ENTIRE_actual_retained_domain_and_positive_EXP_inputs_DERIVED bound native nDomain).1
  refine ⟨out,rawDone,nOut,?_⟩
  intro level result present
  have limits:=(nOut level).mp ⟨result,present⟩
  have related:=models level
  unfold electionAVRationalBlockStore at related
  rw [present] at related
  cases found:expected level with
  | none=>rw [found] at related;cases related
  | some counted=>
    rw [found] at related
    have called:=election_RM_production_ENTIRE_actual_descending_SOURCE_retained_outputs_HAVE_same_COMPLETE_level_call bound _
      (electionAVOriginalGraphPortStore bound native) bound expected sRun level counted found
    have link:=election_AV_unrestricted_rooted_ENTIRE_actual_COMPLETE_source_LINK_BOTH_original_BODY_columns bound level limits.1 limits.2
      (electionAVOriginalGraphPortStore bound native) sourceDomain counted called
    refine ⟨limits.1,?_⟩
    intro pointed n within
    have nativeRead:=related.1 pointed n within
    have sourceRead:electionAVCycleDegreeSeries (electionAVSourceDualColumn pointed counted.link) n=
        electionAVCycleDegreeSeries (electionAVUnrestrictedRootedLevelSource bound level
          (electionAVSourceDualColumn pointed (electionLOriginalLiteralBareLinkBodyDual bound))) n:=by
      cases pointed with
      | false=>exact link.1 _
      | true=>exact link.2 _
    exact nativeRead.trans (congrArg Sum.inr sourceRead)

end


section

attribute [local irreducible] electionBlockTreeActualRootedArticulationSource

theorem election_AV_unrestricted_ring_ENTIRE_promoted_original_BODY_ports (bound level : Nat) (letter : ElectionRMTRingForwardLetter) :
    ElectionAVUnrestrictedRootedDualModels bound level
      (electionAVNetworkAdamsDualSource bound level ((electionAVNetworkGenuineDerived bound).promoted letter.val))
      (electionRMTRingGenuinePrivateHoleBodyDual bound letter) := by
  have ports:=election_ring_pointed_ENTIRE_actual_original_WHOLE_NETWORK_RAP_C_E_BOTH_SOURCE_columns_ARE_genuine_BARE_BODY_ARTICULATION_COMPOSE bound letter
  have cutoff:=election_ring_production_POINTED_ENTIRE_genuine_RAW_BODY_BOTH_columns_ARE_same_original_production_BODY bound letter
  constructor
  · have input:=election_AV_unrestricted_rooted_ENTIRE_preserves_WORD_equality bound level _ _ cutoff.1
    intro observe
    have actual:electionRationalCycleObservation
        (electionAVNetworkAdamsDualSource bound level ((electionAVNetworkGenuineDerived bound).promoted letter.val)).fst observe=
        electionRationalCycleObservation (electionAVUnrestrictedRootedLevelSource bound level (electionRMTRingOriginalForwardBodyCharacterSource letter bound)) observe:=by
      simp only [electionAVNetworkAdamsDualSource,electionAVUnrestrictedRootedLevelSource,election_rational_cycle_ENTIRE_Adams_observation]
      exact ports.1 _
    exact actual.trans (input observe).symm
  · intro observe
    simp only [electionAVNetworkAdamsDualSource,electionAVUnrestrictedRootedLevelSource,election_rational_cycle_ENTIRE_Adams_observation,
      electionRMTRingGenuinePrivateHoleBodyDual]
    exact ports.2 _

theorem election_AV_unrestricted_ring_ENTIRE_level_ONE_source_IS_COMPOSE (bound : Nat) (raw : ElectionRationalCycleTable) :
    ElectionAVNetworkWordSame (electionAVUnrestrictedRootedLevelSource bound 1 raw)
      (electionRationalCycleCompose bound raw (electionBlockTreeActualRootedArticulationSource bound)) :=
  election_rational_cycle_ENTIRE_Adams_unit_bounded_observation bound _ (election_rational_cycle_ENTIRE_compose_bounded _ _ _)

/-- Both actual factor branches, including zero higher derivatives,
are joined to the genuine independently counted raw period transfer.
Level1 is the actual public scalar getter; all cutoffs/periods are general. -/
theorem election_AV_unrestricted_ring_ENTIRE_actual_level_ONE_factors_ALL_reached_periods
    (bound period : Nat) (positive : 0<period) (within : period≤bound)
    (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (domain : ElectionAVNetworkLevelStoreDomain bound 0 native) :
    ∃ factors,electionAVSourceBlockRingFactors bound 1 period
      (electionRationalCycleAdams bound (electionBlockTreeActualRootedArticulationSource bound) 1,electionRationalCycleOne)
      (fun q=>electionAVNetworkAdamsDualSource bound 1 ((electionAVNetworkGenuineDerived bound).promoted q))
      (electionAVNetworkCycleXStock bound (electionBlockTreeActualRootedArticulationSource bound) none)
      (electionAVOriginalGraphPortStore bound native)=some factors ∧
      ElectionAVBlockMatricesModels (ElectionAVUnrestrictedRootedDualModels bound 1)
        (electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound) factors.fst factors.snd)
        (electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound period) := by
  have ops:=election_AV_unrestricted_rooted_ENTIRE_ALL_dual_operations bound 1 (by omega)
  by_cases one:period=1
  · subst period
    have xModel:ElectionAVUnrestrictedRootedDualModels bound 1
        (electionRationalCycleAdams bound (electionBlockTreeActualRootedArticulationSource bound) 1,electionRationalCycleOne)
        (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne):=
      ⟨fun observe=>by simpa only [Nat.one_mul] using (election_AV_unrestricted_rooted_ENTIRE_boundary bound 1 1 (by omega) (by omega) within observe).symm,
       fun observe=>(election_AV_unrestricted_rooted_ENTIRE_one bound 1 observe).symm⟩
    have c:=election_AV_unrestricted_ring_ENTIRE_promoted_original_BODY_ports bound 1 electionRMTRingForwardCLetter
    have a:=election_AV_unrestricted_ring_ENTIRE_promoted_original_BODY_ports bound 1 electionRMTRingForwardRALetter
    have e:=election_AV_unrestricted_ring_ENTIRE_promoted_original_BODY_ports bound 1 electionRMTRingForwardELetter
    have empty:=ops.mul _ _ _ _ xModel c
    have occupied:=ops.mul _ _ _ _ xModel (ops.add _ _ _ _ a (.cons e .nil))
    have cells:=election_AV_ring_matrix_ENTIRE_actual_TRANSFER_models_EVERY_cell_BOTH_columns ops _ _ _ _ empty occupied
    refine ⟨_,rfl,?_⟩
    simpa only [electionRMTRingGenuinePrivateHoleRawPeriodTransfer,ite_true,electionRMTRingGenuinePrivateHoleRawTransfer,
      electionRMTRingGenuinePrivateHoleRawFactors,electionAVNetworkCycleDualOps,
      electionRMTRingForwardCLetter,electionRMTRingForwardRALetter,electionRMTRingForwardELetter] using cells
  · obtain ⟨actual,present⟩:=(domain period).mpr ⟨positive,within⟩
    have sourceRead:electionAVOriginalGraphPortStore bound native period=
        some (electionAVOriginalGraphPortFields bound period actual.iterations actual.stable):=by
      rw [electionAVOriginalGraphPortStore,present]
      rfl
    have xRead:=election_AV_unrestricted_rooted_ENTIRE_default_source_X_lookup bound period positive within
    have original:=election_ring_rooted_trace_ENTIRE_actual_raw_TRANSFER_E_V_ARTICULATION_COMPOSE_IS_original_WHOLE_NETWORK_products bound period positive within
    let x:=electionRationalCycleAdams bound (electionBlockTreeActualRootedArticulationSource bound) period
    let a:=fun q=>electionAVNetworkAdamsDualSource bound period ((electionAVNetworkGenuineDerived bound).promoted q)
    let factors:ElectionAVSourceCycleDual×ElectionAVSourceCycleDual:=
      ((electionRationalCycleMul bound x (a .c).fst,[]),
       (electionRationalCycleMul bound x (electionRationalCycleAdd bound [(a .rap).fst,(a .e).fst]),[]))
    refine ⟨factors,?_,?_⟩
    · rw [electionAVSourceBlockRingFactors,ite_eq_right one,Nat.one_mul,xRead,sourceRead]
      rfl
    · have rawShape:electionAVBlockRingTransfer (electionRMTRingBodySourceTableOps bound)
          (electionRMTRingRawVertexLiteralSourceTransfer bound bound period 0 0)
          (electionRMTRingRawVertexLiteralSourceTransfer bound bound period 0 1)=
          electionRMTRingRawVertexLiteralSourceTransfer bound bound period:=by funext i j;rfl
      have ordinary:∀ i j,ElectionAVNetworkWordSame
          (electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound) factors.fst factors.snd i j).fst
          (electionRationalCycleCompose bound (electionRMTRingRawVertexLiteralSourceTransfer bound bound period i j)
            (electionBlockTreeActualRootedArticulationSource bound)):=by
        rw [←rawShape]
        intro i j
        by_cases row:i=0 <;> by_cases col:j=0
        · simpa only [electionAVBlockRingTransfer,ite_eq_left row,ite_eq_left col,factors,a,electionAVNetworkAdamsDualSource] using original.1
        · simpa only [electionAVBlockRingTransfer,ite_eq_left row,ite_eq_right col,factors,a,electionAVNetworkAdamsDualSource] using original.2
        · simpa only [electionAVBlockRingTransfer,ite_eq_right row,ite_eq_left col,factors,a,electionAVNetworkAdamsDualSource] using original.1
        · intro observe
          simp only [electionAVBlockRingTransfer,ite_eq_right row,ite_eq_right col,electionAVNetworkCycleDualOps,electionRMTRingBodySourceTableOps]
          rfl
      have raw:=election_ring_production_POINTED_ENTIRE_genuine_RAW_period_TRANSFER_ordinary_IS_protected_scalar_ALL_WORDS bound period positive
      intro i j
      constructor
      · have transformed:=election_AV_unrestricted_rooted_ENTIRE_preserves_WORD_equality bound 1 _ _ (raw i j)
        have unit:=election_AV_unrestricted_ring_ENTIRE_level_ONE_source_IS_COMPOSE bound (electionRMTRingRawVertexLiteralSourceTransfer bound bound period i j)
        intro observe
        exact (ordinary i j observe).trans ((unit observe).symm.trans (transformed observe).symm)
      · have actualZero:(electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound) factors.fst factors.snd i j).snd=[]:=by
          by_cases row:i=0 <;> by_cases col:j=0 <;> simp [electionAVBlockRingTransfer,electionAVNetworkCycleDualOps,factors,row,col]
        have rawZero:(electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound period i j).snd=[]:=by
          by_cases row:i=0 <;> by_cases col:j=0 <;> simp [electionRMTRingGenuinePrivateHoleRawPeriodTransfer,electionRMTRingRawVertexActualDualTransfer,
            electionAVBlockRingTransfer,electionAVNetworkCycleDualOps,one,row,col]
        intro observe
        rw [actualZero,rawZero]
        exact (election_AV_unrestricted_rooted_ENTIRE_zero bound 1 observe).symm


theorem election_AV_unrestricted_ring_ENTIRE_ordinary_projection_operations (bound : Nat) :
    ElectionAVNetworkDualOpsModels (electionAVNetworkCycleDualOps bound) (electionRMTRingBodySourceTableOps bound)
      (fun a b=>ElectionAVNetworkWordSame a.fst b) := by
  refine ⟨(fun _=>rfl),(fun _=>rfl),?_,?_,?_⟩
  · intro a b xs ys same related
    have rows:ElectionAVNetworkRelatedLists ElectionAVNetworkWordSame (xs.map Prod.fst) ys:=by
      induction related with
      | nil=>exact .nil
      | cons head tail ih=>exact .cons head ih
    exact election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations bound _ _ (.cons same rows)
  · intro a b same scalar
    exact election_AV_word_identification_ENTIRE_SCALE_preserves_ALL_WORD_observations bound _ _ same scalar
  · intro a b c d ac bd
    exact election_AV_word_identification_ENTIRE_MUL_preserves_ALL_WORD_observations bound _ _ _ _ ac bd

/-- The genuine raw pointed trace has the complete ordinary original
scalar trace as its first column, with every actual partial power. -/
theorem election_AV_unrestricted_ring_ENTIRE_raw_trace_ordinary_original_scalar (bound : Nat)
    (initial : ElectionAVSourceCycleDual) (ordinary : ElectionRationalCycleTable) (same : ElectionAVNetworkWordSame initial.fst ordinary) :
    ∀ steps,ElectionAVNetworkWordSame (electionRMTRingGenuinePrivateHoleRawTraceRun bound steps initial).fst
      (electionRMTRingOriginalRawScalarTraceRun bound steps ordinary) := by
  intro steps
  induction steps with
  | zero=>exact same
  | succ steps ih=>
    exact (election_AV_ring_matrix_ENTIRE_complete_actual_INNER_loop_models_ALL_partial_powers_and_FULL_trace
      (election_AV_unrestricted_ring_ENTIRE_ordinary_projection_operations bound)
      (electionRMTRingGenuinePrivateHoleRawPeriodTransfer bound (steps+1)) (electionRMTRingRawVertexLiteralSourceTransfer bound bound (steps+1))
      (election_ring_production_POINTED_ENTIRE_genuine_RAW_period_TRANSFER_ordinary_IS_protected_scalar_ALL_WORDS bound (steps+1) (by omega))
      (steps+1) (electionRMTRingGenuinePrivateHoleRawTraceRun bound steps initial) (electionRMTRingOriginalRawScalarTraceRun bound steps ordinary)
      ih (electionAVBlockRingTop bound 1 (steps+1))).2

theorem election_AV_unrestricted_ring_ENTIRE_complete_RAW_trace_BOTH_independent_original_BODY_sources (bound : Nat) (positive : 0<bound) :
    ElectionAVNetworkWordDualSame (electionRMTRingGenuinePrivateHoleRawTraceRun bound bound ([],[]))
      (electionRMTRootedMarkedRBaseSpecificationDictionary bound,electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary bound) := by
  obtain ⟨ordinary,oDone,ordinaryTrace⟩:=election_ring_pointed_ENTIRE_complete_protected_actual_RAW_SOURCE_CALLER_ordinary_IS_same_FULL_original_scalar_TRACE bound positive
  obtain ⟨counted,cDone,_,original⟩:=election_ring_rooted_trace_ENTIRE_actual_raw_SOURCE_CALLER_IS_complete_original_R_SPECIFICATION_ALL_WORDS bound bound positive (Nat.le_refl _)
  have ordinarySame:ordinary=counted:=Option.some.inj (oDone.symm.trans cDone)
  have ordinarySource:ElectionAVNetworkWordSame (electionRMTRingOriginalRawScalarTraceRun bound bound [])
      (electionRMTRootedMarkedRBaseSpecificationDictionary bound):=by
    rw [←ordinaryTrace]
    exact ordinarySame.symm ▸ original
  obtain ⟨pointed,pDone,_,hole⟩:=election_ring_rooted_HOLE_ENTIRE_complete_actual_POINTED_RAW_CALLER_IS_original_BODY_R_specification_ALL_WORDS bound positive
  have rawDone:=election_ring_pointed_ENTIRE_complete_actual_genuine_RAW_SOURCE_CALLER_executes_same_FULL_arithmetic_TRACE bound positive
  have pointedSame:pointed=electionRMTRingGenuinePrivateHoleRawTraceRun bound bound ([],[]):=Option.some.inj (pDone.symm.trans rawDone)
  refine ⟨?_,?_⟩
  · intro observe
    exact (election_AV_unrestricted_ring_ENTIRE_raw_trace_ordinary_original_scalar bound ([],[]) [] (fun _=>rfl) bound observe).trans (ordinarySource observe)
  · exact pointedSame ▸ hole

attribute [local irreducible] electionRMTRingGenuinePrivateHoleRawTraceRun electionRMTRingOriginalRawScalarTraceRun

/-- Entire source k/m execution, all prefixes up to its real bound,
all powers, both trace columns and the extra k=1 position. -/
theorem election_AV_unrestricted_ring_ENTIRE_actual_level_ONE_OUTER_to_complete_RAW_trace
    (bound : Nat) (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 native)
    (initial rawInitial : ElectionAVSourceCycleDual) (same : ElectionAVUnrestrictedRootedDualModels bound 1 initial rawInitial) :
    ∀ steps,steps≤bound→∃ result,electionAVSourceBlockRingOuterRun bound 1
      (electionRationalCycleAdams bound (electionBlockTreeActualRootedArticulationSource bound) 1,electionRationalCycleOne)
      (fun q=>electionAVNetworkAdamsDualSource bound 1 ((electionAVNetworkGenuineDerived bound).promoted q))
      (electionAVNetworkCycleXStock bound (electionBlockTreeActualRootedArticulationSource bound) none)
      (electionAVOriginalGraphPortStore bound native) steps initial=some result ∧
      ElectionAVUnrestrictedRootedDualModels bound 1 result (electionRMTRingGenuinePrivateHoleRawTraceRun bound steps rawInitial) := by
  intro steps
  induction steps with
  | zero=>intro _;exact ⟨initial,rfl,by simpa only [electionRMTRingGenuinePrivateHoleRawTraceRun] using same⟩
  | succ steps ih=>
    intro within
    obtain ⟨previous,done,previousModel⟩:=ih (by omega)
    obtain ⟨factors,fDone,transfer⟩:=election_AV_unrestricted_ring_ENTIRE_actual_level_ONE_factors_ALL_reached_periods bound (steps+1) (by omega) within native domain
    have model:=(election_AV_ring_matrix_ENTIRE_complete_actual_INNER_loop_models_ALL_partial_powers_and_FULL_trace
      (election_AV_unrestricted_rooted_ENTIRE_ALL_dual_operations bound 1 (by omega)) _ _ transfer
      (steps+1) previous (electionRMTRingGenuinePrivateHoleRawTraceRun bound steps rawInitial) previousModel (electionAVBlockRingTop bound 1 (steps+1))).2
    refine ⟨(electionAVBlockRingInnerRun (electionAVNetworkCycleDualOps bound)
      (electionAVBlockRingTransfer (electionAVNetworkCycleDualOps bound) factors.fst factors.snd) (steps+1) previous
      (electionAVBlockRingTop bound 1 (steps+1))).snd,?_,?_⟩
    · rw [electionAVSourceBlockRingOuterRun,done,fDone];rfl
    · rw [electionRMTRingGenuinePrivateHoleRawTraceRun]
      exact model

/-- The actual caller at its public level1 counts the original R
BODY after unrestricted articulation substitution, in BOTH columns. -/
theorem election_AV_unrestricted_ring_ENTIRE_complete_actual_SOURCE_CALLER_BOTH_original_R_sources
    (bound : Nat) (positive : 0<bound) (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 native) :
    ∃ result,electionAVSourceBlockRingCaller bound 1
      (electionAVNetworkCycleXStock bound (electionBlockTreeActualRootedArticulationSource bound) none) (electionAVOriginalGraphPortStore bound native)=some result ∧
      ElectionAVUnrestrictedRootedDualModels bound 1 result
        (electionRMTRootedMarkedRBaseSpecificationDictionary bound,electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary bound) := by
  have initial:ElectionAVUnrestrictedRootedDualModels bound 1 ([],[]) ([],[]):=
    ⟨fun observe=>(election_AV_unrestricted_rooted_ENTIRE_zero bound 1 observe).symm,
     fun observe=>(election_AV_unrestricted_rooted_ENTIRE_zero bound 1 observe).symm⟩
  obtain ⟨result,done,model⟩:=election_AV_unrestricted_ring_ENTIRE_actual_level_ONE_OUTER_to_complete_RAW_trace bound native domain ([],[]) ([],[]) initial bound (Nat.le_refl _)
  have counted:=election_AV_unrestricted_ring_ENTIRE_complete_RAW_trace_BOTH_independent_original_BODY_sources bound positive
  obtain ⟨actual,present⟩:=(domain 1).mpr ⟨by omega,positive⟩
  have read:electionAVOriginalGraphPortStore bound native 1=some (electionAVOriginalGraphPortFields bound 1 actual.iterations actual.stable):=by
    rw [electionAVOriginalGraphPortStore,present];rfl
  have xRead:=election_AV_unrestricted_rooted_ENTIRE_default_source_X_lookup bound 1 (by omega) positive
  refine ⟨result,?_,?_,?_⟩
  · rw [electionAVSourceBlockRingCaller,xRead,read]
    simpa only [Bind.bind,Pure.pure,Option.bind,Nat.div_one,electionAVOriginalGraphPortFields] using done
  · intro observe
    exact (model.1 observe).trans (election_AV_unrestricted_rooted_ENTIRE_preserves_WORD_equality bound 1 _ _ counted.1 observe)
  · intro observe
    exact (model.2 observe).trans (election_AV_unrestricted_rooted_ENTIRE_preserves_WORD_equality bound 1 _ _ counted.2 observe)

theorem election_AV_unrestricted_ring_ENTIRE_complete_actual_BLOCK_level_ONE_R_BOTH_original_BODY_sources
    (bound : Nat) (positive : 0<bound) (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 native)
    (result : ElectionAVBlockTermValues ElectionAVSourceCycleDual)
    (done : electionAVSourceBlockLevel bound 1 (electionAVNetworkCycleXStock bound (electionBlockTreeActualRootedArticulationSource bound) none)
      (electionAVOriginalGraphPortStore bound native)=some result) :
    ElectionAVUnrestrictedRootedDualModels bound 1 result.ring
      (electionRMTRootedMarkedRBaseSpecificationDictionary bound,electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary bound) := by
  obtain ⟨actual,present⟩:=(domain 1).mpr ⟨by omega,positive⟩
  have read:electionAVOriginalGraphPortStore bound native 1=some (electionAVOriginalGraphPortFields bound 1 actual.iterations actual.stable):=by
    rw [electionAVOriginalGraphPortStore,present];rfl
  have xRead:=election_AV_unrestricted_rooted_ENTIRE_default_source_X_lookup bound 1 (by omega) positive
  obtain ⟨hc,hd,hp,two,ring,_,_,_,_,ringDone,literal⟩:=election_block_source_ENTIRE_successful_COMPLETE_level_HAS_all_actual_schedule_witnesses_and_literal_FIVE_outputs
    bound 1 _ _ _ _ xRead read result done
  have caller:electionAVSourceBlockRingCaller bound 1 (electionAVNetworkCycleXStock bound (electionBlockTreeActualRootedArticulationSource bound) none)
      (electionAVOriginalGraphPortStore bound native)=some ring:=by
    rw [electionAVSourceBlockRingCaller,xRead,read]
    exact ringDone
  obtain ⟨counted,cDone,meaning⟩:=election_AV_unrestricted_ring_ENTIRE_complete_actual_SOURCE_CALLER_BOTH_original_R_sources bound positive native domain
  have same:ring=counted:=Option.some.inj (caller.symm.trans cDone)
  rw [literal]
  exact same.symm ▸ meaning


/-- Actual scalar level1 R output from the COMPLETE raw default
NETWORK/BLOCK caller, BOTH ordinary/protected-hole columns. The
source dictionaries already count the entire original R populations;
no p1 mask, finite prefix or desired input grammar is substituted. -/
theorem election_AV_unrestricted_ring_ENTIRE_genuine_original_input_WHOLE_raw_BLOCK_level_ONE_RING_BOTH_original_GRAPH_source_degree_getters
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) (positive : 0<bound) :
    let source:=electionBlockTreeActualRootedArticulationSource bound
    let rooted:=electionAVCycleDegreeVector bound source
    ∃ out result,electionAVLiteralMixedDefaultBlockLevels env (electionAVRationalArray rooted)=some (electionAVRationalBlockStore out) ∧
      ElectionAVBlockOutputDomain bound 0 out ∧ out 1=some result ∧
      ∀ pointed n,n≤bound→
        electionAVMixedRead (electionAVSourceDualColumn pointed (electionAVRationalDual result.ring)) n=
          .inr (electionAVCycleDegreeSeries (electionRationalCycleCompose bound
            (if pointed then electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary bound
             else electionRMTRootedMarkedRBaseSpecificationDictionary bound) source) n) := by
  dsimp only
  obtain ⟨native,out,expected,nDone,counts,rawDone,sRun,nOut,sOut,models,columns,getters⟩:=
    election_AV_original_graph_ports_ENTIRE_actual_genuine_rooted_NETWORK_TO_WHOLE_raw_BLOCK_ALL_five_original_PORT_degree_getters env bound
  have nDomain:ElectionAVNetworkLevelStoreDomain bound 0 native:=by
    obtain ⟨counted,done,domain,_⟩:=election_AV_network_genuine_ENTIRE_original_rooted_SOURCE_VECTOR_actual_NETWORK_LEVELS_computes_original_graph_counts bound
    have same:native=counted:=congrArg Prod.snd (Option.some.inj (nDone.symm.trans done))
    exact same.symm ▸ domain
  obtain ⟨result,present⟩:=(nOut 1).mpr ⟨by omega,positive⟩
  have related:=models 1
  unfold electionAVRationalBlockStore at related
  rw [present] at related
  cases found:expected 1 with
  | none=>rw [found] at related;cases related
  | some counted=>
    rw [found] at related
    have called:=election_RM_production_ENTIRE_actual_descending_SOURCE_retained_outputs_HAVE_same_COMPLETE_level_call bound _
      (electionAVOriginalGraphPortStore bound native) bound expected sRun 1 counted found
    have ring:=election_AV_unrestricted_ring_ENTIRE_complete_actual_BLOCK_level_ONE_R_BOTH_original_BODY_sources
      bound positive native nDomain counted called
    refine ⟨out,result,rawDone,nOut,present,?_⟩
    intro pointed n within
    have nativeRead:=related.2.1 pointed n within
    have sourceRead:electionAVCycleDegreeSeries (electionAVSourceDualColumn pointed counted.ring) n=
        electionAVCycleDegreeSeries (electionRationalCycleCompose bound
          (if pointed then electionRMTRootedPrivateHoleMarkedRBaseSpecificationDictionary bound
           else electionRMTRootedMarkedRBaseSpecificationDictionary bound) (electionBlockTreeActualRootedArticulationSource bound)) n:=by
      cases pointed with
      | false=>exact (ring.1 _).trans (election_AV_unrestricted_ring_ENTIRE_level_ONE_source_IS_COMPOSE bound _ _)
      | true=>exact (ring.2 _).trans (election_AV_unrestricted_ring_ENTIRE_level_ONE_source_IS_COMPOSE bound _ _)
    exact nativeRead.trans (congrArg Sum.inr sourceRead)

end


section

attribute [local irreducible] electionBlockTreeActualRootedArticulationSource

theorem election_AV_unrestricted_incidence_ENTIRE_ALL_S_TRUE_P_Adams_BODY_ports (bound level : Nat) :
    (∀ q,ElectionAVUnrestrictedRootedDualModels bound level (electionAVNetworkGenuineAdamsSeries bound level q) (electionRMOriginalSeriesBodyDual bound q)) ∧
    (∀ q,ElectionAVUnrestrictedRootedDualModels bound level
      (electionAVNetworkAdamsDualSource bound level ((electionAVNetworkGenuineDerived bound).primitive q)) (electionRMOriginalTruePrimitiveBodyDual bound q)) := by
  have transport (actual raw : ElectionAVSourceCycleDual)
      (same : ElectionAVNetworkWordDualSame actual
        (electionRationalCycleCompose bound raw.fst (electionBlockTreeActualRootedArticulationSource bound),
         electionRationalCycleCompose bound raw.snd (electionBlockTreeActualRootedArticulationSource bound))) :
      ElectionAVUnrestrictedRootedDualModels bound level (electionAVNetworkAdamsDualSource bound level actual) raw:=by
    constructor
    · intro observe
      simp only [electionAVNetworkAdamsDualSource,electionAVUnrestrictedRootedLevelSource,election_rational_cycle_ENTIRE_Adams_observation]
      exact same.1 _
    · intro observe
      simp only [electionAVNetworkAdamsDualSource,electionAVUnrestrictedRootedLevelSource,election_rational_cycle_ENTIRE_Adams_observation]
      exact same.2 _
  exact ⟨fun q=>transport _ _ (election_RM_production_ENTIRE_ALL_S_WHOLE_ports_ARE_original_BODY_COMPOSE_BOTH_WORDS bound q),
    fun q=>transport _ _ (election_RM_production_ENTIRE_ALL_TRUE_P_WHOLE_ports_ARE_original_BODY_COMPOSE_BOTH_WORDS bound q)⟩

/-- The actual completed level's S/P fields, retaining true P and
both physical hole columns, have the original BODY meaning. -/
theorem election_AV_unrestricted_incidence_ENTIRE_actual_original_GRAPH_port_fields_BOTH_BODY_models
    (bound level : Nat) (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual)
    (fields : ElectionAVNetworkInnerRunResult ElectionAVSourceCycleDual)
    (read : electionAVOriginalGraphPortStore bound native level=some fields) :
    (∀ q,ElectionAVUnrestrictedRootedDualModels bound level (fields.series q) (electionRMOriginalSeriesBodyDual bound q)) ∧
    (∀ q,ElectionAVUnrestrictedRootedDualModels bound level (fields.primitive q) (electionRMOriginalTruePrimitiveBodyDual bound q)) := by
  unfold electionAVOriginalGraphPortStore at read
  cases found:native level with
  | none=>rw [found] at read;cases read
  | some actual=>
    rw [found] at read
    cases read
    exact election_AV_unrestricted_incidence_ENTIRE_ALL_S_TRUE_P_Adams_BODY_ports bound level

/-- The SAME complete source block call computes the original
incidence BODY in both unrestricted columns, for all levels/cutoffs.
All twelve source incidence pairs and both boundary factors survive. -/
theorem election_AV_unrestricted_incidence_ENTIRE_complete_actual_SOURCE_level_BOTH_original_RM_BODY_sources
    (bound level : Nat) (positive : 0<level) (within : level≤bound)
    (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual)
    (domain : ElectionAVNetworkLevelStoreDomain bound 0 native)
    (result : ElectionAVBlockTermValues ElectionAVSourceCycleDual)
    (done : electionAVSourceBlockLevel bound level (electionAVNetworkCycleXStock bound (electionBlockTreeActualRootedArticulationSource bound) none)
      (electionAVOriginalGraphPortStore bound native)=some result) :
    ElectionAVUnrestrictedRootedDualModels bound level result.incidence (electionRMOriginalBareBRMBodyDual bound) := by
  have sourceDomain:=(election_AV_original_graph_ports_ENTIRE_actual_retained_domain_and_positive_EXP_inputs_DERIVED bound native domain).1
  obtain ⟨fields,present⟩:=(sourceDomain level).mpr ⟨positive,within⟩
  have readX:=election_AV_unrestricted_rooted_ENTIRE_default_source_X_lookup bound level positive within
  have extracted:=election_RM_production_ENTIRE_successful_COMPLETE_SOURCE_level_actual_incidence bound level _ _ _ fields readX present result done
  have inputs:=election_AV_unrestricted_incidence_ENTIRE_actual_original_GRAPH_port_fields_BOTH_BODY_models bound level native fields present
  have ops:=election_AV_unrestricted_rooted_ENTIRE_ALL_dual_operations bound level positive
  have xd:ElectionAVUnrestrictedRootedDualModels bound level
      (electionRationalCycleAdams bound (electionBlockTreeActualRootedArticulationSource bound) level,electionRationalCycleOne)
      (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne):=
    ⟨fun observe=>by simpa only [Nat.one_mul] using (election_AV_unrestricted_rooted_ENTIRE_boundary bound 1 level positive (by omega) (by omega) observe).symm,
     fun observe=>(election_AV_unrestricted_rooted_ENTIRE_one bound level observe).symm⟩
  have square:=ops.mul _ _ _ _ xd xd
  have sp:=election_AV_block_ENTIRE_actual_TWELVE_SP_products_ALL_WORD_dual_models ops fields.series fields.primitive
    (electionRMOriginalSeriesBodyDual bound) (electionRMOriginalTruePrimitiveBodyDual bound) inputs.1 inputs.2
  have output:=ops.scale _ _ (ops.mul _ _ _ _ square sp) (mkRat 1 2)
  rw [extracted]
  exact output

/-- Whole actual scalar caller on the genuine original rooted
input: BOTH incidence-source degree columns, EVERY retained level,
EVERY degree and containing cutoff. No desired stock is a premise. -/
theorem election_AV_unrestricted_incidence_ENTIRE_genuine_original_input_WHOLE_raw_BLOCK_RM_BOTH_original_GRAPH_source_degree_getters
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) :
    let source:=electionBlockTreeActualRootedArticulationSource bound
    let rooted:=electionAVCycleDegreeVector bound source
    ∃ out,electionAVLiteralMixedDefaultBlockLevels env (electionAVRationalArray rooted)=some (electionAVRationalBlockStore out) ∧
      ElectionAVBlockOutputDomain bound 0 out ∧
      ∀ level result,out level=some result→∃ _positive : 0<level,∀ pointed n,n≤bound→
        electionAVMixedRead (electionAVSourceDualColumn pointed (electionAVRationalDual result.incidence)) n=
          .inr (electionAVCycleDegreeSeries (electionAVUnrestrictedRootedLevelSource bound level
            (electionAVSourceDualColumn pointed (electionRMOriginalBareBRMBodyDual bound))) n) := by
  dsimp only
  obtain ⟨native,out,expected,nDone,counts,rawDone,sRun,nOut,sOut,models,columns,getters⟩:=
    election_AV_original_graph_ports_ENTIRE_actual_genuine_rooted_NETWORK_TO_WHOLE_raw_BLOCK_ALL_five_original_PORT_degree_getters env bound
  have nDomain:ElectionAVNetworkLevelStoreDomain bound 0 native:=by
    obtain ⟨counted,done,domain,_⟩:=election_AV_network_genuine_ENTIRE_original_rooted_SOURCE_VECTOR_actual_NETWORK_LEVELS_computes_original_graph_counts bound
    have same:native=counted:=congrArg Prod.snd (Option.some.inj (nDone.symm.trans done))
    exact same.symm ▸ domain
  refine ⟨out,rawDone,nOut,?_⟩
  intro level result present
  have limits:=(nOut level).mp ⟨result,present⟩
  have related:=models level
  unfold electionAVRationalBlockStore at related
  rw [present] at related
  cases found:expected level with
  | none=>rw [found] at related;cases related
  | some counted=>
    rw [found] at related
    have called:=election_RM_production_ENTIRE_actual_descending_SOURCE_retained_outputs_HAVE_same_COMPLETE_level_call bound _
      (electionAVOriginalGraphPortStore bound native) bound expected sRun level counted found
    have incidence:=election_AV_unrestricted_incidence_ENTIRE_complete_actual_SOURCE_level_BOTH_original_RM_BODY_sources
      bound level limits.1 limits.2 native nDomain counted called
    refine ⟨limits.1,?_⟩
    intro pointed n within
    have nativeRead:=related.2.2.2.1 pointed n within
    have sourceRead:electionAVCycleDegreeSeries (electionAVSourceDualColumn pointed counted.incidence) n=
        electionAVCycleDegreeSeries (electionAVUnrestrictedRootedLevelSource bound level
          (electionAVSourceDualColumn pointed (electionRMOriginalBareBRMBodyDual bound))) n:=by
      cases pointed with
      | false=>exact incidence.1 _
      | true=>exact incidence.2 _
    exact nativeRead.trans (congrArg Sum.inr sourceRead)


/-- Every actual CC/DD exponent prefix is computed from the genuine
original S fields at its real d*k reads. -/
theorem election_AV_unrestricted_M_ENTIRE_actual_CC_DD_exponent_prefixes (bound level : Nat) (positive : 0<level) (isC : Bool)
    (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (domain : ElectionAVNetworkLevelStoreDomain bound 0 native) :
    ∀ steps,steps≤bound/level→∃ exponent,electionAVSourceBlockExponentRun bound (if isC then .cc else .dd) level
      (electionAVOriginalGraphPortStore bound native) steps=some exponent ∧
      ElectionAVNetworkWordSame exponent (electionAVNetworkCycleExponent bound level
        (electionRationalCycleAdams bound (electionAVSourceGenuineSeriesDualPort bound (if isC then .c else .d)).fst level)
        (fun higher=>electionRationalCycleAdams bound (electionAVSourceGenuineSeriesDualPort bound (if isC then .c else .d)).fst higher) steps) := by
  have stride:electionAVBlockExponentStride level (if isC then .cc else .dd)=level:=by cases isC <;> rfl
  have weight (k : Nat) : electionAVBlockExponentWeight (if isC then .cc else .dd) k=mkRat 1 k:=by cases isC <;> rfl
  have operand (fields : ElectionAVNetworkInnerRunResult ElectionAVSourceCycleDual) :
      electionAVSourceBlockExponentOperand bound (if isC then .cc else .dd) fields=(fields.series (if isC then .c else .d)).fst:=by cases isC <;> rfl
  intro steps
  induction steps with
  | zero=>intro _;exact ⟨[],rfl,fun _=>rfl⟩
  | succ steps ih=>
    intro within
    obtain ⟨previous,done,same⟩:=ih (by omega)
    have reached:level*(steps+1)≤bound:=by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le positive).mp within
    obtain ⟨actual,present⟩:=(domain (level*(steps+1))).mpr ⟨Nat.mul_pos positive (by omega),reached⟩
    let fields:=electionAVOriginalGraphPortFields bound (level*(steps+1)) actual.iterations actual.stable
    have read:electionAVOriginalGraphPortStore bound native (level*(steps+1))=some fields:=by
      rw [electionAVOriginalGraphPortStore,present];rfl
    have selected:ElectionAVNetworkWordSame (fields.series (if isC then .c else .d)).fst
        (if steps+1=1 then electionRationalCycleAdams bound (electionAVSourceGenuineSeriesDualPort bound (if isC then .c else .d)).fst level
         else electionRationalCycleAdams bound (electionAVSourceGenuineSeriesDualPort bound (if isC then .c else .d)).fst (level*(steps+1))):=by
      by_cases live:steps+1=1
      · rw [ite_eq_left live]
        have key:level*(steps+1)=level:=by rw [live,Nat.mul_one]
        simp only [fields,electionAVOriginalGraphPortFields,electionAVNetworkGenuineAdamsSeries,key]
        exact fun _=>rfl
      · rw [ite_eq_right live]
        exact fun _=>rfl
    refine ⟨electionRationalCycleAdd bound [previous,electionRationalCycleScale bound (fields.series (if isC then .c else .d)).fst (mkRat 1 (steps+1))],?_,?_⟩
    · rw [electionAVSourceBlockExponentRun,done,stride,read]
      simp only [Bind.bind,Pure.pure,Option.bind,operand,weight]
    · exact election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations bound _ _
        (.cons same (.cons (election_AV_word_identification_ENTIRE_SCALE_preserves_ALL_WORD_observations bound _ _ selected (mkRat 1 (steps+1))) .nil))

theorem election_AV_unrestricted_M_ENTIRE_actual_CC_DD_EXP_original_MSET (bound level : Nat) (positive : 0<level) (isC : Bool)
    (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (domain : ElectionAVNetworkLevelStoreDomain bound 0 native) :
    ∃ result,electionAVSourceBlockMsetRun bound level (if isC then .cc else .dd) (electionAVOriginalGraphPortStore bound native)=some result ∧
      ElectionAVNetworkWordSame result (electionRationalCycleAdams bound
        (electionRationalCycleMset bound (electionAVSourceGenuineSeriesDualPort bound (if isC then .c else .d)).fst) level) := by
  obtain ⟨exponent,done,same⟩:=election_AV_unrestricted_M_ENTIRE_actual_CC_DD_exponent_prefixes bound level positive isC native domain (bound/level) (Nat.le_refl _)
  have stride:electionAVBlockExponentStride level (if isC then .cc else .dd)=level:=by cases isC <;> rfl
  refine ⟨electionRationalCycleExp0 bound exponent,?_,?_⟩
  · rw [electionAVSourceBlockMsetRun,stride,done];rfl
  · have genuine:=election_AV_network_genuine_ENTIRE_actual_selected_EXP_IS_Adams_genuine_MSET bound level positive
      (electionAVSourceGenuineSeriesDualPort bound (if isC then .c else .d)).fst
      (election_AV_network_genuine_ENTIRE_ALL_original_S_stocks_have_positive_degree bound (if isC then .c else .d))
    intro observe
    exact (election_rational_cycle_ENTIRE_exp0_observation_congr bound _ _ same observe).trans (genuine observe)

theorem election_AV_unrestricted_M_ENTIRE_original_MSET_is_shifted_MC_MD_BODY (bound level : Nat) (isC : Bool) :
    ElectionAVNetworkWordSame (electionRationalCycleAdams bound
      (electionRationalCycleMset bound (electionAVSourceGenuineSeriesDualPort bound (if isC then .c else .d)).fst) level)
      (electionAVUnrestrictedRootedLevelSource bound level
        (if isC then (electionMSourceGenuineMCBodyDual bound).fst else (electionMSourceGenuineMDBodyDual bound).fst)) := by
  let raw:=electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator (if isC then .c else .d))
  let inner:=electionBlockTreeActualRootedArticulationSource bound
  have child:=election_M_rooted_ENTIRE_genuine_S_ROOTED_port_IS_original_UNFUELLED_BODY_ARTICULATION_COMPOSE bound (if isC then .c else .d)
  have source:=election_M_rooted_ENTIRE_BOTH_shifted_MC_MD_BODY_ordinary_ARE_genuine_MSET_of_original_UNFUELLED_S bound isC
  have composed:ElectionAVNetworkWordSame (electionRationalCycleCompose bound
      (if isC then (electionMSourceGenuineMCBodyDual bound).fst else (electionMSourceGenuineMDBodyDual bound).fst) inner)
      (electionRationalCycleMset bound (electionAVSourceGenuineSeriesDualPort bound (if isC then .c else .d)).fst):=by
    intro observe
    rw [election_rational_cycle_ENTIRE_compose_observation]
    refine (source _).trans ?_
    rw [←election_rational_cycle_ENTIRE_compose_observation]
    refine (election_rational_cycle_ENTIRE_literal_MSET_COMPOSE_observation bound raw inner
      (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound) observe).trans ?_
    exact election_AV_MD_source_ENTIRE_MSET_observation_congr bound _ _ (fun obs=>(child obs).symm) observe
  intro observe
  rw [electionAVUnrestrictedRootedLevelSource,election_rational_cycle_ENTIRE_Adams_observation,election_rational_cycle_ENTIRE_Adams_observation]
  exact (composed _).symm

/-- Actual MC/MD scalar EXP and its SAME completed S derivative
product retain BOTH independently counted original MSET BODY stocks. -/
theorem election_AV_unrestricted_M_ENTIRE_actual_MC_MD_BOTH_original_BODY_columns (bound level : Nat) (positive : 0<level) (isC : Bool)
    (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (domain : ElectionAVNetworkLevelStoreDomain bound 0 native)
    (fields : ElectionAVNetworkInnerRunResult ElectionAVSourceCycleDual) (read : electionAVOriginalGraphPortStore bound native level=some fields) :
    ∃ result,electionAVSourceBlockMsetRun bound level (if isC then .cc else .dd) (electionAVOriginalGraphPortStore bound native)=some result ∧
      ElectionAVUnrestrictedRootedDualModels bound level
        (result,electionRationalCycleMul bound result (fields.series (if isC then .c else .d)).snd)
        (if isC then electionMSourceGenuineMCBodyDual bound else electionMSourceGenuineMDBodyDual bound) := by
  obtain ⟨result,done,genuine⟩:=election_AV_unrestricted_M_ENTIRE_actual_CC_DD_EXP_original_MSET bound level positive isC native domain
  have target:=election_AV_unrestricted_M_ENTIRE_original_MSET_is_shifted_MC_MD_BODY bound level isC
  have scalar:ElectionAVNetworkWordSame result (electionAVUnrestrictedRootedLevelSource bound level
      (if isC then (electionMSourceGenuineMCBodyDual bound).fst else (electionMSourceGenuineMDBodyDual bound).fst)):=
    fun observe=>(genuine observe).trans (target observe)
  have input:=(election_AV_unrestricted_incidence_ENTIRE_actual_original_GRAPH_port_fields_BOTH_BODY_models bound level native fields read).1
  have multiplied:=election_AV_word_identification_ENTIRE_MUL_preserves_ALL_WORD_observations bound _ _ _ _ scalar (input (if isC then .c else .d)).2
  have transformed:=election_AV_unrestricted_rooted_ENTIRE_mul bound level positive
    (if isC then (electionMSourceGenuineMCBodyDual bound).fst else (electionMSourceGenuineMDBodyDual bound).fst)
    (electionRMOriginalSeriesBodyDual bound (if isC then .c else .d)).snd
  have pointed:=election_AV_unrestricted_rooted_ENTIRE_preserves_WORD_equality bound level _ _
    (election_M_rooted_ENTIRE_genuine_MC_MD_BODY_pointed_IS_ordinary_times_original_POINTED_S_ALL_WORDS bound isC)
  refine ⟨result,done,?_⟩
  have derivative:ElectionAVNetworkWordSame (electionRationalCycleMul bound result (fields.series (if isC then .c else .d)).snd)
      (electionAVUnrestrictedRootedLevelSource bound level
        (if isC then (electionMSourceGenuineMCBodyDual bound).snd else (electionMSourceGenuineMDBodyDual bound).snd)):=
    fun observe=>(multiplied observe).trans ((transformed observe).symm.trans (pointed observe).symm)
  cases isC <;> exact ⟨scalar,derivative⟩

theorem election_AV_unrestricted_M_ENTIRE_actual_complete_PGOOD_BOTH_original_BODY_columns (bound level : Nat) (positive : 0<level)
    (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (domain : ElectionAVNetworkLevelStoreDomain bound 0 native)
    (fields : ElectionAVNetworkInnerRunResult ElectionAVSourceCycleDual) (read : electionAVOriginalGraphPortStore bound native level=some fields) :
    ∃ mc md,electionAVSourceBlockMsetRun bound level .cc (electionAVOriginalGraphPortStore bound native)=some mc ∧
      electionAVSourceBlockMsetRun bound level .dd (electionAVOriginalGraphPortStore bound native)=some md ∧
      ElectionAVUnrestrictedRootedDualModels bound level
        (electionAVBlockLiteralPGood (electionAVNetworkCycleDualOps bound) fields.series
          (mc,electionRationalCycleMul bound mc (fields.series .c).snd) (md,electionRationalCycleMul bound md (fields.series .d).snd))
        (electionMSourceGenuinePGoodBodyDual bound) := by
  obtain ⟨mc,cDone,cModel⟩:=election_AV_unrestricted_M_ENTIRE_actual_MC_MD_BOTH_original_BODY_columns bound level positive true native domain fields read
  obtain ⟨md,dDone,dModel⟩:=election_AV_unrestricted_M_ENTIRE_actual_MC_MD_BOTH_original_BODY_columns bound level positive false native domain fields read
  have input:=(election_AV_unrestricted_incidence_ENTIRE_actual_original_GRAPH_port_fields_BOTH_BODY_models bound level native fields read).1
  exact ⟨mc,md,cDone,dDone,election_AV_block_ENTIRE_actual_PGOOD_formula_ALL_WORD_dual_models
    (election_AV_unrestricted_rooted_ENTIRE_ALL_dual_operations bound level positive) fields.series (electionRMOriginalSeriesBodyDual bound) input _ _ _ _ cModel dModel⟩


theorem election_AV_unrestricted_M_ENTIRE_actual_PAIR_EXP_original_MSET (bound level : Nat) (positive : 0<level)
    (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (domain : ElectionAVNetworkLevelStoreDomain bound 0 native) :
    ∃ exponent,electionAVSourceBlockExponentRun bound .pair level (electionAVOriginalGraphPortStore bound native) (bound/(2*level))=some exponent ∧
      ElectionAVNetworkWordSame (electionRationalCycleExp0 bound exponent)
        (electionRationalCycleAdams bound (electionRationalCycleMset bound (electionAVSourceGenuineSeriesDualPort bound .c).fst) (2*level)) := by
  have sourceDomain:=(election_AV_original_graph_ports_ENTIRE_actual_retained_domain_and_positive_EXP_inputs_DERIVED bound native domain).1
  apply election_M_pair_ENTIRE_actual_SOURCE_paired_loop_Exp0_IS_Adams_TWICE_level_genuine_MSET bound level positive _
    (election_AV_network_genuine_ENTIRE_ALL_original_S_stocks_have_positive_degree bound .c) _ sourceDomain
  intro key fields larger read
  unfold electionAVOriginalGraphPortStore at read
  cases found:native key with
  | none=>rw [found] at read;cases read
  | some actual=>
    rw [found] at read
    cases read
    have mirror:(electionAVSourceGenuineSeriesDualPort bound .c).fst=(electionAVSourceGenuineSeriesDualPort bound .d).fst:=
      (election_network_PB_compose_ENTIRE_genuine_rooted_C_AND_HOLED_C_EQUAL_D bound).1
    constructor
    · exact fun _=>rfl
    · intro observe
      change electionRationalCycleObservation (electionRationalCycleAdams bound (electionAVSourceGenuineSeriesDualPort bound .d).fst key) observe=_
      rw [←mirror]

theorem election_AV_unrestricted_M_ENTIRE_PAIR_MSET_is_original_H_BODY (bound level : Nat) (positive : 0<level) :
    ElectionAVNetworkWordSame (electionRationalCycleAdams bound (electionRationalCycleMset bound (electionAVSourceGenuineSeriesDualPort bound .c).fst) (2*level))
      (electionAVUnrestrictedRootedLevelSource bound level (electionMOriginalPairedHBodySourceIndex bound)) := by
  have body:=election_M_pair_rooted_ENTIRE_genuine_H_BODY_ARTICULATION_COMPOSE_IS_genuine_ROOTED_MC_Adams_TWO bound
  intro observe
  have composed:=election_rational_cycle_ENTIRE_Adams_composition_observation bound
    (electionRationalCycleMset bound (electionAVSourceGenuineSeriesDualPort bound .c).fst) 2 level positive observe
  rw [election_rational_cycle_ENTIRE_Adams_observation] at composed
  exact ((election_rational_cycle_ENTIRE_Adams_observation bound
    (electionRationalCycleCompose bound (electionMOriginalPairedHBodySourceIndex bound) (electionBlockTreeActualRootedArticulationSource bound)) level observe).trans
    ((body (fun word=>if word.sum*level≤bound then observe (electionPowerSumAdamsKey level word) else 0)).trans composed)).symm

theorem election_AV_unrestricted_M_ENTIRE_C_PLUS_D_TWICE_level_is_original_onepair_BODY (bound level : Nat) (positive : 0<level) :
    ElectionAVNetworkWordSame (electionRationalCycleAdd bound [
      electionRationalCycleAdams bound (electionAVSourceGenuineSeriesDualPort bound .c).fst (2*level),
      electionRationalCycleAdams bound (electionAVSourceGenuineSeriesDualPort bound .d).fst (2*level)])
      (electionAVUnrestrictedRootedLevelSource bound level (electionMOriginalOnePairBodySourceIndex bound)) := by
  have col (q : ElectionOriginalElevenResidual) : ElectionAVNetworkWordSame
      (electionRationalCycleAdams bound (electionAVSourceGenuineSeriesDualPort bound q).fst (2*level))
      (electionAVUnrestrictedRootedLevelSource bound level
        (electionRationalCycleAdams bound (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator q)) 2)):=by
    let raw:=electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator q)
    let inner:=electionBlockTreeActualRootedArticulationSource bound
    have child:=election_M_rooted_ENTIRE_genuine_S_ROOTED_port_IS_original_UNFUELLED_BODY_ARTICULATION_COMPOSE bound q
    have together:ElectionAVNetworkWordSame
        (electionRationalCycleAdams bound (electionRationalCycleCompose bound (electionRationalCycleAdams bound raw 2) inner) level)
        (electionRationalCycleAdams bound (electionAVSourceGenuineSeriesDualPort bound q).fst (2*level)):=by
      intro obs
      rw [election_rational_cycle_ENTIRE_Adams_observation]
      refine (election_rational_cycle_ENTIRE_Adams_COMPOSE_observation bound raw inner
        (election_network_rooted_ENTIRE_actual_ARTICULATION_source_MINIMUM_degree_ONE bound) 2 (by omega) _).trans ?_
      have composed:=election_rational_cycle_ENTIRE_Adams_composition_observation bound (electionRationalCycleCompose bound raw inner) 2 level positive obs
      rw [election_rational_cycle_ENTIRE_Adams_observation] at composed
      refine composed.trans ?_
      rw [election_rational_cycle_ENTIRE_Adams_observation,election_rational_cycle_ENTIRE_Adams_observation]
      exact (child _).symm
    exact fun observe=>(together observe).symm
  have added:=election_AV_word_identification_ENTIRE_ADD_preserves_ALL_WORD_observations bound _ _ (.cons (col .c) (.cons (col .d) .nil))
  intro observe
  exact (added observe).trans (by
    simpa only [electionMOriginalOnePairBodySourceIndex,List.map_cons,List.map_nil] using
      (election_AV_unrestricted_rooted_ENTIRE_add bound level positive [
        electionRationalCycleAdams bound (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .c)) 2,
        electionRationalCycleAdams bound (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .d)) 2] observe).symm)

theorem election_AV_unrestricted_M_ENTIRE_actual_guarded_TWO_level_onepair_BODY (bound level : Nat) (positive : 0<level)
    (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (domain : ElectionAVNetworkLevelStoreDomain bound 0 native) :
    ∃ packet,electionAVSourceBlockTwoLevel bound level (electionAVNetworkCycleXStock bound (electionBlockTreeActualRootedArticulationSource bound) none)
      (electionAVOriginalGraphPortStore bound native)=some packet ∧
      ElectionAVNetworkWordSame packet.snd (electionAVUnrestrictedRootedLevelSource bound level (electionMOriginalOnePairBodySourceIndex bound)) := by
  have lower:=election_AV_unrestricted_M_ENTIRE_C_PLUS_D_TWICE_level_is_original_onepair_BODY bound level positive
  by_cases within:2*level≤bound
  · obtain ⟨actual,present⟩:=(domain (2*level)).mpr ⟨by omega,within⟩
    have read:electionAVOriginalGraphPortStore bound native (2*level)=some (electionAVOriginalGraphPortFields bound (2*level) actual.iterations actual.stable):=by
      rw [electionAVOriginalGraphPortStore,present];rfl
    have xRead:=election_AV_unrestricted_rooted_ENTIRE_default_source_X_lookup bound (2*level) (by omega) within
    refine ⟨(electionRationalCycleAdams bound (electionBlockTreeActualRootedArticulationSource bound) (2*level),
      electionRationalCycleAdd bound [electionRationalCycleAdams bound (electionAVSourceGenuineSeriesDualPort bound .c).fst (2*level),
        electionRationalCycleAdams bound (electionAVSourceGenuineSeriesDualPort bound .d).fst (2*level)]),?_,lower⟩
    rw [electionAVSourceBlockTwoLevel,ite_eq_left within,xRead,read]
    rfl
  · refine ⟨([],[]),by rw [electionAVSourceBlockTwoLevel,ite_eq_right within],?_⟩
    have zero (q : ElectionOriginalElevenResidual) (observe : List Nat→Rat) :
        electionRationalCycleObservation (electionRationalCycleAdams bound (electionAVSourceGenuineSeriesDualPort bound q).fst (2*level)) observe=0:=
      election_rational_cycle_ENTIRE_minimum_above_cutoff_observation bound (2*level) _ (election_rational_cycle_ENTIRE_clean_bounded _ _)
        (election_rational_cycle_ENTIRE_Adams_period_minimum_degree bound _ (election_AV_network_genuine_ENTIRE_ALL_original_S_stocks_have_positive_degree bound q) _) (by omega) observe
    intro observe
    have sum:=lower observe
    rw [election_rational_cycle_ENTIRE_add_observation] at sum
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,zero,Rat.zero_add] at sum
    exact sum

/-- Actual paired EXP, actual guarded two-level packet, both minus
terms of barPM and the genuine exchanged-pole BODY, all levels/cutoffs. -/
theorem election_AV_unrestricted_M_ENTIRE_complete_actual_exchange_BOTH_original_BODY_columns (bound level : Nat) (positive : 0<level)
    (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (domain : ElectionAVNetworkLevelStoreDomain bound 0 native) :
    ∃ exponent packet,electionAVSourceBlockExponentRun bound .pair level (electionAVOriginalGraphPortStore bound native) (bound/(2*level))=some exponent ∧
      electionAVSourceBlockTwoLevel bound level (electionAVNetworkCycleXStock bound (electionBlockTreeActualRootedArticulationSource bound) none)
        (electionAVOriginalGraphPortStore bound native)=some packet ∧
      ElectionAVUnrestrictedRootedDualModels bound level
        (electionRationalCycleMul bound packet.fst (electionAVSourceBlockBarPM bound (electionRationalCycleExp0 bound exponent) packet.snd),[])
        (electionMOriginalExchangeBodyDual bound) := by
  obtain ⟨exponent,done,genuine⟩:=election_AV_unrestricted_M_ENTIRE_actual_PAIR_EXP_original_MSET bound level positive native domain
  obtain ⟨packet,pDone,pair⟩:=election_AV_unrestricted_M_ENTIRE_actual_guarded_TWO_level_onepair_BODY bound level positive native domain
  have sourceDomain:=(election_AV_original_graph_ports_ENTIRE_actual_retained_domain_and_positive_EXP_inputs_DERIVED bound native domain).1
  have two:=election_AV_unrestricted_rooted_ENTIRE_actual_TWO_level_boundary bound level positive _ sourceDomain packet pDone
  have h:ElectionAVNetworkWordSame (electionRationalCycleExp0 bound exponent)
      (electionAVUnrestrictedRootedLevelSource bound level (electionMOriginalPairedHBodySourceIndex bound)):=
    fun observe=>(genuine observe).trans (election_AV_unrestricted_M_ENTIRE_PAIR_MSET_is_original_H_BODY bound level positive observe)
  have zero:ElectionAVNetworkWordSame [] (electionAVUnrestrictedRootedLevelSource bound level []):=
    fun observe=>(election_AV_unrestricted_rooted_ENTIRE_zero bound level observe).symm
  have ops:=election_AV_unrestricted_rooted_ENTIRE_ALL_dual_operations bound level positive
  have hPacket:ElectionAVUnrestrictedRootedDualModels bound level (electionRationalCycleExp0 bound exponent,[]) (electionMOriginalPairedHBodySourceIndex bound,[]):=⟨h,zero⟩
  have pairPacket:ElectionAVUnrestrictedRootedDualModels bound level (packet.snd,[]) (electionMOriginalOnePairBodySourceIndex bound,[]):=⟨pair,zero⟩
  have first:=ops.scale _ _ hPacket 2
  have middle:=ops.scale _ _ ops.one (-2)
  have last:=ops.scale _ _ pairPacket (mkRat (-1) 2)
  have bar:ElectionAVNetworkWordSame (electionAVSourceBlockBarPM bound (electionRationalCycleExp0 bound exponent) packet.snd)
      (electionAVUnrestrictedRootedLevelSource bound level (electionMOriginalBarPMBodySourceIndex bound)):=
    (ops.add _ _ _ _ first (.cons middle (.cons last .nil))).1
  have packetModel:ElectionAVUnrestrictedRootedDualModels bound level (packet.fst,[]) (electionRMTRingRawBoundaryMonomial 2 1,[]):=⟨two,zero⟩
  have barModel:ElectionAVUnrestrictedRootedDualModels bound level
      (electionAVSourceBlockBarPM bound (electionRationalCycleExp0 bound exponent) packet.snd,[]) (electionMOriginalBarPMBodySourceIndex bound,[]):=⟨bar,zero⟩
  exact ⟨exponent,packet,done,pDone,(ops.mul _ _ _ _ packetModel barModel).1,zero⟩


/-- The SAME complete successful source call now has the full original
M BODY in both unrestricted columns, including its actual exchange. -/
theorem election_AV_unrestricted_M_ENTIRE_complete_actual_SOURCE_level_BOTH_original_M_BODY_sources
    (bound level : Nat) (positive : 0<level) (within : level≤bound)
    (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (domain : ElectionAVNetworkLevelStoreDomain bound 0 native)
    (result : ElectionAVBlockTermValues ElectionAVSourceCycleDual)
    (done : electionAVSourceBlockLevel bound level (electionAVNetworkCycleXStock bound (electionBlockTreeActualRootedArticulationSource bound) none)
      (electionAVOriginalGraphPortStore bound native)=some result) :
    ElectionAVUnrestrictedRootedDualModels bound level result.multiedge (electionMOriginalLiteralBareMultiedgeBodyDual bound) := by
  have sourceDomain:=(election_AV_original_graph_ports_ENTIRE_actual_retained_domain_and_positive_EXP_inputs_DERIVED bound native domain).1
  obtain ⟨fields,read⟩:=(sourceDomain level).mpr ⟨positive,within⟩
  have readX:=election_AV_unrestricted_rooted_ENTIRE_default_source_X_lookup bound level positive within
  obtain ⟨mc,md,cRun,dRun,pgood⟩:=election_AV_unrestricted_M_ENTIRE_actual_complete_PGOOD_BOTH_original_BODY_columns bound level positive native domain fields read
  obtain ⟨exponent,packet,pRun,twoRun,exchange⟩:=election_AV_unrestricted_M_ENTIRE_complete_actual_exchange_BOTH_original_BODY_columns bound level positive native domain
  obtain ⟨hc,hd,hp,two,ring,cDone,dDone,pDone,tDone,rDone,literal⟩:=
    election_block_source_ENTIRE_successful_COMPLETE_level_HAS_all_actual_schedule_witnesses_and_literal_FIVE_outputs bound level _ _ _ fields readX read result done
  have cWhole:electionAVSourceBlockMsetRun bound level .cc (electionAVOriginalGraphPortStore bound native)=some (electionRationalCycleExp0 bound hc):=by
    rw [electionAVSourceBlockMsetRun]
    change (electionAVSourceBlockExponentRun bound .cc level (electionAVOriginalGraphPortStore bound native) (bound/level)).bind _=some _
    rw [cDone];rfl
  have dWhole:electionAVSourceBlockMsetRun bound level .dd (electionAVOriginalGraphPortStore bound native)=some (electionRationalCycleExp0 bound hd):=by
    rw [electionAVSourceBlockMsetRun]
    change (electionAVSourceBlockExponentRun bound .dd level (electionAVOriginalGraphPortStore bound native) (bound/level)).bind _=some _
    rw [dDone];rfl
  have cSame:mc=electionRationalCycleExp0 bound hc:=Option.some.inj (cRun.symm.trans cWhole)
  have dSame:md=electionRationalCycleExp0 bound hd:=Option.some.inj (dRun.symm.trans dWhole)
  have pSame:exponent=hp:=Option.some.inj (pRun.symm.trans pDone)
  have twoSame:packet=two:=Option.some.inj (twoRun.symm.trans tDone)
  have ops:=election_AV_unrestricted_rooted_ENTIRE_ALL_dual_operations bound level positive
  have xd:ElectionAVUnrestrictedRootedDualModels bound level
      (electionRationalCycleAdams bound (electionBlockTreeActualRootedArticulationSource bound) level,electionRationalCycleOne)
      (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne):=
    ⟨fun observe=>by simpa only [Nat.one_mul] using (election_AV_unrestricted_rooted_ENTIRE_boundary bound 1 level positive (by omega) (by omega) observe).symm,
     fun observe=>(election_AV_unrestricted_rooted_ENTIRE_one bound level observe).symm⟩
  rw [literal,←cSame,←dSame,←pSame,←twoSame]
  exact ops.scale _ _ (ops.add _ _ _ _ (ops.mul _ _ _ _ (ops.mul _ _ _ _ xd xd) pgood) (.cons exchange .nil)) (mkRat 1 2)

/-- All five ACTUAL source outputs at level1 have their independent
original BODY meanings, including the complete signed total formula. -/
theorem election_AV_unrestricted_total_ENTIRE_complete_actual_SOURCE_level_ONE_BOTH_original_B_BODY_sources
    (bound : Nat) (positive : 0<bound)
    (native : ElectionAVNetworkLevelStore ElectionAVSourcePolynomialDual) (domain : ElectionAVNetworkLevelStoreDomain bound 0 native)
    (result : ElectionAVBlockTermValues ElectionAVSourceCycleDual)
    (done : electionAVSourceBlockLevel bound 1 (electionAVNetworkCycleXStock bound (electionBlockTreeActualRootedArticulationSource bound) none)
      (electionAVOriginalGraphPortStore bound native)=some result) :
    ElectionAVUnrestrictedRootedDualModels bound 1 result.total (electionBOriginalLiteralBareTotalBodyDual bound) := by
  have sourceDomain:=(election_AV_original_graph_ports_ENTIRE_actual_retained_domain_and_positive_EXP_inputs_DERIVED bound native domain).1
  obtain ⟨fields,read⟩:=(sourceDomain 1).mpr ⟨by omega,positive⟩
  have readX:=election_AV_unrestricted_rooted_ENTIRE_default_source_X_lookup bound 1 (by omega) positive
  have total:=election_block_source_ENTIRE_successful_COMPLETE_level_actual_total_IS_actual_link_PLUS_ring_PLUS_M_MINUS_RM bound 1 _ _ _ fields readX read result done
  have link:=election_AV_unrestricted_rooted_ENTIRE_actual_COMPLETE_source_LINK_BOTH_original_BODY_columns bound 1 (by omega) positive _ sourceDomain result done
  have ring:=election_AV_unrestricted_ring_ENTIRE_complete_actual_BLOCK_level_ONE_R_BOTH_original_BODY_sources bound positive native domain result done
  have multiedge:=election_AV_unrestricted_M_ENTIRE_complete_actual_SOURCE_level_BOTH_original_M_BODY_sources bound 1 (by omega) positive native domain result done
  have incidence:=election_AV_unrestricted_incidence_ENTIRE_complete_actual_SOURCE_level_BOTH_original_RM_BODY_sources bound 1 (by omega) positive native domain result done
  have ops:=election_AV_unrestricted_rooted_ENTIRE_ALL_dual_operations bound 1 (by omega)
  rw [total]
  exact ops.add _ _ _ _ link (.cons ring (.cons multiedge (.cons (ops.scale _ _ incidence (-1)) .nil)))

/-- Whole actual numeric default caller, its level1 total and BOTH
returned dictionaries now have the independent original whole B
graph source under the SAME fixed articulation substitution. -/
theorem election_AV_unrestricted_total_ENTIRE_genuine_original_input_WHOLE_raw_DEFAULT_BLOCK_BOTH_OUT_PRIME_original_WHOLE_GRAPH_source_degree_getters
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) (positive : 0<bound) :
    let source:=electionBlockTreeActualRootedArticulationSource bound
    let rooted:=electionAVCycleDegreeVector bound source
    ∃ out result,electionAVLiteralMixedDefaultBlockLevels env (electionAVRationalArray rooted)=some (electionAVRationalBlockStore out) ∧
      ElectionAVBlockOutputDomain bound 0 out ∧ out 1=some result ∧
      electionAVLiteralMixedDefaultBlockReturnedColumns env (electionAVRationalArray rooted)=some
        (fun level=>(electionAVBlockOutputColumn false out level).map electionAVRationalArray,
         fun level=>(electionAVBlockOutputColumn true out level).map electionAVRationalArray) ∧
      ∀ pointed n,n≤bound→
        electionAVMixedRead (electionAVSourceDualColumn pointed (electionAVRationalDual result.total)) n=
          .inr (electionAVCycleDegreeSeries (electionBOriginalWholeTotalSource pointed bound) n) := by
  dsimp only
  obtain ⟨native,out,expected,nDone,counts,rawDone,sRun,nOut,sOut,models,columns,getters⟩:=
    election_AV_original_graph_ports_ENTIRE_actual_genuine_rooted_NETWORK_TO_WHOLE_raw_BLOCK_ALL_five_original_PORT_degree_getters env bound
  have nDomain:ElectionAVNetworkLevelStoreDomain bound 0 native:=by
    obtain ⟨counted,done,domain,_⟩:=election_AV_network_genuine_ENTIRE_original_rooted_SOURCE_VECTOR_actual_NETWORK_LEVELS_computes_original_graph_counts bound
    have same:native=counted:=congrArg Prod.snd (Option.some.inj (nDone.symm.trans done))
    exact same.symm ▸ domain
  obtain ⟨result,present⟩:=(nOut 1).mpr ⟨by omega,positive⟩
  have related:=models 1
  unfold electionAVRationalBlockStore at related
  rw [present] at related
  cases found:expected 1 with
  | none=>rw [found] at related;cases related
  | some counted=>
    rw [found] at related
    have called:=election_RM_production_ENTIRE_actual_descending_SOURCE_retained_outputs_HAVE_same_COMPLETE_level_call bound _
      (electionAVOriginalGraphPortStore bound native) bound expected sRun 1 counted found
    have total:=election_AV_unrestricted_total_ENTIRE_complete_actual_SOURCE_level_ONE_BOTH_original_B_BODY_sources
      bound positive native nDomain counted called
    refine ⟨out,result,rawDone,nOut,present,columns,?_⟩
    intro pointed n within
    have nativeRead:=related.2.2.2.2 pointed n within
    have sourceRead:electionAVCycleDegreeSeries (electionAVSourceDualColumn pointed counted.total) n=
        electionAVCycleDegreeSeries (electionBOriginalWholeTotalSource pointed bound) n:=by
      cases pointed with
      | false=>exact (total.1 _).trans (election_AV_unrestricted_ring_ENTIRE_level_ONE_source_IS_COMPOSE bound _ _)
      | true=>exact (total.2 _).trans (election_AV_unrestricted_ring_ENTIRE_level_ONE_source_IS_COMPOSE bound _ _)
    exact nativeRead.trans (congrArg Sum.inr sourceRead)

theorem election_AV_unrestricted_M_ENTIRE_genuine_original_input_WHOLE_raw_BLOCK_M_BOTH_original_GRAPH_source_degree_getters
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) :
    let source:=electionBlockTreeActualRootedArticulationSource bound
    let rooted:=electionAVCycleDegreeVector bound source
    ∃ out,electionAVLiteralMixedDefaultBlockLevels env (electionAVRationalArray rooted)=some (electionAVRationalBlockStore out) ∧
      ElectionAVBlockOutputDomain bound 0 out ∧
      ∀ level result,out level=some result→∃ _positive : 0<level,∀ pointed n,n≤bound→
        electionAVMixedRead (electionAVSourceDualColumn pointed (electionAVRationalDual result.multiedge)) n=
          .inr (electionAVCycleDegreeSeries (electionAVUnrestrictedRootedLevelSource bound level
            (electionAVSourceDualColumn pointed (electionMOriginalLiteralBareMultiedgeBodyDual bound))) n) := by
  dsimp only
  obtain ⟨native,out,expected,nDone,counts,rawDone,sRun,nOut,sOut,models,columns,getters⟩:=
    election_AV_original_graph_ports_ENTIRE_actual_genuine_rooted_NETWORK_TO_WHOLE_raw_BLOCK_ALL_five_original_PORT_degree_getters env bound
  have nDomain:ElectionAVNetworkLevelStoreDomain bound 0 native:=by
    obtain ⟨counted,done,domain,_⟩:=election_AV_network_genuine_ENTIRE_original_rooted_SOURCE_VECTOR_actual_NETWORK_LEVELS_computes_original_graph_counts bound
    have same:native=counted:=congrArg Prod.snd (Option.some.inj (nDone.symm.trans done))
    exact same.symm ▸ domain
  refine ⟨out,rawDone,nOut,?_⟩
  intro level result present
  have limits:=(nOut level).mp ⟨result,present⟩
  have related:=models level
  unfold electionAVRationalBlockStore at related
  rw [present] at related
  cases found:expected level with
  | none=>rw [found] at related;cases related
  | some counted=>
    rw [found] at related
    have called:=election_RM_production_ENTIRE_actual_descending_SOURCE_retained_outputs_HAVE_same_COMPLETE_level_call bound _
      (electionAVOriginalGraphPortStore bound native) bound expected sRun level counted found
    have multiedge:=election_AV_unrestricted_M_ENTIRE_complete_actual_SOURCE_level_BOTH_original_M_BODY_sources
      bound level limits.1 limits.2 native nDomain counted called
    refine ⟨limits.1,?_⟩
    intro pointed n within
    have nativeRead:=related.2.2.1 pointed n within
    have sourceRead:electionAVCycleDegreeSeries (electionAVSourceDualColumn pointed counted.multiedge) n=
        electionAVCycleDegreeSeries (electionAVUnrestrictedRootedLevelSource bound level
          (electionAVSourceDualColumn pointed (electionMOriginalLiteralBareMultiedgeBodyDual bound))) n:=by
      cases pointed with
      | false=>exact multiedge.1 _
      | true=>exact multiedge.2 _
    exact nativeRead.trans (congrArg Sum.inr sourceRead)

end


section
open Classical

def electionAVOriginalSupportIso {V W : Type} {E : V→V→Prop} {F : W→W→Prop}
    (iso : GraphIso E F) : GraphIso (UndirectedSupport E) (UndirectedSupport F) where
  forward:=iso.forward
  backward:=iso.backward
  left_inverse:=iso.left_inverse
  right_inverse:=iso.right_inverse
  edge_iff:=by
    intro a b
    exact and_congr ⟨(fun neq same=>neq (iso_injective iso same)),(fun neq same=>neq (congrArg iso.forward same))⟩
      (or_congr (iso.edge_iff a b) (iso.edge_iff b a))

theorem election_AV_orbits_ENTIRE_original_support_inseparability_transport
    {V W : Type} {E : V→V→Prop} {F : W→W→Prop} (iso : GraphIso E F) {a b : V}
    (pair : SupportInseparable E a b) : SupportInseparable F (iso.forward a) (iso.forward b) := by
  intro x xa xb
  have old:=pair (iso.backward x)
    (fun same=>xa ((iso.right_inverse x).symm.trans (congrArg iso.forward same)))
    (fun same=>xb ((iso.right_inverse x).symm.trans (congrArg iso.forward same)))
  have moved:=(iso_reach_iff ((electionAVOriginalSupportIso iso).deleted (iso.backward x))).mp old
  change Reach (deleteVertex (UndirectedSupport F) (iso.forward (iso.backward x))) (iso.forward a) (iso.forward b) at moved
  simpa only [iso.right_inverse] using moved

theorem election_AV_orbits_ENTIRE_original_actual_support_BLOCK_transport
    {V W : Type} {E : V→V→Prop} {F : W→W→Prop} (iso : GraphIso E F) {B : V→Prop}
    (block : SupportBlock E B) : SupportBlock F (fun w=>B (iso.backward w)) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨a,member⟩:=block.1
    exact ⟨iso.forward a,by simpa only [iso.left_inverse] using member⟩
  · intro a b first second
    have moved:=election_AV_orbits_ENTIRE_original_support_inseparability_transport iso
      (block.2.1 _ _ first second)
    simpa only [iso.right_inverse] using moved
  · intro w compatible
    apply block.2.2
    intro b member
    have target:=compatible (iso.forward b) (by simpa only [iso.left_inverse] using member)
    have moved:=election_AV_orbits_ENTIRE_original_support_inseparability_transport iso.symm target
    simpa only [GraphIso.symm,iso.left_inverse] using moved

def electionAVOriginalMarkedGraphTransport {V : Type} (vertices : FiniteListing V)
    (labels : LabelIso V V) (graph : ElectionBlockTreeOriginalMarkedGraph V) : ElectionBlockTreeOriginalMarkedGraph V :=
  ⟨⟨transportedRelation labels graph.fst.val,
    (fun v=>graph.fst.property.1 (labels.backward v)),
    graph_iso_strong (transportedRelationIso labels graph.fst.val) graph.fst.property.2.1,
    (finite_strong_election_mode_iso vertices vertices .every (transportedRelationIso labels graph.fst.val)
      graph.fst.property.2.1).mp graph.fst.property.2.2⟩,
    ⟨(fun v=>graph.snd.val (labels.backward v)),
      election_AV_orbits_ENTIRE_original_actual_support_BLOCK_transport (transportedRelationIso labels graph.fst.val) graph.snd.property.1,by
        obtain ⟨a,b,first,second,different⟩:=graph.snd.property.2
        exact ⟨labels.forward a,labels.forward b,by simpa only [labels.left_inverse] using first,by simpa only [labels.left_inverse] using second,
          fun same=>different ((labels.left_inverse a).symm.trans ((congrArg labels.backward same).trans (labels.left_inverse b)))⟩⟩⟩

def electionAVOriginalMarkedGraphAction {V : Type} (vertices : FiniteListing V) :
    FiniteGroupAction (LabelIso V V) (ElectionBlockTreeOriginalMarkedGraph V) where
  one := (labelIsoPointAction V).one
  multiply := (labelIsoPointAction V).multiply
  inverse := (labelIsoPointAction V).inverse
  one_multiply := (labelIsoPointAction V).one_multiply
  multiply_one := (labelIsoPointAction V).multiply_one
  multiply_assoc := (labelIsoPointAction V).multiply_assoc
  inverse_multiply := (labelIsoPointAction V).inverse_multiply
  multiply_inverse := (labelIsoPointAction V).multiply_inverse
  act:=electionAVOriginalMarkedGraphTransport vertices
  one_act:=fun graph=>election_block_tree_ENTIRE_original_marked_graph_ext _ graph rfl rfl
  multiply_act:=fun _ _ _graph=>election_block_tree_ENTIRE_original_marked_graph_ext _ _ rfl rfl

theorem election_AV_orbits_ENTIRE_original_marked_graph_action_FIXED_IFF_physical_fixed
    {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) (graph : ElectionBlockTreeOriginalMarkedGraph V) :
    (electionAVOriginalMarkedGraphAction vertices).act labels graph=graph ↔
      PermutationInvariant labels graph.fst.val ∧ ∀ v,graph.snd.val v↔graph.snd.val (labels.forward v) := by
  constructor
  · intro same
    have edges:=congrArg (fun g=>g.fst.val) same
    have blocks:=congrArg (fun g=>g.snd.val) same
    refine ⟨(election_relation_ENTIRE_invariant_iff_transport_fixed labels graph.fst.val).mpr edges,?_⟩
    intro v
    have atForward:=congrFun blocks (labels.forward v)
    change graph.snd.val (labels.backward (labels.forward v))=graph.snd.val (labels.forward v) at atForward
    rw [labels.left_inverse] at atForward
    exact Iff.of_eq atForward
  · intro fixed
    apply election_block_tree_ENTIRE_original_marked_graph_ext
    · exact (election_relation_ENTIRE_invariant_iff_transport_fixed labels graph.fst.val).mp fixed.1
    · funext v
      apply propext
      have back:=fixed.2 (labels.backward v)
      rw [labels.right_inverse] at back
      exact back

def electionAVOriginalMarkedGraphFixedLabels {V : Type} (vertices : FiniteListing V) (labels : LabelIso V V) :
    LabelIso {graph : ElectionBlockTreeOriginalMarkedGraph V // (electionAVOriginalMarkedGraphAction vertices).act labels graph=graph}
      (ElectionBlockTreeOriginalFixedMarkedGraph labels) where
  forward graph:=⟨graph.val,(election_AV_orbits_ENTIRE_original_marked_graph_action_FIXED_IFF_physical_fixed vertices labels graph.val).mp graph.property⟩
  backward graph:=⟨graph.val,(election_AV_orbits_ENTIRE_original_marked_graph_action_FIXED_IFF_physical_fixed vertices labels graph.val).mpr graph.property⟩
  left_inverse _:=Subtype.ext rfl
  right_inverse _:=Subtype.ext rfl

noncomputable def electionAVOriginalMarkedGraphOrbitCount {V : Type} (vertices : FiniteListing V) : Nat :=
  (groupActionOrbitListing (electionAVOriginalMarkedGraphAction vertices) (electionBlockTreeOriginalMarkedGraphListing vertices)).elements.length

theorem election_AV_orbits_ENTIRE_original_marked_graph_ALL_fixed_counts_SUM_IS_actual_ORBIT_count
    {V : Type} (vertices : FiniteListing V) :
    ((labelIsoListing vertices).elements.map (fun labels=>
      finiteCardinality ⟨electionBlockTreeOriginalFixedMarkedGraphListing vertices labels⟩)).sum=
      electionAVOriginalMarkedGraphOrbitCount vertices*Factorial vertices.elements.length := by
  have total:=finite_group_burnside_sum (electionAVOriginalMarkedGraphAction vertices) (labelIsoListing vertices)
    (electionBlockTreeOriginalMarkedGraphListing vertices)
  rw [label_iso_listing_factorial] at total
  refine Eq.trans ?_ total
  apply congrArg List.sum
  apply List.map_congr_left
  intro labels _
  rw [cardinality_from_listing _ (electionBlockTreeOriginalFixedMarkedGraphListing vertices labels)]
  let iso:=electionAVOriginalMarkedGraphFixedLabels vertices labels
  exact (bijection_listing_length _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse).symm

theorem election_AV_degree_ENTIRE_complete_KEYS_sum_IS_exact_degree_partition_sum
    (bound n : Nat) (within : n≤bound) (weight : List Nat→Rat) :
    ((electionRationalCycleCompleteKeys bound).map (fun word=>weight word*(if word.sum=n then 1 else 0))).sum=
      ((pythonPartsSource n).map weight).sum := by
  unfold electionRationalCycleCompleteKeys
  rw [List.map_flatMap,rational_sum_flat_map]
  have rows:∀ d,d∈List.range (bound+1)→
      ((pythonPartsSource d).map (fun word=>weight word*(if word.sum=n then 1 else 0))).sum=
        if d=n then ((pythonPartsSource n).map weight).sum else 0:=by
    intro d _
    by_cases same:d=n
    · subst d
      rw [ite_eq_left rfl]
      apply congrArg List.sum
      apply List.map_congr_left
      intro word member
      rw [((python_parts_source_support_iff n word).mp member).1,ite_eq_left rfl,Rat.mul_one]
    · rw [ite_eq_right same]
      have zero:∀ word,word∈pythonPartsSource d→weight word*(if word.sum=n then 1 else 0)=0:=by
        intro word member
        rw [((python_parts_source_support_iff d word).mp member).1,ite_eq_right same,Rat.mul_zero]
      exact election_sparse_rational_ENTIRE_sum_zero _ _ zero
  rw [congrArg List.sum (List.map_congr_left rows)]
  exact election_sparse_rational_ENTIRE_sum_single _ (List.nodup_range) n (List.mem_range.mpr (by omega)) _

theorem election_AV_degree_ENTIRE_original_sparse_source_IS_complete_CYCLE_PARTITION_sum
    (bound n : Nat) (within : n≤bound) (table : ElectionRationalCycleTable)
    (unique : electionRationalCycleUnique table) (ordered : ElectionRationalCycleOrdered table)
    (positive : ElectionRationalCyclePositiveKeys table) (bounded : ElectionRationalCycleBounded bound table) :
    electionAVCycleDegreeSeries table n=
      ((oeisArithmeticCyclePartitionListing n).elements.map (fun partition=>
        electionRationalCycleGet table (unrestrictedCycleProfileWord (cyclePartitionNumericProfile n partition)))).sum := by
  have complete:=election_rational_cycle_ENTIRE_complete_keys_observation bound table unique ordered positive bounded
    (fun word=>if word.sum=n then 1 else 0)
  refine complete.trans ((election_AV_degree_ENTIRE_complete_KEYS_sum_IS_exact_degree_partition_sum bound n within _).trans ?_)
  have moved:=weighted_sum_relabel_rational (pythonPartsWordListing n) (oeisArithmeticCyclePartitionListing n)
    (pythonPartsCyclePartitionLabels n) (fun word=>electionRationalCycleGet table word.val)
    (fun partition=>electionRationalCycleGet table (unrestrictedCycleProfileWord (cyclePartitionNumericProfile n partition)))
    (fun word=>congrArg (electionRationalCycleGet table) (python_parts_cycle_partition_word_roundtrip n word.val word.property).symm)
  change ((pythonPartsSource n).attach.map (fun word=>electionRationalCycleGet table word.val)).sum=_ at moved
  rw [List.attach_map_val] at moved
  exact moved

theorem election_AV_degree_ENTIRE_fixed_count_OVER_centralizer_IS_full_class_fraction
    (profile : NumericCycleProfile) (count : Nat) :
    mkRat (count : Int) (numericCycleCentralizerFactor profile)=
      mkRat ((arithmeticCycleClassWeight profile*count : Nat) : Int) (Factorial (numericCycleProfileWeight profile)) := by
  have centralizer:=Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile)
  have exactWeight:arithmeticCycleClassWeight profile*numericCycleCentralizerFactor profile=Factorial (numericCycleProfileWeight profile):=
    Nat.div_mul_cancel (arithmetic_cycle_class_weight_divisibility profile)
  apply (Rat.mkRat_eq_iff centralizer (factorial_nonzero _)).mpr
  rw [←exactWeight,Int.natCast_mul,Int.natCast_mul]
  exact (Int.mul_assoc _ _ _).symm.trans
    (congrArg (fun value:Int=>value*(numericCycleCentralizerFactor profile:Int)) (Int.mul_comm _ _))

theorem election_AV_degree_ENTIRE_original_WHOLE_B_BOTH_columns_IS_complete_original_GRAPH_class_average
    (pointed : Bool) (bound n : Nat) (within : n≤bound) :
    electionAVCycleDegreeSeries (electionBOriginalWholeTotalSource pointed bound) n=
      mkRat (((oeisArithmeticCyclePartitionListing n).elements.map (fun partition=>
        arithmeticCycleClassWeight (cyclePartitionNumericProfile n partition)*
          electionBOriginalWholeBlockNumericSourceCount pointed (cyclePartitionNumericProfile n partition))).sum : Int) (Factorial n) := by
  let table:=electionBOriginalWholeBlockCountSpecificationSource pointed bound
  have same:=election_B_rooted_ENTIRE_actual_literal_TOTAL_BOTH_ARTICULATION_columns_ARE_independent_original_WHOLE_GRAPH_sources_ALL_N_WORDS
    pointed bound (fun word=>if word.sum=n then 1 else 0)
  have projected:=election_AV_degree_ENTIRE_original_sparse_source_IS_complete_CYCLE_PARTITION_sum bound n within table
    (election_rational_cycle_ENTIRE_compose_unique bound _ _) (election_rational_cycle_ENTIRE_compose_ordered bound _ _)
    (election_rational_cycle_ENTIRE_compose_positive_keys bound _ _
      (election_rmt_sparse_ENTIRE_native_component_positive_keys bound _)
      (election_rmt_output_ENTIRE_actual_ARTICULATION_positive_keys bound))
    (election_rational_cycle_ENTIRE_compose_bounded bound _ _)
  refine same.trans (projected.trans ?_)
  have combine:=sum_mk_rat_common_den (oeisArithmeticCyclePartitionListing n).elements
    (fun partition=>((arithmeticCycleClassWeight (cyclePartitionNumericProfile n partition)*
      electionBOriginalWholeBlockNumericSourceCount pointed (cyclePartitionNumericProfile n partition):Nat):Int))
    (Factorial n) (factorial_nonzero n)
  rw [sum_map_nat_cast] at combine
  refine Eq.trans ?_ combine.symm
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  have getter:=election_B_source_ENTIRE_BOTH_independent_original_WHOLE_count_SPECIFICATION_ALL_profile_getters_ARE_full_original_GRAPH_counts_EVERY_N
    pointed bound (cyclePartitionNumericProfile n partition)
  rw [cycle_partition_numeric_profile_weight,ite_eq_left within] at getter
  refine getter.trans ?_
  have cell:=election_AV_degree_ENTIRE_fixed_count_OVER_centralizer_IS_full_class_fraction
    (cyclePartitionNumericProfile n partition) (electionBOriginalWholeBlockNumericSourceCount pointed (cyclePartitionNumericProfile n partition))
  rw [cycle_partition_numeric_profile_weight] at cell
  exact cell

theorem election_AV_orbits_ENTIRE_original_WHOLE_B_complete_class_numerator_COUNTS_actual_MARKED_GRAPH_orbits
    {V : Type} (vertices : FiniteListing V) :
    ((oeisArithmeticCyclePartitionListing vertices.elements.length).elements.map (fun partition=>
      arithmeticCycleClassWeight (cyclePartitionNumericProfile vertices.elements.length partition)*
        electionBOriginalWholeBlockNumericSourceCount false (cyclePartitionNumericProfile vertices.elements.length partition))).sum=
      electionAVOriginalMarkedGraphOrbitCount vertices*Factorial vertices.elements.length := by
  have regroup:=election_AV_loops_ENTIRE_original_permutation_class_regrouping_ALL_natural_weights vertices
    (fun partition=>electionBOriginalWholeBlockNumericSourceCount false (cyclePartitionNumericProfile vertices.elements.length partition))
  refine regroup.symm.trans (Eq.trans ?_
    (election_AV_orbits_ENTIRE_original_marked_graph_ALL_fixed_counts_SUM_IS_actual_ORBIT_count vertices))
  apply congrArg List.sum
  apply List.map_congr_left
  intro labels _
  exact election_B_source_ENTIRE_BOTH_original_WHOLE_count_SPECIFICATION_numeric_counters_ARE_full_original_PHYSICAL_GRAPH_counts false vertices labels

theorem election_AV_degree_ENTIRE_original_WHOLE_B_scalar_coefficient_IS_true_MARKED_GRAPH_orbit_count
    {V : Type} (vertices : FiniteListing V) (bound : Nat) (within : vertices.elements.length≤bound) :
    electionAVCycleDegreeSeries (electionBOriginalWholeTotalSource false bound) vertices.elements.length=
      (electionAVOriginalMarkedGraphOrbitCount vertices : Rat) := by
  rw [election_AV_degree_ENTIRE_original_WHOLE_B_BOTH_columns_IS_complete_original_GRAPH_class_average false bound _ within,
    election_AV_orbits_ENTIRE_original_WHOLE_B_complete_class_numerator_COUNTS_actual_MARKED_GRAPH_orbits,Int.natCast_mul]
  have cancel:=Rat.mkRat_mul_right (n:=(electionAVOriginalMarkedGraphOrbitCount vertices:Int))
    (d:=1) (factorial_nonzero vertices.elements.length)
  simpa only [Nat.one_mul,mk_rat_integer,Rat.intCast_natCast] using cancel

theorem election_AV_orbits_ENTIRE_original_marked_graph_action_ORBITS_IFF_full_marked_GRAPH_ISO
    {V : Type} (vertices : FiniteListing V) (first second : ElectionBlockTreeOriginalMarkedGraph V) :
    (∃ labels,(electionAVOriginalMarkedGraphAction vertices).act labels first=second) ↔
      ∃ iso : GraphIso first.fst.val second.fst.val,∀ v,first.snd.val v↔second.snd.val (iso.forward v) := by
  constructor
  · rintro ⟨labels,same⟩
    have edges:=congrArg (fun g=>g.fst.val) same
    have blocks:=congrArg (fun g=>g.snd.val) same
    refine ⟨{
      forward:=labels.forward
      backward:=labels.backward
      left_inverse:=labels.left_inverse
      right_inverse:=labels.right_inverse
      edge_iff:=?_},?_⟩
    · intro a b
      rw [←edges]
      exact (transportedRelationIso labels first.fst.val).edge_iff a b
    · intro v
      have atForward:=congrFun blocks (labels.forward v)
      change first.snd.val (labels.backward (labels.forward v))=second.snd.val (labels.forward v) at atForward
      rw [labels.left_inverse] at atForward
      exact Iff.of_eq atForward
  · rintro ⟨iso,blocks⟩
    let labels:LabelIso V V:=⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩
    refine ⟨labels,election_block_tree_ENTIRE_original_marked_graph_ext _ second ?_ ?_⟩
    · funext a b
      exact propext (iso.symm.edge_iff a b).symm
    · funext v
      have old:=blocks (iso.backward v)
      rw [iso.right_inverse] at old
      exact propext old

theorem election_AV_orbits_ENTIRE_actual_original_BLOCK_owner_TRANSPORT
    {V W : Type} {E : V→V→Prop} {F : W→W→Prop} (iso : GraphIso E F)
    (strong : Strong E) (targetStrong : Strong F) {B : V→Prop} {C : W→Prop}
    (block : SupportBlock E B) (targetBlock : SupportBlock F C)
    (blocks : ∀ v,B v↔C (iso.forward v)) (v : V) :
    (electionOriginalBlockOwner targetStrong targetBlock (iso.forward v)).val=
      iso.forward (electionOriginalBlockOwner strong block v).val := by
  by_cases member:B v
  · have target:= (blocks v).mp member
    simp only [electionOriginalBlockOwner,dite_eq_left member,dite_eq_left target]
  · have target:¬C (iso.forward v):=fun present=>member ((blocks v).mpr present)
    obtain ⟨u,sender,exit⟩:=election_block_tree_ENTIRE_original_attachment_HAS_actual_boundary strong block ⟨v,member⟩
    have targetU:¬C (iso.forward u):=fun present=>sender.1 ((blocks u).mpr present)
    have connected:Reach (inside (UndirectedSupport F) (fun w=>¬C w)) (iso.forward v) (iso.forward u):=by
      apply reach_map iso.forward _ sender.2
      intro a b edge
      exact ⟨(fun present=>edge.1 ((blocks a).mpr present)),
        (fun present=>edge.2.1 ((blocks b).mpr present)),
        ((electionAVOriginalSupportIso iso).edge_iff a b).mp edge.2.2⟩
    let root:=electionOriginalBlockAttachmentRoot strong block ⟨v,member⟩
    have targetRoot:C (iso.forward root.val):=(blocks root.val).mp root.property
    have boundary:UndirectedSupport F (iso.forward u) (iso.forward root.val):=
      ⟨(fun same=>targetU (same ▸ targetRoot)),Or.inl ((iso.edge_iff _ _).mp exit)⟩
    have constant:=election_block_tree_ENTIRE_original_attachment_constant_on_outside_component targetStrong targetBlock
      ⟨iso.forward v,target⟩ ⟨iso.forward u,targetU⟩ connected
    have terminal:=election_block_tree_ENTIRE_original_EVERY_boundary_IS_attachment targetStrong targetBlock
      ⟨iso.forward u,targetU⟩ ⟨iso.forward root.val,targetRoot⟩ boundary
    simp only [electionOriginalBlockOwner,dite_eq_right member,dite_eq_right target]
    exact congrArg Subtype.val (constant.trans terminal)

/-- The protected graph domain reads the original block and actual canonical
attachment owner; it is independent of a permutation or source representation. -/
def ElectionAVOriginalProtectedMarkedGraphDomain {P U : Type}
    (graph : ElectionBlockTreeOriginalMarkedGraph (Sum P U)) : Prop :=
  (∀ p,graph.snd.val (Sum.inl p)) ∧ ∀ u p,
    (electionOriginalBlockOwner graph.fst.property.2.1 graph.snd.property.1 (Sum.inr u)).val≠Sum.inl p

theorem election_AV_orbits_ENTIRE_original_protected_GRAPH_domain_preserved_BY_literal_relabeling
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) (labels : LabelIso U U)
    (graph : ElectionBlockTreeOriginalMarkedGraph (Sum P U)) (domain : ElectionAVOriginalProtectedMarkedGraphDomain graph) :
    ElectionAVOriginalProtectedMarkedGraphDomain
      (electionAVOriginalMarkedGraphTransport (sumListing guards vertices) (electionNetworkProtectedAction labels) graph) := by
  refine ⟨domain.1,?_⟩
  intro u p same
  let target:=electionAVOriginalMarkedGraphTransport (sumListing guards vertices) (electionNetworkProtectedAction labels) graph
  have natural:=election_AV_orbits_ENTIRE_actual_original_BLOCK_owner_TRANSPORT
    (transportedRelationIso (electionNetworkProtectedAction labels) graph.fst.val)
    graph.fst.property.2.1 target.fst.property.2.1 graph.snd.property.1 target.snd.property.1
    (fun v=>by change graph.snd.val v↔graph.snd.val ((electionNetworkProtectedAction labels).backward
      ((electionNetworkProtectedAction labels).forward v));rw [(electionNetworkProtectedAction labels).left_inverse])
    (Sum.inr (labels.backward u))
  change (electionOriginalBlockOwner target.fst.property.2.1 target.snd.property.1
      (Sum.inr (labels.forward (labels.backward u)))).val=
    (electionNetworkProtectedAction labels).forward (electionOriginalBlockOwner graph.fst.property.2.1 graph.snd.property.1
      (Sum.inr (labels.backward u))).val at natural
  rw [labels.right_inverse] at natural
  have mapped:=congrArg (electionNetworkProtectedAction (P:=P) labels).backward (natural.symm.trans same)
  rw [(electionNetworkProtectedAction labels).left_inverse] at mapped
  exact domain.2 (labels.backward u) p mapped

abbrev ElectionAVOriginalProtectedMarkedGraph (P U : Type) :=
  {graph : ElectionBlockTreeOriginalMarkedGraph (Sum P U) // ElectionAVOriginalProtectedMarkedGraphDomain graph}

noncomputable def electionAVOriginalProtectedMarkedGraphListing {P U : Type}
    (guards : FiniteListing P) (vertices : FiniteListing U) : FiniteListing (ElectionAVOriginalProtectedMarkedGraph P U) :=
  subtypeListing (electionBlockTreeOriginalMarkedGraphListing (sumListing guards vertices)) ElectionAVOriginalProtectedMarkedGraphDomain

def electionAVOriginalProtectedMarkedGraphAction {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) :
    FiniteGroupAction (LabelIso U U) (ElectionAVOriginalProtectedMarkedGraph P U) where
  one:=(labelIsoPointAction U).one
  multiply:=(labelIsoPointAction U).multiply
  inverse:=(labelIsoPointAction U).inverse
  one_multiply:=(labelIsoPointAction U).one_multiply
  multiply_one:=(labelIsoPointAction U).multiply_one
  multiply_assoc:=(labelIsoPointAction U).multiply_assoc
  inverse_multiply:=(labelIsoPointAction U).inverse_multiply
  multiply_inverse:=(labelIsoPointAction U).multiply_inverse
  act labels graph:=⟨electionAVOriginalMarkedGraphTransport (sumListing guards vertices) (electionNetworkProtectedAction labels) graph.val,
    election_AV_orbits_ENTIRE_original_protected_GRAPH_domain_preserved_BY_literal_relabeling guards vertices labels graph.val graph.property⟩
  one_act:=fun _=>Subtype.ext (election_block_tree_ENTIRE_original_marked_graph_ext _ _ (by funext a b;cases a <;> cases b <;> rfl)
    (by funext v;cases v <;> rfl))
  multiply_act:=fun _ _ _=>Subtype.ext (election_block_tree_ENTIRE_original_marked_graph_ext _ _
    (by funext a b;cases a <;> cases b <;> rfl) (by funext v;cases v <;> rfl))

def electionAVOriginalProtectedMarkedGraphFixedLabels {P U : Type}
    (guards : FiniteListing P) (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso {graph : ElectionAVOriginalProtectedMarkedGraph P U //
      (electionAVOriginalProtectedMarkedGraphAction guards vertices).act labels graph=graph}
      (ElectionNetworkIntrinsicProtectedFixedGraph guards vertices labels) where
  forward graph:=⟨⟨graph.val.val,
    (election_AV_orbits_ENTIRE_original_marked_graph_action_FIXED_IFF_physical_fixed (sumListing guards vertices)
      (electionNetworkProtectedAction labels) graph.val.val).mp (congrArg Subtype.val graph.property)⟩,graph.val.property⟩
  backward graph:=⟨⟨graph.val.val,graph.property⟩,Subtype.ext
    ((election_AV_orbits_ENTIRE_original_marked_graph_action_FIXED_IFF_physical_fixed (sumListing guards vertices)
      (electionNetworkProtectedAction labels) graph.val.val).mpr graph.val.property)⟩
  left_inverse _:=Subtype.ext rfl
  right_inverse _:=Subtype.ext (Subtype.ext rfl)

noncomputable def electionAVOriginalProtectedMarkedGraphOrbitCount {P U : Type}
    (guards : FiniteListing P) (vertices : FiniteListing U) : Nat :=
  (groupActionOrbitListing (electionAVOriginalProtectedMarkedGraphAction guards vertices)
    (electionAVOriginalProtectedMarkedGraphListing guards vertices)).elements.length

theorem election_AV_orbits_ENTIRE_original_protected_marked_graph_ALL_fixed_counts_SUM_IS_actual_ORBIT_count
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U) :
    ((labelIsoListing vertices).elements.map (fun labels=>
      finiteCardinality ⟨electionNetworkIntrinsicProtectedFixedGraphListing guards vertices labels⟩)).sum=
      electionAVOriginalProtectedMarkedGraphOrbitCount guards vertices*Factorial vertices.elements.length := by
  have total:=finite_group_burnside_sum (electionAVOriginalProtectedMarkedGraphAction guards vertices) (labelIsoListing vertices)
    (electionAVOriginalProtectedMarkedGraphListing guards vertices)
  rw [label_iso_listing_factorial] at total
  refine Eq.trans ?_ total
  apply congrArg List.sum
  apply List.map_congr_left
  intro labels _
  rw [cardinality_from_listing _ (electionNetworkIntrinsicProtectedFixedGraphListing guards vertices labels)]
  let iso:=electionAVOriginalProtectedMarkedGraphFixedLabels guards vertices labels
  exact (bijection_listing_length _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse).symm

theorem election_AV_orbits_ENTIRE_original_WHOLE_Bprime_complete_class_numerator_COUNTS_actual_PROTECTED_GRAPH_orbits
    {V : Type} (vertices : FiniteListing V) :
    ((oeisArithmeticCyclePartitionListing vertices.elements.length).elements.map (fun partition=>
      arithmeticCycleClassWeight (cyclePartitionNumericProfile vertices.elements.length partition)*
        electionBOriginalWholeBlockNumericSourceCount true (cyclePartitionNumericProfile vertices.elements.length partition))).sum=
      electionAVOriginalProtectedMarkedGraphOrbitCount unitListing vertices*Factorial vertices.elements.length := by
  have regroup:=election_AV_loops_ENTIRE_original_permutation_class_regrouping_ALL_natural_weights vertices
    (fun partition=>electionBOriginalWholeBlockNumericSourceCount true (cyclePartitionNumericProfile vertices.elements.length partition))
  refine regroup.symm.trans (Eq.trans ?_
    (election_AV_orbits_ENTIRE_original_protected_marked_graph_ALL_fixed_counts_SUM_IS_actual_ORBIT_count unitListing vertices))
  apply congrArg List.sum
  apply List.map_congr_left
  intro labels _
  exact election_B_source_ENTIRE_BOTH_original_WHOLE_count_SPECIFICATION_numeric_counters_ARE_full_original_PHYSICAL_GRAPH_counts true vertices labels

theorem election_AV_degree_ENTIRE_original_WHOLE_Bprime_scalar_coefficient_IS_true_PROTECTED_GRAPH_orbit_count
    {V : Type} (vertices : FiniteListing V) (bound : Nat) (within : vertices.elements.length≤bound) :
    electionAVCycleDegreeSeries (electionBOriginalWholeTotalSource true bound) vertices.elements.length=
      (electionAVOriginalProtectedMarkedGraphOrbitCount unitListing vertices : Rat) := by
  rw [election_AV_degree_ENTIRE_original_WHOLE_B_BOTH_columns_IS_complete_original_GRAPH_class_average true bound _ within,
    election_AV_orbits_ENTIRE_original_WHOLE_Bprime_complete_class_numerator_COUNTS_actual_PROTECTED_GRAPH_orbits,Int.natCast_mul]
  have cancel:=Rat.mkRat_mul_right (n:=(electionAVOriginalProtectedMarkedGraphOrbitCount unitListing vertices:Int))
    (d:=1) (factorial_nonzero vertices.elements.length)
  simpa only [Nat.one_mul,mk_rat_integer,Rat.intCast_natCast] using cancel

theorem election_AV_orbits_ENTIRE_guard_FIXING_labels_preserve_ORDINARY_population
    {P U : Type} (labels : LabelIso (Sum P U) (Sum P U))
    (fixed : ∀ p,labels.forward (Sum.inl p)=Sum.inl p) (u : U) :
    ∃ v,labels.forward (Sum.inr u)=Sum.inr v := by
  cases image:labels.forward (Sum.inr u) with
  | inl p=>
    have impossible:=label_iso_injective labels (image.trans (fixed p).symm)
    cases impossible
  | inr v=>exact ⟨v,rfl⟩

noncomputable def electionAVOriginalGuardFixingOrdinaryLabels {P U : Type}
    (labels : LabelIso (Sum P U) (Sum P U)) (fixed : ∀ p,labels.forward (Sum.inl p)=Sum.inl p) : LabelIso U U := by
  have backFixed:∀ p,labels.backward (Sum.inl p)=Sum.inl p:=by
    intro p
    exact (labels.left_inverse (Sum.inl p)).symm.trans (congrArg labels.backward (fixed p)) |>.symm
  let forward:=fun u=>Classical.choose (election_AV_orbits_ENTIRE_guard_FIXING_labels_preserve_ORDINARY_population labels fixed u)
  let backward:=fun u=>Classical.choose (election_AV_orbits_ENTIRE_guard_FIXING_labels_preserve_ORDINARY_population labels.symm backFixed u)
  have front:∀ u,labels.forward (Sum.inr u)=Sum.inr (forward u):=fun u=>Classical.choose_spec
    (election_AV_orbits_ENTIRE_guard_FIXING_labels_preserve_ORDINARY_population labels fixed u)
  have back:∀ u,labels.backward (Sum.inr u)=Sum.inr (backward u):=fun u=>Classical.choose_spec
    (election_AV_orbits_ENTIRE_guard_FIXING_labels_preserve_ORDINARY_population labels.symm backFixed u)
  exact ⟨forward,backward,
    (fun u=>Sum.inr.inj ((back (forward u)).symm.trans ((congrArg labels.backward (front u).symm).trans (labels.left_inverse (Sum.inr u))))),
    (fun u=>Sum.inr.inj ((front (backward u)).symm.trans ((congrArg labels.forward (back u).symm).trans (labels.right_inverse (Sum.inr u)))))⟩

theorem election_AV_orbits_ENTIRE_guard_FIXING_labels_ARE_exact_full_PROTECTED_action
    {P U : Type} (labels : LabelIso (Sum P U) (Sum P U)) (fixed : ∀ p,labels.forward (Sum.inl p)=Sum.inl p) :
    electionNetworkProtectedAction (electionAVOriginalGuardFixingOrdinaryLabels labels fixed)=labels := by
  apply label_iso_ext
  intro v
  cases v with
  | inl p=>exact (fixed p).symm
  | inr u=>exact (Classical.choose_spec
      (election_AV_orbits_ENTIRE_guard_FIXING_labels_preserve_ORDINARY_population labels fixed u)).symm

theorem election_AV_orbits_ENTIRE_original_protected_graph_action_ORBITS_IFF_full_guard_FIXING_marked_GRAPH_ISO
    {P U : Type} (guards : FiniteListing P) (vertices : FiniteListing U)
    (first second : ElectionAVOriginalProtectedMarkedGraph P U) :
    (∃ labels,(electionAVOriginalProtectedMarkedGraphAction guards vertices).act labels first=second) ↔
      ∃ iso : GraphIso first.val.fst.val second.val.fst.val,
        (∀ p,iso.forward (Sum.inl p)=Sum.inl p) ∧ ∀ v,first.val.snd.val v↔second.val.snd.val (iso.forward v) := by
  constructor
  · rintro ⟨labels,same⟩
    have marked:=congrArg Subtype.val same
    -- Use the particular physical transport, whose guards are fixed literally.
    have edges:=congrArg (fun g=>g.fst.val) marked
    have blockEquality:=congrArg (fun g=>g.snd.val) marked
    refine ⟨{
      forward:=(electionNetworkProtectedAction labels).forward
      backward:=(electionNetworkProtectedAction labels).backward
      left_inverse:=(electionNetworkProtectedAction labels).left_inverse
      right_inverse:=(electionNetworkProtectedAction labels).right_inverse
      edge_iff:=?_},(fun _=>rfl),?_⟩
    · intro a b
      rw [←edges]
      exact (transportedRelationIso (electionNetworkProtectedAction labels) first.val.fst.val).edge_iff a b
    · intro v
      have atForward:=congrFun blockEquality ((electionNetworkProtectedAction labels).forward v)
      change first.val.snd.val ((electionNetworkProtectedAction labels).backward ((electionNetworkProtectedAction labels).forward v))=
        second.val.snd.val ((electionNetworkProtectedAction labels).forward v) at atForward
      rw [(electionNetworkProtectedAction labels).left_inverse] at atForward
      exact Iff.of_eq atForward
  · rintro ⟨iso,fixed,blocks⟩
    let physical:LabelIso (Sum P U) (Sum P U):=⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩
    let labels:=electionAVOriginalGuardFixingOrdinaryLabels physical fixed
    have full:electionNetworkProtectedAction labels=physical:=
      election_AV_orbits_ENTIRE_guard_FIXING_labels_ARE_exact_full_PROTECTED_action physical fixed
    refine ⟨labels,Subtype.ext ?_⟩
    change electionAVOriginalMarkedGraphTransport (sumListing guards vertices) (electionNetworkProtectedAction labels) first.val=second.val
    rw [full]
    apply election_block_tree_ENTIRE_original_marked_graph_ext
    · funext a b
      exact propext (iso.symm.edge_iff a b).symm
    · funext v
      have old:=blocks (iso.backward v)
      rw [iso.right_inverse] at old
      exact propext old

noncomputable def electionAVOriginalWholeBOrbitCount (pointed : Bool) {V : Type} (vertices : FiniteListing V) : Nat :=
  if pointed then electionAVOriginalProtectedMarkedGraphOrbitCount unitListing vertices
  else electionAVOriginalMarkedGraphOrbitCount vertices

section
attribute [local irreducible] electionBOriginalWholeTotalSource electionAVOriginalMarkedGraphOrbitCount electionAVOriginalProtectedMarkedGraphOrbitCount

theorem election_AV_degree_ENTIRE_original_WHOLE_B_BOTH_degree_INTEGER_getters_ARE_true_original_GRAPH_orbit_counts
    (pointed : Bool) {V : Type} (vertices : FiniteListing V) (bound : Nat) (within : vertices.elements.length≤bound) :
    electionAVCycleDegreeSeries (electionBOriginalWholeTotalSource pointed bound) vertices.elements.length=
      (electionAVOriginalWholeBOrbitCount pointed vertices : Rat) ∧
    (electionAVCycleDegreeSeries (electionBOriginalWholeTotalSource pointed bound) vertices.elements.length).den=1 ∧
    (electionAVCycleDegreeSeries (electionBOriginalWholeTotalSource pointed bound) vertices.elements.length).num=
      (electionAVOriginalWholeBOrbitCount pointed vertices : Int) ∧
    (electionAVCycleDegreeSeries (electionBOriginalWholeTotalSource pointed bound) vertices.elements.length).floor.toNat=
      electionAVOriginalWholeBOrbitCount pointed vertices := by
  have counted:electionAVCycleDegreeSeries (electionBOriginalWholeTotalSource pointed bound) vertices.elements.length=
      (electionAVOriginalWholeBOrbitCount pointed vertices : Rat):=by
    cases pointed <;> simp only [electionAVOriginalWholeBOrbitCount,Bool.false_eq_true,ite_false,ite_true]
    · exact election_AV_degree_ENTIRE_original_WHOLE_B_scalar_coefficient_IS_true_MARKED_GRAPH_orbit_count vertices bound within
    · exact election_AV_degree_ENTIRE_original_WHOLE_Bprime_scalar_coefficient_IS_true_PROTECTED_GRAPH_orbit_count vertices bound within
  refine ⟨counted,?_⟩
  rw [counted,←Rat.intCast_natCast,Rat.den_intCast,Rat.num_intCast,Rat.floor_intCast,Int.toNat_natCast]
  exact ⟨rfl,rfl,rfl⟩

/-- BOTH actual raw out/prime dictionaries now have integral coefficients
counting the full original graph-isomorphism orbits. The rooted input is
still the genuine original source; the public iterative caller is separate. -/
theorem election_AV_orbits_ENTIRE_actual_WHOLE_raw_DEFAULT_BLOCK_BOTH_returned_DICTIONARIES_degree_and_INTEGER_getters_count_original_GRAPH_orbits
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) (positive : 0<bound) :
    let rooted:=electionAVCycleDegreeVector bound (electionBlockTreeActualRootedArticulationSource bound)
    ∃ out result,electionAVLiteralMixedDefaultBlockLevels env (electionAVRationalArray rooted)=some (electionAVRationalBlockStore out) ∧
      ElectionAVBlockOutputDomain bound 0 out ∧ out 1=some result ∧
      electionAVLiteralMixedDefaultBlockReturnedColumns env (electionAVRationalArray rooted)=some
        (fun level=>(electionAVBlockOutputColumn false out level).map electionAVRationalArray,
         fun level=>(electionAVBlockOutputColumn true out level).map electionAVRationalArray) ∧
      ∀ pointed n,n≤bound→
        let count:=electionAVOriginalWholeBOrbitCount pointed (finListing n)
        electionAVMixedRead (electionAVSourceDualColumn pointed (electionAVRationalDual result.total)) n=.inr (count : Rat) ∧
        ((electionAVBlockOutputColumn pointed out 1).map (fun values=>electionAVMixedRead (electionAVRationalArray values) n))=some (.inr (count : Rat)) ∧
        (rationalPolynomialRead (electionAVSourceDualColumn pointed result.total) n).den=1 ∧
        (rationalPolynomialRead (electionAVSourceDualColumn pointed result.total) n).num=(count : Int) ∧
        (rationalPolynomialRead (electionAVSourceDualColumn pointed result.total) n).floor.toNat=count := by
  dsimp only
  obtain ⟨out,result,done,domain,present,columns,getters⟩:=
    election_AV_unrestricted_total_ENTIRE_genuine_original_input_WHOLE_raw_DEFAULT_BLOCK_BOTH_OUT_PRIME_original_WHOLE_GRAPH_source_degree_getters env bound positive
  refine ⟨out,result,done,domain,present,columns,?_⟩
  intro pointed n within
  have count:=election_AV_degree_ENTIRE_original_WHOLE_B_BOTH_degree_INTEGER_getters_ARE_true_original_GRAPH_orbit_counts pointed
    (finListing n) bound (by rw [fin_listing_length];exact within)
  rw [fin_listing_length] at count
  have raw:=(getters pointed n within).trans (congrArg Sum.inr count.1)
  have column:electionAVSourceDualColumn pointed (electionAVRationalDual result.total)=
      electionAVRationalArray (electionAVSourceDualColumn pointed result.total):=by cases pointed <;> rfl
  have rational:rationalPolynomialRead (electionAVSourceDualColumn pointed result.total) n=
      (electionAVOriginalWholeBOrbitCount pointed (finListing n):Rat):=by
    rw [column,election_AV_numeric_dispatch_ENTIRE_read] at raw
    exact Sum.inr.inj raw
  refine ⟨raw,?_,?_,?_,?_⟩
  · unfold electionAVBlockOutputColumn
    rw [present,Option.map_some,Option.map_some]
    cases pointed <;> exact congrArg some raw
  · rw [rational,←Rat.intCast_natCast,Rat.den_intCast]
  · rw [rational,←Rat.intCast_natCast,Rat.num_intCast]
  · rw [rational,←Rat.intCast_natCast,Rat.floor_intCast,Int.toNat_natCast]

end
end


section
open Classical

def ElectionAVRootDeletedSupportConnected {V : Type} (E : V→V→Prop) (root : V) : Prop :=
  ∀ a b,a≠root→b≠root→Reach (deleteVertex (UndirectedSupport E) root) a b

theorem election_AV_rooted_SET_ENTIRE_original_proper_BLOCK_has_vertex_AWAY_from_root
    {V : Type} {B : V→Prop} (proper : ∃ a b,B a∧B b∧a≠b) (root : V) :
    ∃ b,B b∧b≠root := by
  obtain ⟨a,b,first,second,different⟩:=proper
  by_cases same:a=root
  · exact ⟨b,second,fun eq=>different (same.trans eq.symm)⟩
  · exact ⟨a,first,same⟩

theorem election_AV_rooted_SET_ENTIRE_root_OWNER_fibre_is_closed_along_root_DELETED_paths
    {V : Type} {E : V→V→Prop} (strong : Strong E) {B : V→Prop} (block : SupportBlock E B)
    (root : {v : V // B v}) {a b : V} (path : Reach (deleteVertex (UndirectedSupport E) root.val) a b)
    (first : (electionOriginalBlockOwner strong block a).val=root.val) :
    (electionOriginalBlockOwner strong block b).val=root.val := by
  induction path with
  | refl=>exact first
  | @tail u v _ edge ih=>
    have outside:¬B u:=by
      intro member
      have atBase:=congrArg Subtype.val (election_block_tree_ENTIRE_original_owner_AT_block_vertex strong block ⟨u,member⟩)
      exact edge.1 (atBase.symm.trans ih)
    rcases edge.2.2.2 with forward | backward
    · rcases election_block_tree_ENTIRE_original_EVERY_arc_IS_base_OR_same_owner strong block u v forward with bases | owners
      · exact False.elim (outside bases.1)
      · exact (congrArg Subtype.val owners).symm.trans ih
    · rcases election_block_tree_ENTIRE_original_EVERY_arc_IS_base_OR_same_owner strong block v u backward with bases | owners
      · exact False.elim (outside bases.2)
      · exact (congrArg Subtype.val owners).trans ih

/-- The literal protected no-child boundary is precisely one branch at
the root, derived from original paths, blocks and actual canonical owners. -/
theorem election_AV_rooted_SET_ENTIRE_literal_no_attachment_boundary_IFF_original_root_DELETED_support_CONNECTED
    {V : Type} {E : V→V→Prop} (strong : Strong E) {B : V→Prop} (block : SupportBlock E B)
    (proper : ∃ a b,B a∧B b∧a≠b) (root : {v : V // B v}) :
    (∀ v,v≠root.val→(electionOriginalBlockOwner strong block v).val≠root.val) ↔
      ElectionAVRootDeletedSupportConnected E root.val := by
  constructor
  · intro boundary a b notA notB
    have toOwner:∀ v,v≠root.val→Reach (deleteVertex (UndirectedSupport E) root.val) v
        (electionOriginalBlockOwner strong block v).val:=by
      intro v notV
      by_cases member:B v
      · rw [election_block_tree_ENTIRE_original_owner_AT_block_vertex strong block ⟨v,member⟩]
        exact .refl
      · obtain ⟨u,sender,exit⟩:=election_block_tree_ENTIRE_original_attachment_HAS_actual_boundary strong block ⟨v,member⟩
        have owner:electionOriginalBlockOwner strong block v=electionOriginalBlockAttachmentRoot strong block ⟨v,member⟩:=by
          unfold electionOriginalBlockOwner
          rw [dite_eq_right member]
        rw [←owner] at exit
        have boundaryPath:Reach (deleteVertex (UndirectedSupport E) root.val) v u:=
          reach_mono (fun x y edge=>⟨(fun same=>edge.1 (same ▸ root.property)),
            (fun same=>edge.2.1 (same ▸ root.property)),edge.2.2⟩) sender.2
        exact .tail boundaryPath ⟨(fun same=>sender.1 (same ▸ root.property)),boundary v notV,
          (fun same=>sender.1 (same ▸ (electionOriginalBlockOwner strong block v).property)),Or.inl exit⟩
    have middle:=block.2.1 _ _ (electionOriginalBlockOwner strong block a).property
      (electionOriginalBlockOwner strong block b).property root.val
      (Ne.symm (boundary a notA)) (Ne.symm (boundary b notB))
    exact reach_trans (toOwner a notA) (reach_trans middle (deleted_support_reach_symmetric (toOwner b notB)))
  · intro connected v notV same
    obtain ⟨b,member,notB⟩:=election_AV_rooted_SET_ENTIRE_original_proper_BLOCK_has_vertex_AWAY_from_root proper root.val
    have moved:=election_AV_rooted_SET_ENTIRE_root_OWNER_fibre_is_closed_along_root_DELETED_paths strong block root
      (connected v b notV notB) same
    have atBase:=congrArg Subtype.val (election_block_tree_ENTIRE_original_owner_AT_block_vertex strong block ⟨b,member⟩)
    exact notB (atBase.symm.trans moved)

theorem election_AV_rooted_SET_ENTIRE_root_DELETED_connected_original_GRAPH_has_UNIQUE_actual_root_BLOCK
    {V : Type} {E : V→V→Prop} (strong : Strong E) {B C : V→Prop}
    (block : SupportBlock E B) (proper : ∃ a b,B a∧B b∧a≠b) (root : {v : V // B v})
    (connected : ElectionAVRootDeletedSupportConnected E root.val) (other : SupportBlock E C) (atRoot : C root.val) : C=B := by
  by_cases same:C=B
  · exact same
  · have boundary:=(election_AV_rooted_SET_ENTIRE_literal_no_attachment_boundary_IFF_original_root_DELETED_support_CONNECTED
      strong block proper root).mpr connected
    apply election_block_cut_ENTIRE_actual_block_inclusion_IS_equality block other
    intro v member
    by_cases equal:v=root.val
    · exact equal ▸ root.property
    · have owner:=election_block_cut_ENTIRE_distinct_actual_block_ONE_original_owner strong block other same v root.val member atRoot
      have atBase:=election_block_tree_ENTIRE_original_owner_AT_block_vertex strong block root
      rw [atBase] at owner
      exact False.elim (boundary v equal (congrArg Subtype.val owner))

theorem election_AV_rooted_SET_ENTIRE_nontrivial_original_STRONG_graph_has_actual_PROPER_root_BLOCK
    {V : Type} (vertices : FiniteListing V) {E : V→V→Prop} (strong : Strong E) (root : V)
    (nontrivial : ∃ v,v≠root) : ∃ B : ElectionActualProperSupportBlock E,B.val root := by
  obtain ⟨v,different⟩:=nontrivial
  obtain ⟨xs,path⟩:=reach_has_path (strong root v)
  cases path with
  | nil=>exact False.elim (different rfl)
  | @cons _ next _ _ edge tail fresh=>
    have apart:root≠next:=fun same=>fresh (same.symm ▸ path_start_mem tail)
    have inseparable:SupportInseparable E root next:=fun x notRoot notNext=>
      .tail .refl ⟨Ne.symm notRoot,Ne.symm notNext,apart,Or.inl edge⟩
    have clique:SupportClique E (fun w=>w=root∨w=next):=by
      intro a b first second
      rcases first with rfl | rfl <;> rcases second with rfl | rfl
      · exact support_inseparable_refl _ _
      · exact inseparable
      · exact support_inseparable_symm inseparable
      · exact support_inseparable_refl _ _
    obtain ⟨B,block,contains⟩:=support_block_containing_clique vertices.elements vertices.complete ⟨root,Or.inl rfl⟩ clique
    exact ⟨⟨B,block,root,next,contains root (Or.inl rfl),contains next (Or.inr rfl),apart⟩,contains root (Or.inl rfl)⟩

abbrev ElectionAVOriginalRootBranchGraph (V : Type) (root : V) :=
  {E : V→V→Prop // (∀ v,¬E v v)∧Strong E∧(∀ r,T1T2Collapse E r)∧
    ElectionAVRootDeletedSupportConnected E root∧∃ v,v≠root}

noncomputable def electionAVOriginalRootBranchBlock {V : Type} (vertices : FiniteListing V) (root : V)
    (graph : ElectionAVOriginalRootBranchGraph V root) :
    {B : ElectionActualProperSupportBlock graph.val // B.val root} :=
  ⟨Classical.choose (election_AV_rooted_SET_ENTIRE_nontrivial_original_STRONG_graph_has_actual_PROPER_root_BLOCK
    vertices graph.property.2.1 root graph.property.2.2.2.2),
   Classical.choose_spec (election_AV_rooted_SET_ENTIRE_nontrivial_original_STRONG_graph_has_actual_PROPER_root_BLOCK
    vertices graph.property.2.1 root graph.property.2.2.2.2)⟩

def electionAVOriginalProtectedBranchForget {U : Type} (graph : ElectionAVOriginalProtectedMarkedGraph Unit U) :
    ElectionAVOriginalRootBranchGraph (Sum Unit U) (Sum.inl ()) := by
  have boundary:∀ v,v≠Sum.inl ()→(electionOriginalBlockOwner graph.val.fst.property.2.1 graph.val.snd.property.1 v).val≠Sum.inl ():=by
    intro v different
    cases v with
    | inl p=>cases p;exact False.elim (different rfl)
    | inr u=>exact graph.property.2 u ()
  exact ⟨graph.val.fst.val,graph.val.fst.property.1,graph.val.fst.property.2.1,graph.val.fst.property.2.2,
    (election_AV_rooted_SET_ENTIRE_literal_no_attachment_boundary_IFF_original_root_DELETED_support_CONNECTED
      graph.val.fst.property.2.1 graph.val.snd.property.1 graph.val.snd.property.2 ⟨Sum.inl (),graph.property.1 ()⟩).mp boundary,
    by obtain ⟨v,_,different⟩:=election_AV_rooted_SET_ENTIRE_original_proper_BLOCK_has_vertex_AWAY_from_root graph.val.snd.property.2 (Sum.inl ());exact ⟨v,different⟩⟩

noncomputable def electionAVOriginalRootBranchMark {U : Type} (vertices : FiniteListing U)
    (graph : ElectionAVOriginalRootBranchGraph (Sum Unit U) (Sum.inl ())) : ElectionAVOriginalProtectedMarkedGraph Unit U := by
  let selected:=electionAVOriginalRootBranchBlock (sumListing unitListing vertices) (Sum.inl ()) graph
  have boundary:=(election_AV_rooted_SET_ENTIRE_literal_no_attachment_boundary_IFF_original_root_DELETED_support_CONNECTED
    graph.property.2.1 selected.val.property.1 selected.val.property.2 ⟨Sum.inl (),selected.property⟩).mpr graph.property.2.2.2.1
  exact ⟨⟨⟨graph.val,graph.property.1,graph.property.2.1,graph.property.2.2.1⟩,selected.val⟩,
    (by intro p;cases p;exact selected.property),(fun u p=>by cases p;exact boundary (Sum.inr u) (by intro same;cases same))⟩

theorem election_AV_rooted_SET_ENTIRE_actual_protected_GRAPH_mark_forget_inverse
    {U : Type} (vertices : FiniteListing U) (graph : ElectionAVOriginalProtectedMarkedGraph Unit U) :
    electionAVOriginalRootBranchMark vertices (electionAVOriginalProtectedBranchForget graph)=graph := by
  apply Subtype.ext
  apply election_block_tree_ENTIRE_original_marked_graph_ext
  · rfl
  · exact election_AV_rooted_SET_ENTIRE_root_DELETED_connected_original_GRAPH_has_UNIQUE_actual_root_BLOCK
      graph.val.fst.property.2.1 graph.val.snd.property.1 graph.val.snd.property.2 ⟨Sum.inl (),graph.property.1 ()⟩
      (electionAVOriginalProtectedBranchForget graph).property.2.2.2.1
      (electionAVOriginalRootBranchBlock (sumListing unitListing vertices) (Sum.inl ()) (electionAVOriginalProtectedBranchForget graph)).val.property.1
      (electionAVOriginalRootBranchBlock (sumListing unitListing vertices) (Sum.inl ()) (electionAVOriginalProtectedBranchForget graph)).property

theorem election_AV_rooted_SET_ENTIRE_original_root_BRANCH_forget_mark_inverse
    {U : Type} (vertices : FiniteListing U) (graph : ElectionAVOriginalRootBranchGraph (Sum Unit U) (Sum.inl ())) :
    electionAVOriginalProtectedBranchForget (electionAVOriginalRootBranchMark vertices graph)=graph := Subtype.ext rfl

/-- Independent original root-deleted-connected graphs, with no selected
block or source data, are exactly the literal protected whole B-prime stock. -/
noncomputable def electionAVOriginalProtectedRootBranchLabels {U : Type} (vertices : FiniteListing U) :
    LabelIso (ElectionAVOriginalProtectedMarkedGraph Unit U)
      (ElectionAVOriginalRootBranchGraph (Sum Unit U) (Sum.inl ())) where
  forward:=electionAVOriginalProtectedBranchForget
  backward:=electionAVOriginalRootBranchMark vertices
  left_inverse:=election_AV_rooted_SET_ENTIRE_actual_protected_GRAPH_mark_forget_inverse vertices
  right_inverse:=election_AV_rooted_SET_ENTIRE_original_root_BRANCH_forget_mark_inverse vertices

theorem election_AV_rooted_SET_ENTIRE_unique_actual_root_BLOCK_fixed_by_EVERY_root_fixing_automorphism
    {V : Type} {E : V→V→Prop} (strong : Strong E) {B : V→Prop} (block : SupportBlock E B)
    (proper : ∃ a b,B a∧B b∧a≠b) (root : {v : V // B v})
    (connected : ElectionAVRootDeletedSupportConnected E root.val)
    (labels : LabelIso V V) (invariant : PermutationInvariant labels E) (fixed : labels.forward root.val=root.val) :
    ∀ v,B v↔B (labels.forward v) := by
  have back:labels.backward root.val=root.val:=
    (congrArg labels.backward fixed).symm.trans (labels.left_inverse root.val)
  have moved:=election_block_cut_ENTIRE_original_automorphism_preserves_actual_block labels invariant block
  have atRoot:B (labels.backward root.val):=by rw [back];exact root.property
  have same:=election_AV_rooted_SET_ENTIRE_root_DELETED_connected_original_GRAPH_has_UNIQUE_actual_root_BLOCK
    strong block proper root connected moved atRoot
  intro v
  have value:=congrFun same (labels.forward v)
  change B (labels.backward (labels.forward v))=B (labels.forward v) at value
  rw [labels.left_inverse] at value
  exact Iff.of_eq value

noncomputable def electionAVOriginalRootBranchListing {U : Type} (vertices : FiniteListing U) :
    FiniteListing (ElectionAVOriginalRootBranchGraph (Sum Unit U) (Sum.inl ())) :=
  let population:=sumListing unitListing vertices
  subtypeListing (relationListing population.elements population.complete)
    (fun E=>(∀ v,¬E v v)∧Strong E∧(∀ r,T1T2Collapse E r)∧
      ElectionAVRootDeletedSupportConnected E (Sum.inl ())∧∃ v,v≠Sum.inl ())

noncomputable def electionAVOriginalRootBranchFixedListing {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    FiniteListing {graph : ElectionAVOriginalRootBranchGraph (Sum Unit U) (Sum.inl ()) //
      PermutationInvariant (electionNetworkProtectedAction labels) graph.val} :=
  subtypeListing (electionAVOriginalRootBranchListing vertices)
    (fun graph=>PermutationInvariant (electionNetworkProtectedAction labels) graph.val)

/-- Both fixed-graph maps retain the original physical graph. Block invariance
is derived from uniqueness, rather than imposed on an unmarked branch. -/
noncomputable def electionAVOriginalProtectedRootBranchFixedLabels {U : Type}
    (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso (ElectionNetworkIntrinsicProtectedFixedGraph unitListing vertices labels)
      {graph : ElectionAVOriginalRootBranchGraph (Sum Unit U) (Sum.inl ()) //
        PermutationInvariant (electionNetworkProtectedAction labels) graph.val} :=
  (electionAVOriginalProtectedMarkedGraphFixedLabels unitListing vertices labels).symm.trans
    (restrictedLabelIso (electionAVOriginalProtectedRootBranchLabels vertices)
      (fun graph=>(electionAVOriginalProtectedMarkedGraphAction unitListing vertices).act labels graph=graph)
      (fun graph=>PermutationInvariant (electionNetworkProtectedAction labels) graph.val) (by
        intro graph
        constructor
        · intro fixed
          exact ((election_AV_orbits_ENTIRE_original_marked_graph_action_FIXED_IFF_physical_fixed
            (sumListing unitListing vertices) (electionNetworkProtectedAction labels) graph.val).mp
              (congrArg Subtype.val fixed)).1
        · intro invariant
          have blockFixed:=election_AV_rooted_SET_ENTIRE_unique_actual_root_BLOCK_fixed_by_EVERY_root_fixing_automorphism
            graph.val.fst.property.2.1 graph.val.snd.property.1 graph.val.snd.property.2 ⟨Sum.inl (),graph.property.1 ()⟩
            (electionAVOriginalProtectedBranchForget graph).property.2.2.2.1
            (electionNetworkProtectedAction labels) invariant rfl
          exact Subtype.ext ((election_AV_orbits_ENTIRE_original_marked_graph_action_FIXED_IFF_physical_fixed
            (sumListing unitListing vertices) (electionNetworkProtectedAction labels) graph.val).mpr ⟨invariant,blockFixed⟩)))

theorem election_AV_rooted_SET_ENTIRE_original_Bprime_numeric_counter_IS_complete_UNMARKED_original_root_BRANCH_fixed_GRAPH_count
    {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    electionBOriginalWholeBlockNumericSourceCount true (actualPermutationNumericProfile vertices labels)=
      finiteCardinality ⟨electionAVOriginalRootBranchFixedListing vertices labels⟩ := by
  have counted:=election_B_source_ENTIRE_BOTH_original_WHOLE_count_SPECIFICATION_numeric_counters_ARE_full_original_PHYSICAL_GRAPH_counts
    true vertices labels
  change electionBOriginalWholeBlockNumericSourceCount true (actualPermutationNumericProfile vertices labels)=
    finiteCardinality ⟨electionNetworkIntrinsicProtectedFixedGraphListing unitListing vertices labels⟩ at counted
  let iso:=electionAVOriginalProtectedRootBranchFixedLabels vertices labels
  exact counted.trans (cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse)

def electionAVOriginalRootBranchTransport {V : Type} (vertices : FiniteListing V) (root : V) (labels : LabelIso V V)
    (fixed : labels.forward root=root) (graph : ElectionAVOriginalRootBranchGraph V root) : ElectionAVOriginalRootBranchGraph V root := by
  let iso:=transportedRelationIso labels graph.val
  refine ⟨transportedRelation labels graph.val,(fun v=>graph.property.1 (labels.backward v)),
    graph_iso_strong iso graph.property.2.1,
    (finite_strong_election_mode_iso vertices vertices .every iso graph.property.2.1).mp graph.property.2.2.1,?_,?_⟩
  · intro a b notA notB
    have first:labels.backward a≠root:=fun same=>notA ((labels.right_inverse a).symm.trans ((congrArg labels.forward same).trans fixed))
    have last:labels.backward b≠root:=fun same=>notB ((labels.right_inverse b).symm.trans ((congrArg labels.forward same).trans fixed))
    have moved:=(iso_reach_iff ((electionAVOriginalSupportIso iso).deleted root)).mp
      (graph.property.2.2.2.1 (labels.backward a) (labels.backward b) first last)
    change Reach (deleteVertex (UndirectedSupport (transportedRelation labels graph.val)) (labels.forward root))
      (labels.forward (labels.backward a)) (labels.forward (labels.backward b)) at moved
    simpa only [fixed,labels.right_inverse] using moved
  · obtain ⟨v,apart⟩:=graph.property.2.2.2.2
    exact ⟨labels.forward v,fun same=>apart (label_iso_injective labels (same.trans fixed.symm))⟩

def electionAVOriginalRootBranchAction {U : Type} (vertices : FiniteListing U) :
    FiniteGroupAction (LabelIso U U) (ElectionAVOriginalRootBranchGraph (Sum Unit U) (Sum.inl ())) where
  one:=(labelIsoPointAction U).one
  multiply:=(labelIsoPointAction U).multiply
  inverse:=(labelIsoPointAction U).inverse
  one_multiply:=(labelIsoPointAction U).one_multiply
  multiply_one:=(labelIsoPointAction U).multiply_one
  multiply_assoc:=(labelIsoPointAction U).multiply_assoc
  inverse_multiply:=(labelIsoPointAction U).inverse_multiply
  multiply_inverse:=(labelIsoPointAction U).multiply_inverse
  act labels graph:=electionAVOriginalRootBranchTransport (sumListing unitListing vertices) (Sum.inl ())
    (electionNetworkProtectedAction labels) rfl graph
  one_act:=fun _=>Subtype.ext (by funext a b;cases a <;> cases b <;> rfl)
  multiply_act:=fun _ _ _=>Subtype.ext (by funext a b;cases a <;> cases b <;> rfl)

def electionAVOriginalRootBranchActionFixedLabels {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso {graph : ElectionAVOriginalRootBranchGraph (Sum Unit U) (Sum.inl ()) //
      (electionAVOriginalRootBranchAction vertices).act labels graph=graph}
      {graph : ElectionAVOriginalRootBranchGraph (Sum Unit U) (Sum.inl ()) //
        PermutationInvariant (electionNetworkProtectedAction labels) graph.val} where
  forward graph:=⟨graph.val,(election_relation_ENTIRE_invariant_iff_transport_fixed (electionNetworkProtectedAction labels) graph.val.val).mpr
    (congrArg Subtype.val graph.property)⟩
  backward graph:=⟨graph.val,Subtype.ext
    ((election_relation_ENTIRE_invariant_iff_transport_fixed (electionNetworkProtectedAction labels) graph.val.val).mp graph.property)⟩
  left_inverse _:=Subtype.ext rfl
  right_inverse _:=Subtype.ext rfl

theorem election_AV_rooted_SET_ENTIRE_original_root_BRANCH_action_ORBITS_IFF_full_root_FIXING_GRAPH_ISO
    {U : Type} (vertices : FiniteListing U)
    (first second : ElectionAVOriginalRootBranchGraph (Sum Unit U) (Sum.inl ())) :
    (∃ labels,(electionAVOriginalRootBranchAction vertices).act labels first=second) ↔
      ∃ iso : GraphIso first.val second.val,iso.forward (Sum.inl ())=Sum.inl () := by
  constructor
  · rintro ⟨labels,same⟩
    have edges:=congrArg Subtype.val same
    refine ⟨{
      forward:=(electionNetworkProtectedAction labels).forward
      backward:=(electionNetworkProtectedAction labels).backward
      left_inverse:=(electionNetworkProtectedAction labels).left_inverse
      right_inverse:=(electionNetworkProtectedAction labels).right_inverse
      edge_iff:=?_},rfl⟩
    intro a b
    rw [←edges]
    exact (transportedRelationIso (electionNetworkProtectedAction labels) first.val).edge_iff a b
  · rintro ⟨iso,fixed⟩
    let physical:LabelIso (Sum Unit U) (Sum Unit U):=⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩
    have allFixed:∀ p,physical.forward (Sum.inl p)=Sum.inl p:=by intro p;cases p;exact fixed
    let labels:=electionAVOriginalGuardFixingOrdinaryLabels physical allFixed
    have full:electionNetworkProtectedAction labels=physical:=
      election_AV_orbits_ENTIRE_guard_FIXING_labels_ARE_exact_full_PROTECTED_action physical allFixed
    refine ⟨labels,Subtype.ext ?_⟩
    change transportedRelation (electionNetworkProtectedAction labels) first.val=second.val
    rw [full]
    funext a b
    exact propext (iso.symm.edge_iff a b).symm

noncomputable def electionAVOriginalRootBranchOrbitCount {U : Type} (vertices : FiniteListing U) : Nat :=
  (groupActionOrbitListing (electionAVOriginalRootBranchAction vertices) (electionAVOriginalRootBranchListing vertices)).elements.length

theorem election_AV_rooted_SET_ENTIRE_original_protected_GRAPH_orbits_ARE_unmarked_original_root_BRANCH_graph_ISOMORPHISM_classes
    {U : Type} (vertices : FiniteListing U) :
    electionAVOriginalProtectedMarkedGraphOrbitCount unitListing vertices=electionAVOriginalRootBranchOrbitCount vertices := by
  have protectedCount:=election_AV_orbits_ENTIRE_original_protected_marked_graph_ALL_fixed_counts_SUM_IS_actual_ORBIT_count unitListing vertices
  have branches:=finite_group_burnside_sum (electionAVOriginalRootBranchAction vertices) (labelIsoListing vertices)
    (electionAVOriginalRootBranchListing vertices)
  rw [label_iso_listing_factorial] at branches
  have rows:∀ labels,labels∈(labelIsoListing vertices).elements→
      finiteCardinality ⟨electionNetworkIntrinsicProtectedFixedGraphListing unitListing vertices labels⟩=
        (groupActionFixedPointListing (electionAVOriginalRootBranchAction vertices) (electionAVOriginalRootBranchListing vertices) labels).elements.length:=by
    intro labels _
    let source:=electionAVOriginalProtectedRootBranchFixedLabels vertices labels
    let target:=electionAVOriginalRootBranchActionFixedLabels vertices labels
    have first:=cardinality_bijection ⟨electionNetworkIntrinsicProtectedFixedGraphListing unitListing vertices labels⟩
      ⟨electionAVOriginalRootBranchFixedListing vertices labels⟩ source.forward source.backward source.left_inverse source.right_inverse
    rw [cardinality_from_listing _ (electionAVOriginalRootBranchFixedListing vertices labels)] at first
    exact first.trans (bijection_listing_length _ _ target.forward target.backward target.left_inverse target.right_inverse).symm
  apply Nat.eq_of_mul_eq_mul_right (factorial_positive vertices.elements.length)
  exact protectedCount.symm.trans ((congrArg List.sum (List.map_congr_left rows)).trans branches)

theorem election_AV_rooted_SET_ENTIRE_every_original_root_BRANCH_has_nonempty_PRIVATE_population
    {U : Type} (graph : ElectionAVOriginalRootBranchGraph (Sum Unit U) (Sum.inl ())) : Nonempty U := by
  obtain ⟨v,different⟩:=graph.property.2.2.2.2
  cases v with
  | inl p=>cases p;exact False.elim (different rfl)
  | inr u=>exact ⟨u⟩

theorem election_AV_rooted_SET_ENTIRE_empty_PRIVATE_population_has_ZERO_original_root_BRANCH_orbits :
    electionAVOriginalRootBranchOrbitCount (finListing 0)=0 := by
  have impossible:ElectionAVOriginalRootBranchGraph (Sum Unit (Fin 0)) (Sum.inl ())→False:=by
    intro graph
    obtain ⟨u⟩:=election_AV_rooted_SET_ENTIRE_every_original_root_BRANCH_has_nonempty_PRIVATE_population graph
    exact Fin.elim0 u
  unfold electionAVOriginalRootBranchOrbitCount
  have empty:(groupActionOrbitListing (electionAVOriginalRootBranchAction (finListing 0))
      (electionAVOriginalRootBranchListing (finListing 0))).elements=[]:=by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro orbit _
    exact Quotient.inductionOn orbit impossible
  rw [empty]
  rfl

section
attribute [local irreducible] electionAVOriginalProtectedMarkedGraphOrbitCount electionAVOriginalRootBranchOrbitCount electionBOriginalWholeTotalSource electionBlockTreeActualRootedArticulationSource

theorem election_AV_rooted_SET_ENTIRE_actual_original_Bprime_degree_coefficient_COUNTS_full_unmarked_root_BRANCH_graph_ISOMORPHISM_classes
    {U : Type} (vertices : FiniteListing U) (bound : Nat) (within : vertices.elements.length≤bound) :
    electionAVCycleDegreeSeries (electionBOriginalWholeTotalSource true bound) vertices.elements.length=
      (electionAVOriginalRootBranchOrbitCount vertices : Rat) := by
  have counted:=election_AV_degree_ENTIRE_original_WHOLE_Bprime_scalar_coefficient_IS_true_PROTECTED_GRAPH_orbit_count vertices bound within
  rw [election_AV_rooted_SET_ENTIRE_original_protected_GRAPH_orbits_ARE_unmarked_original_root_BRANCH_graph_ISOMORPHISM_classes] at counted
  exact counted

theorem election_AV_rooted_SET_ENTIRE_actual_original_Bprime_ZERO_degree_IS_ZERO_at_EVERY_cutoff (bound : Nat) :
    electionAVCycleDegreeSeries (electionBOriginalWholeTotalSource true bound) 0=0 := by
  have counted:=election_AV_rooted_SET_ENTIRE_actual_original_Bprime_degree_coefficient_COUNTS_full_unmarked_root_BRANCH_graph_ISOMORPHISM_classes
    (finListing 0) bound (by rw [fin_listing_length];exact Nat.zero_le bound)
  rw [fin_listing_length,election_AV_rooted_SET_ENTIRE_empty_PRIVATE_population_has_ZERO_original_root_BRANCH_orbits] at counted
  exact counted

/-- The SAME complete raw B-prime caller now counts the original unmarked
nonempty branches at the root, the physical population needed by rooted SET.
No root-component partition or public iteration equation is assumed here. -/
theorem election_AV_rooted_SET_ENTIRE_actual_WHOLE_raw_DEFAULT_BLOCK_PRIME_returned_DICTIONARY_degree_DEN_NUM_INTEGER_getters_count_original_unmarked_root_BRANCH_graph_ISOMORPHISM_classes
    (env : ElectionAVLiteralGlobalEnvironment) (bound : Nat) (positive : 0<bound) :
    let rooted:=electionAVCycleDegreeVector bound (electionBlockTreeActualRootedArticulationSource bound)
    ∃ out result,electionAVLiteralMixedDefaultBlockLevels env (electionAVRationalArray rooted)=some (electionAVRationalBlockStore out) ∧
      ElectionAVBlockOutputDomain bound 0 out ∧ out 1=some result ∧
      electionAVLiteralMixedDefaultBlockReturnedColumns env (electionAVRationalArray rooted)=some
        (fun level=>(electionAVBlockOutputColumn false out level).map electionAVRationalArray,
         fun level=>(electionAVBlockOutputColumn true out level).map electionAVRationalArray) ∧
      ∀ n,n≤bound→
        let count:=electionAVOriginalRootBranchOrbitCount (finListing n)
        electionAVMixedRead (electionAVRationalArray result.total.snd) n=.inr (count : Rat) ∧
        ((electionAVBlockOutputColumn true out 1).map (fun values=>electionAVMixedRead (electionAVRationalArray values) n))=some (.inr (count : Rat)) ∧
        (rationalPolynomialRead result.total.snd n).den=1 ∧
        (rationalPolynomialRead result.total.snd n).num=(count : Int) ∧
        (rationalPolynomialRead result.total.snd n).floor.toNat=count := by
  dsimp only
  obtain ⟨out,result,done,domain,present,columns,getters⟩:=
    election_AV_unrestricted_total_ENTIRE_genuine_original_input_WHOLE_raw_DEFAULT_BLOCK_BOTH_OUT_PRIME_original_WHOLE_GRAPH_source_degree_getters env bound positive
  refine ⟨out,result,done,domain,present,columns,?_⟩
  intro n within
  have counted:=election_AV_rooted_SET_ENTIRE_actual_original_Bprime_degree_coefficient_COUNTS_full_unmarked_root_BRANCH_graph_ISOMORPHISM_classes
    (finListing n) bound (by rw [fin_listing_length];exact within)
  rw [fin_listing_length] at counted
  have raw:electionAVMixedRead (electionAVRationalArray result.total.snd) n=
      .inr (electionAVOriginalRootBranchOrbitCount (finListing n):Rat):=
    (getters true n within).trans (congrArg Sum.inr counted)
  have rational:rationalPolynomialRead result.total.snd n=(electionAVOriginalRootBranchOrbitCount (finListing n):Rat):=by
    rw [election_AV_numeric_dispatch_ENTIRE_read] at raw
    exact Sum.inr.inj raw
  refine ⟨raw,?_,?_,?_,?_⟩
  · unfold electionAVBlockOutputColumn
    rw [present,Option.map_some,Option.map_some]
    exact congrArg some raw
  · rw [rational,←Rat.intCast_natCast,Rat.den_intCast]
  · rw [rational,←Rat.intCast_natCast,Rat.num_intCast]
  · rw [rational,←Rat.intCast_natCast,Rat.floor_intCast,Int.toNat_natCast]

end
end


section
open Classical

def electionAVRootPartitionCell {U : Type} (partition : Setoid U) (C : Quotient partition) : Sum Unit U→Prop
  | .inl _=>True
  | .inr u=>Quotient.mk partition u=C

def electionAVRootPartitionCellRoot {U : Type} (partition : Setoid U) (C : Quotient partition) :
    {v : Sum Unit U // electionAVRootPartitionCell partition C v} := ⟨Sum.inl (),True.intro⟩

abbrev ElectionAVRootPartitionBranches {U : Type} (partition : Setoid U) :=
  (C : Quotient partition)→ElectionAVOriginalRootBranchGraph
    {v : Sum Unit U // electionAVRootPartitionCell partition C v} (electionAVRootPartitionCellRoot partition C)

abbrev ElectionAVRootPartitionAssembly (U : Type) := Sigma (fun partition : Setoid U=>ElectionAVRootPartitionBranches partition)

def electionAVRootPartitionGraph {U : Type} (data : ElectionAVRootPartitionAssembly U) (a b : Sum Unit U) : Prop :=
  ∃ C : Quotient data.fst,∃ (ha : electionAVRootPartitionCell data.fst C a) (hb : electionAVRootPartitionCell data.fst C b),
    (data.snd C).val ⟨a,ha⟩ ⟨b,hb⟩

theorem election_AV_rooted_SET_ENTIRE_independent_root_PARTITION_graph_LOOPLESS
    {U : Type} (data : ElectionAVRootPartitionAssembly U) : ∀ v,¬electionAVRootPartitionGraph data v v := by
  rintro v ⟨C,ha,hb,edge⟩
  exact (data.snd C).property.1 ⟨v,ha⟩ edge

theorem election_AV_rooted_SET_ENTIRE_independent_root_PARTITION_EVERY_branch_restriction
    {U : Type} (data : ElectionAVRootPartitionAssembly U) (C : Quotient data.fst)
    (a b : {v : Sum Unit U // electionAVRootPartitionCell data.fst C v}) :
    electionAVRootPartitionGraph data a.val b.val↔(data.snd C).val a b := by
  constructor
  · rintro ⟨D,ha,hb,edge⟩
    by_cases same:D=C
    · subst D
      exact edge
    · have rootOnly:∀ v,electionAVRootPartitionCell data.fst C v→electionAVRootPartitionCell data.fst D v→v=Sum.inl ():=by
        intro v first second
        cases v with
        | inl p=>cases p;rfl
        | inr u=>exact False.elim (same (second.symm.trans first))
      have equal:(⟨a.val,ha⟩ : {v : Sum Unit U // electionAVRootPartitionCell data.fst D v})=⟨b.val,hb⟩:=
        Subtype.ext ((rootOnly a.val a.property ha).trans (rootOnly b.val b.property hb).symm)
      rw [←equal] at edge
      exact False.elim ((data.snd D).property.1 ⟨a.val,ha⟩ edge)
  · intro edge
    exact ⟨C,a.property,b.property,edge⟩

theorem election_AV_rooted_SET_ENTIRE_independent_root_PARTITION_graph_STRONG
    {U : Type} (data : ElectionAVRootPartitionAssembly U) : Strong (electionAVRootPartitionGraph data) := by
  have toRoot:∀ a,Reach (electionAVRootPartitionGraph data) a (Sum.inl ()):=by
    intro a
    cases a with
    | inl p=>cases p;exact .refl
    | inr u=>
      let C:=Quotient.mk data.fst u
      exact reach_map Subtype.val (fun a b edge=>⟨C,a.property,b.property,edge⟩)
        ((data.snd C).property.2.1 ⟨Sum.inr u,rfl⟩ (electionAVRootPartitionCellRoot data.fst C))
  have fromRoot:∀ b,Reach (electionAVRootPartitionGraph data) (Sum.inl ()) b:=by
    intro b
    cases b with
    | inl p=>cases p;exact .refl
    | inr u=>
      let C:=Quotient.mk data.fst u
      exact reach_map Subtype.val (fun a b edge=>⟨C,a.property,b.property,edge⟩)
        ((data.snd C).property.2.1 (electionAVRootPartitionCellRoot data.fst C) ⟨Sum.inr u,rfl⟩)
  exact fun a b=>reach_trans (toRoot a) (fromRoot b)

def electionAVRootPartitionTag {U : Type} (partition : Setoid U) : Sum Unit U→Option (Quotient partition)
  | .inl _=>none
  | .inr u=>some (Quotient.mk partition u)

theorem election_AV_rooted_SET_ENTIRE_independent_root_PARTITION_deleted_support_path_preserves_actual_CELL
    {U : Type} (data : ElectionAVRootPartitionAssembly U) {a b : Sum Unit U}
    (path : Reach (deleteVertex (UndirectedSupport (electionAVRootPartitionGraph data)) (Sum.inl ())) a b) :
    electionAVRootPartitionTag data.fst a=electionAVRootPartitionTag data.fst b := by
  have step:∀ x y,deleteVertex (UndirectedSupport (electionAVRootPartitionGraph data)) (Sum.inl ()) x y→
      electionAVRootPartitionTag data.fst x=electionAVRootPartitionTag data.fst y:=by
    intro x y edge
    cases x with
    | inl p=>cases p;exact False.elim (edge.1 rfl)
    | inr u=>
      cases y with
      | inl p=>cases p;exact False.elim (edge.2.1 rfl)
      | inr v=>
        rcases edge.2.2.2 with ⟨C,hu,hv,_⟩ | ⟨C,hv,hu,_⟩
        · exact congrArg some (hu.trans hv.symm)
        · exact congrArg some (hu.trans hv.symm)
  induction path with
  | refl=>rfl
  | tail _ edge ih=>exact ih.trans (step _ _ edge)

theorem election_AV_rooted_SET_ENTIRE_independent_root_PARTITION_ALL_actual_blocks_localize
    {U : Type} (data : ElectionAVRootPartitionAssembly U) {B : Sum Unit U→Prop}
    (block : SupportBlock (electionAVRootPartitionGraph data) B) :
    (∀ v,B v→v=Sum.inl ()) ∨ ∃ C : Quotient data.fst,∀ v,B v→electionAVRootPartitionCell data.fst C v := by
  by_cases only:∀ v,B v→v=Sum.inl ()
  · exact Or.inl only
  · have found:∃ u,B (Sum.inr u):=by
      apply Classical.byContradiction
      intro absent
      apply only
      intro v member
      cases v with
      | inl p=>cases p;rfl
      | inr u=>exact False.elim (absent ⟨u,member⟩)
    obtain ⟨u,member⟩:=found
    refine Or.inr ⟨Quotient.mk data.fst u,?_⟩
    intro v hit
    cases v with
    | inl p=>exact True.intro
    | inr w=>
      have path:=block.2.1 (Sum.inr u) (Sum.inr w) member hit (Sum.inl ()) (by intro same;cases same) (by intro same;cases same)
      have key:=election_AV_rooted_SET_ENTIRE_independent_root_PARTITION_deleted_support_path_preserves_actual_CELL data path
      exact (Option.some.inj key).symm

theorem election_AV_rooted_SET_ENTIRE_independent_root_PARTITION_graph_ALL_root_valid
    {U : Type} (vertices : FiniteListing U) (data : ElectionAVRootPartitionAssembly U) :
    ∀ r,T1T2Collapse (electionAVRootPartitionGraph data) r := by
  let population:=sumListing unitListing vertices
  have strong:=election_AV_rooted_SET_ENTIRE_independent_root_PARTITION_graph_STRONG data
  apply (everywhere_support_blocks_iff population.elements population.complete strong).mpr
  intro B block
  rcases election_AV_rooted_SET_ENTIRE_independent_root_PARTITION_ALL_actual_blocks_localize data block with single | ⟨C,included⟩
  · intro r
    exact singleton_collapse (fun v=>Subtype.ext ((single v.val v.property).trans (single r.val r.property).symm))
  · exact election_block_tree_ENTIRE_strong_subpopulation_inherits_actual_cell_valid population B
      (electionAVRootPartitionCell data.fst C) included (data.snd C).val
      (fun a b=>(election_AV_rooted_SET_ENTIRE_independent_root_PARTITION_EVERY_branch_restriction data C a b).symm)
      (data.snd C).property.2.2.1 (support_block_directed_strong strong block)

def electionAVOriginalRootDeletedPartition {U : Type} (E : Sum Unit U→Sum Unit U→Prop) : Setoid U where
  r u v:=Reach (deleteVertex (UndirectedSupport E) (Sum.inl ())) (Sum.inr u) (Sum.inr v)
  iseqv:=⟨(fun _=>.refl),(fun path=>deleted_support_reach_symmetric path),(fun first second=>reach_trans first second)⟩

theorem election_AV_rooted_SET_ENTIRE_original_PRIVATE_arc_preserves_actual_root_DELETED_COMPONENT
    {U : Type} (E : Sum Unit U→Sum Unit U→Prop) (u v : U) (edge : E (Sum.inr u) (Sum.inr v)) :
    Quotient.mk (electionAVOriginalRootDeletedPartition E) u=Quotient.mk (electionAVOriginalRootDeletedPartition E) v := by
  by_cases same:u=v
  · subst v;rfl
  · apply Quotient.sound
    exact reach_edge ⟨(by intro eq;cases eq),(by intro eq;cases eq),
      (fun eq=>same (Sum.inr.inj eq)),Or.inl edge⟩

theorem election_AV_rooted_SET_ENTIRE_original_root_COMPONENT_crossing_arc_EXITS_at_root
    {U : Type} (E : Sum Unit U→Sum Unit U→Prop) (C : Quotient (electionAVOriginalRootDeletedPartition E))
    (a b : Sum Unit U) (edge : E a b)
    (first : electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition E) C a)
    (last : ¬electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition E) C b) : a=Sum.inl () := by
  cases a with
  | inl p=>cases p;rfl
  | inr u=>
    cases b with
    | inl p=>exact False.elim (last True.intro)
    | inr v=>exact False.elim (last ((election_AV_rooted_SET_ENTIRE_original_PRIVATE_arc_preserves_actual_root_DELETED_COMPONENT E u v edge).symm.trans first))

theorem election_AV_rooted_SET_ENTIRE_original_root_COMPONENT_crossing_arc_ENTERS_at_root
    {U : Type} (E : Sum Unit U→Sum Unit U→Prop) (C : Quotient (electionAVOriginalRootDeletedPartition E))
    (a b : Sum Unit U) (edge : E a b)
    (first : ¬electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition E) C a)
    (last : electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition E) C b) : b=Sum.inl () := by
  cases b with
  | inl p=>cases p;rfl
  | inr v=>
    cases a with
    | inl p=>exact False.elim (first True.intro)
    | inr u=>exact False.elim (first ((election_AV_rooted_SET_ENTIRE_original_PRIVATE_arc_preserves_actual_root_DELETED_COMPONENT E u v edge).trans last))

noncomputable def electionAVOriginalRootComponentRetraction {U : Type} (E : Sum Unit U→Sum Unit U→Prop)
    (C : Quotient (electionAVOriginalRootDeletedPartition E)) (v : Sum Unit U) :
    {v : Sum Unit U // electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition E) C v} :=
  if member:electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition E) C v then ⟨v,member⟩
  else electionAVRootPartitionCellRoot (electionAVOriginalRootDeletedPartition E) C

theorem election_AV_rooted_SET_ENTIRE_original_root_COMPONENT_retraction_FIXES_complete_cell
    {U : Type} (E : Sum Unit U→Sum Unit U→Prop) (C : Quotient (electionAVOriginalRootDeletedPartition E))
    (v : {v : Sum Unit U // electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition E) C v}) :
    electionAVOriginalRootComponentRetraction E C v.val=v := by
  unfold electionAVOriginalRootComponentRetraction
  rw [dite_eq_left v.property]

theorem election_AV_rooted_SET_ENTIRE_original_root_COMPONENT_retraction_EVERY_arc_retained_or_collapsed
    {U : Type} (E : Sum Unit U→Sum Unit U→Prop) (C : Quotient (electionAVOriginalRootDeletedPartition E))
    (a b : Sum Unit U) (edge : E a b) :
    electionAVOriginalRootComponentRetraction E C a=electionAVOriginalRootComponentRetraction E C b ∨
      inducedRelation E (electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition E) C)
        (electionAVOriginalRootComponentRetraction E C a) (electionAVOriginalRootComponentRetraction E C b) := by
  by_cases first:electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition E) C a
  · by_cases last:electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition E) C b
    · right
      simpa only [electionAVOriginalRootComponentRetraction,dite_eq_left first,dite_eq_left last,inducedRelation] using edge
    · left
      simp only [electionAVOriginalRootComponentRetraction,dite_eq_left first,dite_eq_right last]
      exact Subtype.ext (election_AV_rooted_SET_ENTIRE_original_root_COMPONENT_crossing_arc_EXITS_at_root E C a b edge first last)
  · by_cases last:electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition E) C b
    · left
      simp only [electionAVOriginalRootComponentRetraction,dite_eq_right first,dite_eq_left last]
      exact Subtype.ext (election_AV_rooted_SET_ENTIRE_original_root_COMPONENT_crossing_arc_ENTERS_at_root E C a b edge first last).symm
    · exact Or.inl (by simp only [electionAVOriginalRootComponentRetraction,dite_eq_right first,dite_eq_right last])

theorem election_AV_rooted_SET_ENTIRE_original_root_COMPONENT_induced_graph_STRONG
    {U : Type} (E : Sum Unit U→Sum Unit U→Prop) (strong : Strong E)
    (C : Quotient (electionAVOriginalRootDeletedPartition E)) :
    Strong (inducedRelation E (electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition E) C)) := by
  intro a b
  have moved:=reach_map_skipping (electionAVOriginalRootComponentRetraction E C)
    (election_AV_rooted_SET_ENTIRE_original_root_COMPONENT_retraction_EVERY_arc_retained_or_collapsed E C) (strong a.val b.val)
  rw [election_AV_rooted_SET_ENTIRE_original_root_COMPONENT_retraction_FIXES_complete_cell E C a,
    election_AV_rooted_SET_ENTIRE_original_root_COMPONENT_retraction_FIXES_complete_cell E C b] at moved
  exact moved

theorem election_AV_rooted_SET_ENTIRE_original_deleted_support_edge_preserves_actual_COMPONENT_membership
    {U : Type} (E : Sum Unit U→Sum Unit U→Prop) (C : Quotient (electionAVOriginalRootDeletedPartition E))
    {a b : Sum Unit U} (edge : deleteVertex (UndirectedSupport E) (Sum.inl ()) a b) :
    electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition E) C a ↔
      electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition E) C b := by
  cases a with
  | inl p=>cases p;exact False.elim (edge.1 rfl)
  | inr u=>
    cases b with
    | inl p=>cases p;exact False.elim (edge.2.1 rfl)
    | inr v=>
      have key:Quotient.mk (electionAVOriginalRootDeletedPartition E) u=Quotient.mk (electionAVOriginalRootDeletedPartition E) v:=
        Quotient.sound (show (electionAVOriginalRootDeletedPartition E).r u v from reach_edge edge)
      change Quotient.mk _ u=C↔Quotient.mk _ v=C
      rw [key]

theorem election_AV_rooted_SET_ENTIRE_original_deleted_support_path_LIFTS_to_complete_induced_branch
    {U : Type} (E : Sum Unit U→Sum Unit U→Prop) (C : Quotient (electionAVOriginalRootDeletedPartition E))
    {a b : Sum Unit U} (path : Reach (deleteVertex (UndirectedSupport E) (Sum.inl ())) a b)
    (ha : electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition E) C a)
    (hb : electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition E) C b) :
    Reach (deleteVertex (UndirectedSupport (inducedRelation E (electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition E) C)))
      (electionAVRootPartitionCellRoot (electionAVOriginalRootDeletedPartition E) C)) ⟨a,ha⟩ ⟨b,hb⟩ := by
  induction path with
  | refl=>exact .refl
  | @tail u v _ edge ih=>
    have member:=(election_AV_rooted_SET_ENTIRE_original_deleted_support_edge_preserves_actual_COMPONENT_membership E C edge).mpr hb
    exact .tail (ih member) ⟨(fun same=>edge.1 (congrArg Subtype.val same)),
      (fun same=>edge.2.1 (congrArg Subtype.val same)),(fun same=>edge.2.2.1 (congrArg Subtype.val same)),edge.2.2.2⟩

theorem election_AV_rooted_SET_ENTIRE_original_complete_induced_branch_root_DELETED_support_CONNECTED
    {U : Type} (E : Sum Unit U→Sum Unit U→Prop) (C : Quotient (electionAVOriginalRootDeletedPartition E)) :
    ElectionAVRootDeletedSupportConnected
      (inducedRelation E (electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition E) C))
      (electionAVRootPartitionCellRoot (electionAVOriginalRootDeletedPartition E) C) := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ notA notB
  cases a with
  | inl p=>cases p;exact False.elim (notA (Subtype.ext rfl))
  | inr u=>
    cases b with
    | inl p=>cases p;exact False.elim (notB (Subtype.ext rfl))
    | inr v=>
      exact election_AV_rooted_SET_ENTIRE_original_deleted_support_path_LIFTS_to_complete_induced_branch E C
        (Quotient.exact (ha.trans hb.symm)) ha hb

abbrev ElectionAVOriginalRootedGraph (U : Type) :=
  {E : Sum Unit U→Sum Unit U→Prop // (∀ v,¬E v v)∧Strong E∧∀ r,T1T2Collapse E r}

noncomputable def electionAVOriginalRootPartitionExtract {U : Type} (vertices : FiniteListing U)
    (graph : ElectionAVOriginalRootedGraph U) : ElectionAVRootPartitionAssembly U := by
  refine ⟨electionAVOriginalRootDeletedPartition graph.val,?_⟩
  intro C
  have strong:=election_AV_rooted_SET_ENTIRE_original_root_COMPONENT_induced_graph_STRONG graph.val graph.property.2.1 C
  let population:=sumListing unitListing vertices
  refine ⟨inducedRelation graph.val (electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition graph.val) C),
    (fun v=>graph.property.1 v.val),strong,
    everywhere_induced_strong population.elements population.complete graph.property.2.2 strong,
    election_AV_rooted_SET_ENTIRE_original_complete_induced_branch_root_DELETED_support_CONNECTED graph.val C,?_⟩
  obtain ⟨u,member⟩:=Quotient.exists_rep C
  exact ⟨⟨Sum.inr u,member⟩,fun same=>by have bad:=congrArg Subtype.val same;cases bad⟩

noncomputable def electionAVRootPartitionCompile {U : Type} (vertices : FiniteListing U)
    (data : ElectionAVRootPartitionAssembly U) : ElectionAVOriginalRootedGraph U :=
  ⟨electionAVRootPartitionGraph data,election_AV_rooted_SET_ENTIRE_independent_root_PARTITION_graph_LOOPLESS data,
    election_AV_rooted_SET_ENTIRE_independent_root_PARTITION_graph_STRONG data,
    election_AV_rooted_SET_ENTIRE_independent_root_PARTITION_graph_ALL_root_valid vertices data⟩

theorem election_AV_rooted_SET_ENTIRE_EVERY_original_arc_lies_in_actual_root_COMPONENT_cell
    {U : Type} (E : Sum Unit U→Sum Unit U→Prop) (loopless : ∀ v,¬E v v)
    (a b : Sum Unit U) (edge : E a b) :
    ∃ C : Quotient (electionAVOriginalRootDeletedPartition E),
      electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition E) C a ∧
      electionAVRootPartitionCell (electionAVOriginalRootDeletedPartition E) C b := by
  cases a with
  | inl p=>
    cases p
    cases b with
    | inl q=>cases q;exact False.elim (loopless (Sum.inl ()) edge)
    | inr v=>exact ⟨Quotient.mk _ v,True.intro,rfl⟩
  | inr u=>
    cases b with
    | inl p=>exact ⟨Quotient.mk _ u,rfl,True.intro⟩
    | inr v=>exact ⟨Quotient.mk _ u,rfl,
        (election_AV_rooted_SET_ENTIRE_original_PRIVATE_arc_preserves_actual_root_DELETED_COMPONENT E u v edge).symm⟩

theorem election_AV_rooted_SET_ENTIRE_original_extract_then_independent_assembly_recovers_EVERY_physical_arc
    {U : Type} (vertices : FiniteListing U) (graph : ElectionAVOriginalRootedGraph U) :
    electionAVRootPartitionGraph (electionAVOriginalRootPartitionExtract vertices graph)=graph.val := by
  funext a b
  apply propext
  constructor
  · rintro ⟨C,ha,hb,edge⟩
    exact edge
  · intro edge
    obtain ⟨C,ha,hb⟩:=election_AV_rooted_SET_ENTIRE_EVERY_original_arc_lies_in_actual_root_COMPONENT_cell
      graph.val graph.property.1 a b edge
    exact ⟨C,ha,hb,edge⟩

theorem election_AV_rooted_SET_ENTIRE_original_compile_extract_GRAPH_inverse
    {U : Type} (vertices : FiniteListing U) (graph : ElectionAVOriginalRootedGraph U) :
    electionAVRootPartitionCompile vertices (electionAVOriginalRootPartitionExtract vertices graph)=graph :=
  Subtype.ext (election_AV_rooted_SET_ENTIRE_original_extract_then_independent_assembly_recovers_EVERY_physical_arc vertices graph)

/-- Every independent private cell is EXACTLY one whole root-deleted
component of the assembled graph; no assumed component grammar is used. -/
theorem election_AV_rooted_SET_ENTIRE_independent_assembly_recovers_ENTIRE_actual_root_COMPONENT_partition
    {U : Type} (data : ElectionAVRootPartitionAssembly U) :
    electionAVOriginalRootDeletedPartition (electionAVRootPartitionGraph data)=data.fst := by
  apply partition_ext
  intro u v
  constructor
  · intro path
    have tags:=election_AV_rooted_SET_ENTIRE_independent_root_PARTITION_deleted_support_path_preserves_actual_CELL data path
    exact Quotient.exact (Option.some.inj tags)
  · intro related
    let C:=Quotient.mk data.fst u
    have hv:Quotient.mk data.fst v=C:=(Quotient.sound related).symm
    let a:{w : Sum Unit U // electionAVRootPartitionCell data.fst C w}:=⟨Sum.inr u,rfl⟩
    let b:{w : Sum Unit U // electionAVRootPartitionCell data.fst C w}:=⟨Sum.inr v,hv⟩
    have path:=(data.snd C).property.2.2.2.1 a b
      (fun same=>by have bad:=congrArg Subtype.val same;cases bad)
      (fun same=>by have bad:=congrArg Subtype.val same;cases bad)
    apply reach_map Subtype.val _ path
    intro x y edge
    refine ⟨(fun same=>edge.1 (Subtype.ext same)),(fun same=>edge.2.1 (Subtype.ext same)),
      (fun same=>edge.2.2.1 (Subtype.ext same)),?_⟩
    rcases edge.2.2.2 with forward | backward
    · exact Or.inl ⟨C,x.property,y.property,forward⟩
    · exact Or.inr ⟨C,y.property,x.property,backward⟩

theorem election_AV_rooted_SET_ENTIRE_independent_partition_assembly_EXT_from_partition_and_EVERY_physical_arc
    {U : Type} (first second : ElectionAVRootPartitionAssembly U)
    (partitions : first.fst=second.fst) (graphs : electionAVRootPartitionGraph first=electionAVRootPartitionGraph second) : first=second := by
  rcases first with ⟨P,branches⟩
  rcases second with ⟨Q,other⟩
  change P=Q at partitions
  cases partitions
  apply congrArg (Sigma.mk P)
  funext C
  apply Subtype.ext
  funext a b
  apply propext
  exact (election_AV_rooted_SET_ENTIRE_independent_root_PARTITION_EVERY_branch_restriction ⟨P,branches⟩ C a b).symm.trans
    ((Iff.of_eq (congrFun (congrFun graphs a.val) b.val)).trans
      (election_AV_rooted_SET_ENTIRE_independent_root_PARTITION_EVERY_branch_restriction ⟨P,other⟩ C a b))

theorem election_AV_rooted_SET_ENTIRE_independent_original_root_PARTITION_and_ALL_branch_GRAPHS_extract_compile_inverse
    {U : Type} (vertices : FiniteListing U) (data : ElectionAVRootPartitionAssembly U) :
    electionAVOriginalRootPartitionExtract vertices (electionAVRootPartitionCompile vertices data)=data := by
  apply election_AV_rooted_SET_ENTIRE_independent_partition_assembly_EXT_from_partition_and_EVERY_physical_arc
  · exact election_AV_rooted_SET_ENTIRE_independent_assembly_recovers_ENTIRE_actual_root_COMPONENT_partition data
  · exact election_AV_rooted_SET_ENTIRE_original_extract_then_independent_assembly_recovers_EVERY_physical_arc vertices
      (electionAVRootPartitionCompile vertices data)

/-- BOTH full original-graph/independent-partition-and-branch maps. Every
physical label and arc is retained, including the singleton root/empty SET. -/
noncomputable def electionAVOriginalRootPartitionGraphLabels {U : Type} (vertices : FiniteListing U) :
    LabelIso (ElectionAVOriginalRootedGraph U) (ElectionAVRootPartitionAssembly U) where
  forward:=electionAVOriginalRootPartitionExtract vertices
  backward:=electionAVRootPartitionCompile vertices
  left_inverse:=election_AV_rooted_SET_ENTIRE_original_compile_extract_GRAPH_inverse vertices
  right_inverse:=election_AV_rooted_SET_ENTIRE_independent_original_root_PARTITION_and_ALL_branch_GRAPHS_extract_compile_inverse vertices

noncomputable def electionAVOriginalRootedGraphListing {U : Type} (vertices : FiniteListing U) :
    FiniteListing (ElectionAVOriginalRootedGraph U) :=
  let population:=sumListing unitListing vertices
  subtypeListing (relationListing population.elements population.complete)
    (fun E=>(∀ v,¬E v v)∧Strong E∧∀ r,T1T2Collapse E r)

noncomputable def electionAVRootPartitionBranchListing {U : Type} (vertices : FiniteListing U) (partition : Setoid U)
    (C : Quotient partition) : FiniteListing (ElectionAVOriginalRootBranchGraph
      {v : Sum Unit U // electionAVRootPartitionCell partition C v} (electionAVRootPartitionCellRoot partition C)) :=
  let population:=subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell partition C)
  subtypeListing (relationListing population.elements population.complete)
    (fun E=>(∀ v,¬E v v)∧Strong E∧(∀ r,T1T2Collapse E r)∧
      ElectionAVRootDeletedSupportConnected E (electionAVRootPartitionCellRoot partition C)∧
      ∃ v,v≠electionAVRootPartitionCellRoot partition C)

noncomputable def electionAVRootPartitionBranchesListing {U : Type} (vertices : FiniteListing U) (partition : Setoid U) :
    FiniteListing (ElectionAVRootPartitionBranches partition) :=
  generalPiListing (quotientListing vertices partition) (electionAVRootPartitionBranchListing vertices partition)

noncomputable def electionAVRootPartitionAssemblyListing {U : Type} (vertices : FiniteListing U) :
    FiniteListing (ElectionAVRootPartitionAssembly U) :=
  sigmaListing (unrootedPartitionListing vertices) (electionAVRootPartitionBranchesListing vertices)

/-- ALL original whole rooted graphs are counted ONCE by the complete
independent physical partition and genuine unmarked branch cells. Empty
private population and empty branch choices use the same finite census. -/
theorem election_AV_rooted_SET_ENTIRE_ALL_original_rooted_GRAPH_count_IS_complete_independent_physical_PARTITION_SUM_BRANCH_PRODUCT
    {U : Type} (vertices : FiniteListing U) :
    finiteCardinality ⟨electionAVOriginalRootedGraphListing vertices⟩=
      ((unrootedPartitionListing vertices).elements.map (fun partition=>
        ((quotientListing vertices partition).elements.map (fun C=>
          finiteCardinality ⟨electionAVRootPartitionBranchListing vertices partition C⟩)).prod)).sum := by
  let iso:=electionAVOriginalRootPartitionGraphLabels vertices
  rw [cardinality_bijection _ ⟨electionAVRootPartitionAssemblyListing vertices⟩
    iso.forward iso.backward iso.left_inverse iso.right_inverse,
    cardinality_sigma (unrootedPartitionListing vertices) (fun partition=>⟨electionAVRootPartitionBranchesListing vertices partition⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  exact cardinality_pi_general (quotientListing vertices partition)
    (fun C=>⟨electionAVRootPartitionBranchListing vertices partition C⟩) ⟨electionAVRootPartitionBranchesListing vertices partition⟩

/-- The extracted partition is natural on the ACTUAL root-deleted paths,
including arbitrary permutations of the whole independent private stock. -/
theorem election_AV_rooted_SET_ENTIRE_actual_root_COMPONENT_partition_commutes_WITH_ALL_original_private_relabelings
    {U : Type} (E : Sum Unit U→Sum Unit U→Prop) (labels : LabelIso U U) (u v : U) :
    (electionAVOriginalRootDeletedPartition (transportedRelation (electionNetworkProtectedAction labels) E)).r
      (labels.forward u) (labels.forward v) ↔ (electionAVOriginalRootDeletedPartition E).r u v := by
  have same:=iso_reach_iff ((electionAVOriginalSupportIso (transportedRelationIso (electionNetworkProtectedAction labels) E)).deleted (Sum.inl ()))
    (a:=Sum.inr u) (b:=Sum.inr v)
  exact same.symm

end


section
open Classical

def electionAVOriginalRootBranchRelabel {V W : Type} (source : FiniteListing V) (target : FiniteListing W)
    (root : V) (nextRoot : W) (labels : LabelIso V W) (fixed : labels.forward root=nextRoot)
    (graph : ElectionAVOriginalRootBranchGraph V root) : ElectionAVOriginalRootBranchGraph W nextRoot := by
  let iso:=transportedRelationIso labels graph.val
  refine ⟨transportedRelation labels graph.val,(fun v=>graph.property.1 (labels.backward v)),
    graph_iso_strong iso graph.property.2.1,
    (finite_strong_election_mode_iso source target .every iso graph.property.2.1).mp graph.property.2.2.1,?_,?_⟩
  · intro a b notA notB
    have first:labels.backward a≠root:=fun same=>notA ((labels.right_inverse a).symm.trans ((congrArg labels.forward same).trans fixed))
    have last:labels.backward b≠root:=fun same=>notB ((labels.right_inverse b).symm.trans ((congrArg labels.forward same).trans fixed))
    have moved:=(iso_reach_iff ((electionAVOriginalSupportIso iso).deleted root)).mp
      (graph.property.2.2.2.1 (labels.backward a) (labels.backward b) first last)
    change Reach (deleteVertex (UndirectedSupport (transportedRelation labels graph.val)) (labels.forward root))
      (labels.forward (labels.backward a)) (labels.forward (labels.backward b)) at moved
    simpa only [fixed,labels.right_inverse] using moved
  · obtain ⟨v,apart⟩:=graph.property.2.2.2.2
    exact ⟨labels.forward v,fun same=>apart (label_iso_injective labels (same.trans fixed.symm))⟩

noncomputable def electionAVOriginalRootBranchRelabelLabels {V W : Type}
    (source : FiniteListing V) (target : FiniteListing W) (root : V) (nextRoot : W)
    (labels : LabelIso V W) (fixed : labels.forward root=nextRoot) :
    LabelIso (ElectionAVOriginalRootBranchGraph V root) (ElectionAVOriginalRootBranchGraph W nextRoot) where
  forward:=electionAVOriginalRootBranchRelabel source target root nextRoot labels fixed
  backward:=electionAVOriginalRootBranchRelabel target source nextRoot root labels.symm
    ((congrArg labels.backward fixed).symm.trans (labels.left_inverse root))
  left_inverse graph:=Subtype.ext (transported_relation_roundtrip labels graph.val)
  right_inverse graph:=Subtype.ext (transported_relation_roundtrip labels.symm graph.val)

def electionAVRootPartitionCellStepLabels {U : Type} {permutation : LabelIso U U}
    (partition : EquivariantSetPartition permutation) (C : Quotient partition.val) :
    LabelIso {v : Sum Unit U // electionAVRootPartitionCell partition.val C v}
      {v : Sum Unit U // electionAVRootPartitionCell partition.val ((equivariantPartitionBlockPermutation partition).forward C) v} where
  forward v:=⟨(electionNetworkProtectedAction permutation).forward v.val,by
    rcases v with ⟨v,member⟩
    cases v with
    | inl p=>exact True.intro
    | inr u=>exact congrArg (equivariantPartitionBlockPermutation partition).forward member⟩
  backward v:=⟨(electionNetworkProtectedAction permutation).backward v.val,by
    rcases v with ⟨v,member⟩
    cases v with
    | inl p=>exact True.intro
    | inr u=>
      have same:=congrArg (equivariantPartitionBlockPermutation partition).backward member
      exact same.trans ((equivariantPartitionBlockPermutation partition).left_inverse C)⟩
  left_inverse v:=Subtype.ext ((electionNetworkProtectedAction permutation).left_inverse v.val)
  right_inverse v:=Subtype.ext ((electionNetworkProtectedAction permutation).right_inverse v.val)

noncomputable def electionAVRootPartitionBranchStep {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U}
    (partition : EquivariantSetPartition permutation) (C : Quotient partition.val) :
    ElectionAVOriginalRootBranchGraph {v : Sum Unit U // electionAVRootPartitionCell partition.val C v}
      (electionAVRootPartitionCellRoot partition.val C) →
    ElectionAVOriginalRootBranchGraph
      {v : Sum Unit U // electionAVRootPartitionCell partition.val ((equivariantPartitionBlockPermutation partition).forward C) v}
      (electionAVRootPartitionCellRoot partition.val ((equivariantPartitionBlockPermutation partition).forward C)) :=
  electionAVOriginalRootBranchRelabel
    (subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell partition.val C))
    (subtypeListing (sumListing unitListing vertices)
      (electionAVRootPartitionCell partition.val ((equivariantPartitionBlockPermutation partition).forward C)))
    (electionAVRootPartitionCellRoot partition.val C)
    (electionAVRootPartitionCellRoot partition.val ((equivariantPartitionBlockPermutation partition).forward C))
    (electionAVRootPartitionCellStepLabels partition C) rfl

abbrev ElectionAVEquivariantRootPartitionBranches {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U}
    (partition : EquivariantSetPartition permutation) :=
  EquivariantSection (equivariantPartitionBlockPermutation partition)
    (fun C=>ElectionAVOriginalRootBranchGraph {v : Sum Unit U // electionAVRootPartitionCell partition.val C v}
      (electionAVRootPartitionCellRoot partition.val C))
    (electionAVRootPartitionBranchStep vertices partition)

abbrev ElectionAVEquivariantRootPartitionAssembly {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :=
  Sigma (fun partition : EquivariantSetPartition permutation=>ElectionAVEquivariantRootPartitionBranches vertices partition)

def electionAVEquivariantRootPartitionPhysical {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (data : ElectionAVEquivariantRootPartitionAssembly vertices permutation) : ElectionAVRootPartitionAssembly U :=
  ⟨data.fst.val,data.snd.val⟩

theorem election_AV_rooted_SET_ENTIRE_original_fixed_GRAPH_DERIVES_actual_component_partition_equivariance
    {U : Type} (E : Sum Unit U→Sum Unit U→Prop) (permutation : LabelIso U U)
    (invariant : PermutationInvariant (electionNetworkProtectedAction permutation) E) :
    ∀ u v,(electionAVOriginalRootDeletedPartition E).r u v↔
      (electionAVOriginalRootDeletedPartition E).r (permutation.forward u) (permutation.forward v) := by
  have transported:transportedRelation (electionNetworkProtectedAction permutation) E=E:=
    (election_relation_ENTIRE_invariant_iff_transport_fixed (electionNetworkProtectedAction permutation) E).mp invariant
  intro u v
  have same:=election_AV_rooted_SET_ENTIRE_actual_root_COMPONENT_partition_commutes_WITH_ALL_original_private_relabelings E permutation u v
  rw [transported] at same
  exact same.symm

theorem election_AV_rooted_SET_ENTIRE_independent_equivariant_partition_BRANCH_section_DERIVES_whole_GRAPH_invariance
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (data : ElectionAVEquivariantRootPartitionAssembly vertices permutation) :
    PermutationInvariant (electionNetworkProtectedAction permutation)
      (electionAVRootPartitionGraph (electionAVEquivariantRootPartitionPhysical vertices permutation data)) := by
  intro a b
  constructor
  · rintro ⟨C,ha,hb,edge⟩
    let labels:=electionAVRootPartitionCellStepLabels data.fst C
    have moved:=(transportedRelationIso labels (data.snd.val C).val).edge_iff ⟨a,ha⟩ ⟨b,hb⟩
    change (data.snd.val C).val ⟨a,ha⟩ ⟨b,hb⟩↔
      (electionAVRootPartitionBranchStep vertices data.fst C (data.snd.val C)).val
        (labels.forward ⟨a,ha⟩) (labels.forward ⟨b,hb⟩) at moved
    rw [data.snd.property C] at moved
    exact ⟨(equivariantPartitionBlockPermutation data.fst).forward C,(labels.forward ⟨a,ha⟩).property,
      (labels.forward ⟨b,hb⟩).property,moved.mp edge⟩
  · rintro ⟨D,ha,hb,edge⟩
    obtain ⟨C,rfl⟩:∃ C,(equivariantPartitionBlockPermutation data.fst).forward C=D:=
      ⟨(equivariantPartitionBlockPermutation data.fst).backward D,(equivariantPartitionBlockPermutation data.fst).right_inverse D⟩
    let labels:=electionAVRootPartitionCellStepLabels data.fst C
    let x:{v : Sum Unit U // electionAVRootPartitionCell data.fst.val ((equivariantPartitionBlockPermutation data.fst).forward C) v}:=
      ⟨(electionNetworkProtectedAction permutation).forward a,ha⟩
    let y:{v : Sum Unit U // electionAVRootPartitionCell data.fst.val ((equivariantPartitionBlockPermutation data.fst).forward C) v}:=
      ⟨(electionNetworkProtectedAction permutation).forward b,hb⟩
    have moved:=(transportedRelationIso labels (data.snd.val C).val).symm.edge_iff x y
    change (electionAVRootPartitionBranchStep vertices data.fst C (data.snd.val C)).val x y↔
      (data.snd.val C).val (labels.backward x) (labels.backward y) at moved
    rw [data.snd.property C] at moved
    have old:electionAVRootPartitionGraph (electionAVEquivariantRootPartitionPhysical vertices permutation data)
        (labels.backward x).val (labels.backward y).val:=
      ⟨C,(labels.backward x).property,(labels.backward y).property,moved.mp edge⟩
    change electionAVRootPartitionGraph (electionAVEquivariantRootPartitionPhysical vertices permutation data)
      ((electionNetworkProtectedAction permutation).backward ((electionNetworkProtectedAction permutation).forward a))
      ((electionNetworkProtectedAction permutation).backward ((electionNetworkProtectedAction permutation).forward b)) at old
    simpa only [(electionNetworkProtectedAction permutation).left_inverse] using old

abbrev ElectionAVOriginalFixedRootedGraph {U : Type} (permutation : LabelIso U U) :=
  {graph : ElectionAVOriginalRootedGraph U // PermutationInvariant (electionNetworkProtectedAction permutation) graph.val}

noncomputable def electionAVOriginalFixedRootPartitionExtract {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (graph : ElectionAVOriginalFixedRootedGraph permutation) : ElectionAVEquivariantRootPartitionAssembly vertices permutation := by
  let partition:EquivariantSetPartition permutation:=⟨electionAVOriginalRootDeletedPartition graph.val.val,
    election_AV_rooted_SET_ENTIRE_original_fixed_GRAPH_DERIVES_actual_component_partition_equivariance graph.val.val permutation graph.property⟩
  refine ⟨partition,⟨(electionAVOriginalRootPartitionExtract vertices graph.val).snd,?_⟩⟩
  intro C
  apply Subtype.ext
  funext a b
  change graph.val.val ((electionNetworkProtectedAction permutation).backward a.val)
    ((electionNetworkProtectedAction permutation).backward b.val)=graph.val.val a.val b.val
  apply propext
  have same:=graph.property ((electionNetworkProtectedAction permutation).backward a.val)
    ((electionNetworkProtectedAction permutation).backward b.val)
  simpa only [(electionNetworkProtectedAction permutation).right_inverse] using same

noncomputable def electionAVFixedRootPartitionCompile {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (data : ElectionAVEquivariantRootPartitionAssembly vertices permutation) : ElectionAVOriginalFixedRootedGraph permutation :=
  ⟨electionAVRootPartitionCompile vertices (electionAVEquivariantRootPartitionPhysical vertices permutation data),
    election_AV_rooted_SET_ENTIRE_independent_equivariant_partition_BRANCH_section_DERIVES_whole_GRAPH_invariance vertices permutation data⟩

theorem election_AV_rooted_SET_ENTIRE_equivariant_root_PARTITION_assembly_EXT_by_complete_physical_data
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (first second : ElectionAVEquivariantRootPartitionAssembly vertices permutation)
    (same : electionAVEquivariantRootPartitionPhysical vertices permutation first=
      electionAVEquivariantRootPartitionPhysical vertices permutation second) : first=second := by
  rcases first with ⟨⟨P,hp⟩,⟨branches,cov⟩⟩
  rcases second with ⟨⟨Q,hq⟩,⟨other,otherCov⟩⟩
  have partitions:P=Q:=congrArg Sigma.fst same
  cases partitions
  have branchSame:branches=other:=by
    change (⟨P,branches⟩ : ElectionAVRootPartitionAssembly U)=⟨P,other⟩ at same
    exact eq_of_heq (Sigma.mk.inj same).2
  cases branchSame
  rfl

theorem election_AV_rooted_SET_ENTIRE_original_fixed_GRAPH_compile_extract_inverse
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (graph : ElectionAVOriginalFixedRootedGraph permutation) :
    electionAVFixedRootPartitionCompile vertices permutation (electionAVOriginalFixedRootPartitionExtract vertices permutation graph)=graph := by
  apply Subtype.ext
  exact election_AV_rooted_SET_ENTIRE_original_compile_extract_GRAPH_inverse vertices graph.val

theorem election_AV_rooted_SET_ENTIRE_independent_fixed_PARTITION_ALL_covariant_BRANCH_GRAPHS_extract_compile_inverse
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U)
    (data : ElectionAVEquivariantRootPartitionAssembly vertices permutation) :
    electionAVOriginalFixedRootPartitionExtract vertices permutation (electionAVFixedRootPartitionCompile vertices permutation data)=data := by
  apply election_AV_rooted_SET_ENTIRE_equivariant_root_PARTITION_assembly_EXT_by_complete_physical_data
  exact election_AV_rooted_SET_ENTIRE_independent_original_root_PARTITION_and_ALL_branch_GRAPHS_extract_compile_inverse vertices
    (electionAVEquivariantRootPartitionPhysical vertices permutation data)

noncomputable def electionAVOriginalFixedRootPartitionGraphLabels {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    LabelIso (ElectionAVOriginalFixedRootedGraph permutation) (ElectionAVEquivariantRootPartitionAssembly vertices permutation) where
  forward:=electionAVOriginalFixedRootPartitionExtract vertices permutation
  backward:=electionAVFixedRootPartitionCompile vertices permutation
  left_inverse:=election_AV_rooted_SET_ENTIRE_original_fixed_GRAPH_compile_extract_inverse vertices permutation
  right_inverse:=election_AV_rooted_SET_ENTIRE_independent_fixed_PARTITION_ALL_covariant_BRANCH_GRAPHS_extract_compile_inverse vertices permutation

theorem election_AV_rooted_SET_ENTIRE_actual_BRANCH_prefix_labels_preserve_real_roots
    {I : Type} (slots : LabelIso I I) (cells : I→Type) (roots : ∀ i,cells i)
    (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i)))
    (rootStep : ∀ i,(labels i).forward (roots i)=roots (slots.forward i)) (n : Nat) (i : I) :
    (electionRMTGammaPowerPrivateLabels slots cells labels n i).forward (roots i)=roots ((slots.power n).forward i) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change (labels ((slots.power n).forward i)).forward
      ((electionRMTGammaPowerPrivateLabels slots cells labels n i).forward (roots i))=_
    rw [ih,rootStep]
    rfl

theorem election_AV_rooted_SET_ENTIRE_BRANCH_fiber_equality_labels_preserve_real_roots
    {I : Type} (cells : I→Type) (roots : ∀ i,cells i) {i j : I} (same : i=j) :
    (fiberEqualityLabels cells same).forward (roots i)=roots j := by cases same;rfl

theorem election_AV_rooted_SET_ENTIRE_actual_BRANCH_return_labels_fix_real_root
    {I : Type} (indices : FiniteListing I) (slots : LabelIso I I) (cells : I→Type) (roots : ∀ i,cells i)
    (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i)))
    (rootStep : ∀ i,(labels i).forward (roots i)=roots (slots.forward i)) (orbit : PermutationOrbit slots) :
    (electionRMTGammaOrbitReturnPrivateLabels indices slots cells labels orbit).forward
      (roots (permutationOrbitRepresentative slots orbit))=roots (permutationOrbitRepresentative slots orbit) := by
  change (fiberEqualityLabels cells (finite_orbit_period_exact indices slots orbit).2.1).forward
    ((electionRMTGammaPowerPrivateLabels slots cells labels (finiteOrbitPeriod indices slots orbit)
      (permutationOrbitRepresentative slots orbit)).forward (roots (permutationOrbitRepresentative slots orbit)))=_
  rw [election_AV_rooted_SET_ENTIRE_actual_BRANCH_prefix_labels_preserve_real_roots slots cells roots labels rootStep]
  exact election_AV_rooted_SET_ENTIRE_BRANCH_fiber_equality_labels_preserve_real_roots cells roots _

def electionAVRootBranchPower {I : Type} (slots : LabelIso I I) (cells : I→Type) (roots : ∀ i,cells i)
    (vertices : ∀ i,FiniteListing (cells i)) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i)))
    (rootStep : ∀ i,(labels i).forward (roots i)=roots (slots.forward i)) (n : Nat) (i : I)
    (graph : ElectionAVOriginalRootBranchGraph (cells i) (roots i)) :
    ElectionAVOriginalRootBranchGraph (cells ((slots.power n).forward i)) (roots ((slots.power n).forward i)) :=
  electionAVOriginalRootBranchRelabel (vertices i) (vertices ((slots.power n).forward i)) (roots i) (roots ((slots.power n).forward i))
    (electionRMTGammaPowerPrivateLabels slots cells labels n i)
    (election_AV_rooted_SET_ENTIRE_actual_BRANCH_prefix_labels_preserve_real_roots slots cells roots labels rootStep n i) graph

theorem election_AV_rooted_SET_ENTIRE_actual_BRANCH_power_next
    {I : Type} (slots : LabelIso I I) (cells : I→Type) (roots : ∀ i,cells i)
    (vertices : ∀ i,FiniteListing (cells i)) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i)))
    (rootStep : ∀ i,(labels i).forward (roots i)=roots (slots.forward i)) (n : Nat) (i : I)
    (graph : ElectionAVOriginalRootBranchGraph (cells i) (roots i)) :
    electionAVOriginalRootBranchRelabel (vertices ((slots.power n).forward i)) (vertices (slots.forward ((slots.power n).forward i)))
      (roots ((slots.power n).forward i)) (roots (slots.forward ((slots.power n).forward i)))
      (labels ((slots.power n).forward i)) (rootStep ((slots.power n).forward i))
      (electionAVRootBranchPower slots cells roots vertices labels rootStep n i graph)=
        electionAVRootBranchPower slots cells roots vertices labels rootStep (n+1) i graph := Subtype.ext rfl

theorem election_AV_rooted_SET_ENTIRE_BRANCH_fiber_equality_graph_HEq
    {I : Type} (cells : I→Type) (roots : ∀ i,cells i) (vertices : ∀ i,FiniteListing (cells i))
    {i j : I} (same : i=j) (graph : ElectionAVOriginalRootBranchGraph (cells i) (roots i)) :
    HEq (electionAVOriginalRootBranchRelabel (vertices i) (vertices j) (roots i) (roots j) (fiberEqualityLabels cells same)
      (election_AV_rooted_SET_ENTIRE_BRANCH_fiber_equality_labels_preserve_real_roots cells roots same) graph) graph := by
  cases same
  exact heq_of_eq (Subtype.ext rfl)

abbrev ElectionAVRootBranchOrbitSection {I : Type} (indices : FiniteListing I) (slots : LabelIso I I)
    (cells : I→Type) (roots : ∀ i,cells i) (vertices : ∀ i,FiniteListing (cells i))
    (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i)))
    (rootStep : ∀ i,(labels i).forward (roots i)=roots (slots.forward i)) (orbit : PermutationOrbit slots) :=
  EquivariantSection (cyclicPermutation (finiteOrbitPeriod indices slots orbit) (finite_orbit_period_positive indices slots orbit))
    (fun k=>ElectionAVOriginalRootBranchGraph (cells ((electionRMTGammaSlotCycleLabels indices slots).forward ⟨orbit,k⟩))
      (roots ((electionRMTGammaSlotCycleLabels indices slots).forward ⟨orbit,k⟩)))
    (fun k=>reindexedSectionStep (electionRMTGammaSlotCycleLabels indices slots)
      (cyclicAtlasPermutation (finiteOrbitPeriod indices slots) (finite_orbit_period_positive indices slots)) slots
      (finite_orbit_coordinates_vertex_commutes indices slots)
      (fun i=>ElectionAVOriginalRootBranchGraph (cells i) (roots i))
      (fun i=>electionAVOriginalRootBranchRelabel (vertices i) (vertices (slots.forward i)) (roots i) (roots (slots.forward i))
        (labels i) (rootStep i)) ⟨orbit,k⟩)

abbrev ElectionAVActualReturnedRootBranch {I : Type} (indices : FiniteListing I) (slots : LabelIso I I)
    (cells : I→Type) (roots : ∀ i,cells i) (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i)))
    (orbit : PermutationOrbit slots) :=
  {graph : ElectionAVOriginalRootBranchGraph (cells (permutationOrbitRepresentative slots orbit)) (roots (permutationOrbitRepresentative slots orbit)) //
    transportedRelation (electionRMTGammaOrbitReturnPrivateLabels indices slots cells labels orbit) graph.val=graph.val}

noncomputable def electionAVRootBranchOrbitActualReturnLabels {I : Type} (indices : FiniteListing I) (slots : LabelIso I I)
    (cells : I→Type) (roots : ∀ i,cells i) (vertices : ∀ i,FiniteListing (cells i))
    (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i)))
    (rootStep : ∀ i,(labels i).forward (roots i)=roots (slots.forward i)) (orbit : PermutationOrbit slots) :
    LabelIso (ElectionAVRootBranchOrbitSection indices slots cells roots vertices labels rootStep orbit)
      (ElectionAVActualReturnedRootBranch indices slots cells roots labels orbit) := by
  let period:=finiteOrbitPeriod indices slots orbit
  let positive:=finite_orbit_period_positive indices slots orbit
  let origin:=permutationOrbitRepresentative slots orbit
  let fiber:=fun k : Fin period=>ElectionAVOriginalRootBranchGraph
    (cells ((electionRMTGammaSlotCycleLabels indices slots).forward ⟨orbit,k⟩))
    (roots ((electionRMTGammaSlotCycleLabels indices slots).forward ⟨orbit,k⟩))
  let step:=fun k=>reindexedSectionStep (electionRMTGammaSlotCycleLabels indices slots)
    (cyclicAtlasPermutation (finiteOrbitPeriod indices slots) (finite_orbit_period_positive indices slots)) slots
    (finite_orbit_coordinates_vertex_commutes indices slots)
    (fun i=>ElectionAVOriginalRootBranchGraph (cells i) (roots i))
    (fun i=>electionAVOriginalRootBranchRelabel (vertices i) (vertices (slots.forward i)) (roots i) (roots (slots.forward i))
      (labels i) (rootStep i)) ⟨orbit,k⟩
  let power:=fun n graph=>electionAVRootBranchPower slots cells roots vertices labels rootStep n origin graph
  let chart:=fun k : Fin period=>electionAVOriginalRootBranchRelabelLabels (vertices origin)
    (vertices ((slots.power k.val).forward origin)) (roots origin) (roots ((slots.power k.val).forward origin))
    (electionRMTGammaPowerPrivateLabels slots cells labels k.val origin)
    (election_AV_rooted_SET_ENTIRE_actual_BRANCH_prefix_labels_preserve_real_roots slots cells roots labels rootStep k.val origin)
  let returned:=electionAVOriginalRootBranchRelabelLabels (vertices origin) (vertices origin) (roots origin) (roots origin)
    (electionRMTGammaOrbitReturnPrivateLabels indices slots cells labels orbit)
    (election_AV_rooted_SET_ENTIRE_actual_BRANCH_return_labels_fix_real_root indices slots cells roots labels rootStep orbit)
  have next:∀ k : Fin period,∀ graph : ElectionAVOriginalRootBranchGraph (cells origin) (roots origin),
      HEq (step k ((chart k).forward graph)) (power (k.val+1) graph):=by
    intro k graph
    have cast:HEq (step k ((chart k).forward graph))
        (electionAVOriginalRootBranchRelabel (vertices ((slots.power k.val).forward origin))
          (vertices (slots.forward ((slots.power k.val).forward origin)))
          (roots ((slots.power k.val).forward origin)) (roots (slots.forward ((slots.power k.val).forward origin)))
          (labels ((slots.power k.val).forward origin)) (rootStep ((slots.power k.val).forward origin)) (power k.val graph)):=
      eqRec_heq (φ:=fun i=>ElectionAVOriginalRootBranchGraph (cells i) (roots i))
        (finite_orbit_coordinates_vertex_commutes indices slots ⟨orbit,k⟩).symm _
    exact cast.trans (heq_of_eq (election_AV_rooted_SET_ENTIRE_actual_BRANCH_power_next slots cells roots vertices labels rootStep k.val origin graph))
  have close:∀ graph : ElectionAVOriginalRootBranchGraph (cells origin) (roots origin),HEq (returned.forward graph) (power period graph):=by
    intro graph
    have composed:electionAVOriginalRootBranchRelabel (vertices ((slots.power period).forward origin)) (vertices origin)
        (roots ((slots.power period).forward origin)) (roots origin)
        (fiberEqualityLabels cells (finite_orbit_period_exact indices slots orbit).2.1)
        (election_AV_rooted_SET_ENTIRE_BRANCH_fiber_equality_labels_preserve_real_roots cells roots (finite_orbit_period_exact indices slots orbit).2.1)
        (power period graph)=returned.forward graph:=Subtype.ext rfl
    exact (heq_of_eq composed.symm).trans (election_AV_rooted_SET_ENTIRE_BRANCH_fiber_equality_graph_HEq cells roots vertices
      (finite_orbit_period_exact indices slots orbit).2.1 (power period graph))
  have zero:∀ k : Fin period,k.val=0→∀ graph : ElectionAVOriginalRootBranchGraph (cells origin) (roots origin),
      HEq ((chart k).forward graph) graph:=by
    intro k atZero graph
    exact (dependent_values_heq (fun n=>power n graph) atZero).trans (heq_of_eq (Subtype.ext rfl))
  have advance:∀ k : Fin period,k.val+1<period→∀ graph,step k ((chart k).forward graph)=
      (chart ((cyclicPermutation period positive).forward k)).forward graph:=by
    intro k before graph
    have successor:((cyclicPermutation period positive).forward k).val=k.val+1:=by
      rw [cyclic_permutation_value,Nat.mod_eq_of_lt before]
    exact eq_of_heq ((next k graph).trans (dependent_values_heq (fun n=>power n graph) successor.symm))
  have wrap:∀ k : Fin period,k.val+1=period→∀ graph,step k ((chart k).forward graph)=
      (chart ((cyclicPermutation period positive).forward k)).forward (returned.forward graph):=by
    intro k last graph
    have successor:((cyclicPermutation period positive).forward k).val=0:=by
      rw [cyclic_permutation_value,last,Nat.mod_self]
    exact eq_of_heq ((next k graph).trans ((dependent_values_heq (fun n=>power n graph) last).trans
      ((close graph).symm.trans (zero _ successor (returned.forward graph)).symm)))
  exact (electionRMTGammaCyclicChartReturnLabels period positive fiber step chart returned advance wrap).trans {
    forward point:=⟨point.val,congrArg Subtype.val point.property⟩
    backward point:=⟨point.val,Subtype.ext point.property⟩
    left_inverse _:=Subtype.ext rfl
    right_inverse _:=Subtype.ext rfl}

noncomputable def electionAVRootBranchFamilyActualReturnLabels {I : Type} (indices : FiniteListing I) (slots : LabelIso I I)
    (cells : I→Type) (roots : ∀ i,cells i) (vertices : ∀ i,FiniteListing (cells i))
    (labels : ∀ i,LabelIso (cells i) (cells (slots.forward i)))
    (rootStep : ∀ i,(labels i).forward (roots i)=roots (slots.forward i)) :
    LabelIso (EquivariantSection slots (fun i=>ElectionAVOriginalRootBranchGraph (cells i) (roots i))
      (fun i=>electionAVOriginalRootBranchRelabel (vertices i) (vertices (slots.forward i)) (roots i) (roots (slots.forward i)) (labels i) (rootStep i)))
      ((orbit : PermutationOrbit slots)→ElectionAVActualReturnedRootBranch indices slots cells roots labels orbit) := by
  let split:LabelIso (EquivariantSection slots (fun i=>ElectionAVOriginalRootBranchGraph (cells i) (roots i))
      (fun i=>electionAVOriginalRootBranchRelabel (vertices i) (vertices (slots.forward i)) (roots i) (roots (slots.forward i)) (labels i) (rootStep i)))
      ((orbit : PermutationOrbit slots)→ElectionAVRootBranchOrbitSection indices slots cells roots vertices labels rootStep orbit):=
    (equivariantSectionReindexLabels (electionRMTGammaSlotCycleLabels indices slots)
      (cyclicAtlasPermutation (finiteOrbitPeriod indices slots) (finite_orbit_period_positive indices slots)) slots
      (finite_orbit_coordinates_vertex_commutes indices slots)
      (fun i=>ElectionAVOriginalRootBranchGraph (cells i) (roots i))
      (fun i=>electionAVOriginalRootBranchRelabel (vertices i) (vertices (slots.forward i)) (roots i) (roots (slots.forward i)) (labels i) (rootStep i))).trans {
        forward family orbit:=⟨fun k=>family.val ⟨orbit,k⟩,fun k=>family.property ⟨orbit,k⟩⟩
        backward families:=⟨fun p=>(families p.fst).val p.snd,fun p=>(families p.fst).property p.snd⟩
        left_inverse _:=Subtype.ext rfl
        right_inverse _:=funext (fun _=>Subtype.ext rfl)}
  exact split.trans (dependentPiFiberwiseLabels _ _ (electionAVRootBranchOrbitActualReturnLabels indices slots cells roots vertices labels rootStep))

noncomputable def electionAVRootPartitionCellListing {U : Type} (vertices : FiniteListing U)
    (partition : Setoid U) (C : Quotient partition) :
    FiniteListing {v : Sum Unit U // electionAVRootPartitionCell partition C v} :=
  subtypeListing (sumListing unitListing vertices) (electionAVRootPartitionCell partition C)

noncomputable def electionAVEquivariantRootPartitionBranchesListing {U : Type} (vertices : FiniteListing U)
    {permutation : LabelIso U U} (partition : EquivariantSetPartition permutation) :
    FiniteListing (ElectionAVEquivariantRootPartitionBranches vertices partition) :=
  equivariantSectionListing (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)
    (fun C=>ElectionAVOriginalRootBranchGraph {v : Sum Unit U // electionAVRootPartitionCell partition.val C v}
      (electionAVRootPartitionCellRoot partition.val C))
    (electionAVRootPartitionBranchListing vertices partition.val) (electionAVRootPartitionBranchStep vertices partition)

noncomputable def electionAVEquivariantRootPartitionAssemblyListing {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    FiniteListing (ElectionAVEquivariantRootPartitionAssembly vertices permutation) :=
  sigmaListing (equivariantSetPartitionListing vertices permutation) (electionAVEquivariantRootPartitionBranchesListing vertices)

noncomputable def electionAVOriginalFixedRootedGraphListing {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    FiniteListing (ElectionAVOriginalFixedRootedGraph permutation) :=
  subtypeListing (electionAVOriginalRootedGraphListing vertices)
    (fun graph=>PermutationInvariant (electionNetworkProtectedAction permutation) graph.val)

abbrev ElectionAVRootPartitionReturnedBranch {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U}
    (partition : EquivariantSetPartition permutation) (orbit : PermutationOrbit (equivariantPartitionBlockPermutation partition)) :=
  ElectionAVActualReturnedRootBranch (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)
    (fun C=>{v : Sum Unit U // electionAVRootPartitionCell partition.val C v})
    (electionAVRootPartitionCellRoot partition.val) (electionAVRootPartitionCellStepLabels partition) orbit

noncomputable def electionAVRootPartitionReturnedBranchListing {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U}
    (partition : EquivariantSetPartition permutation) (orbit : PermutationOrbit (equivariantPartitionBlockPermutation partition)) :
    FiniteListing (ElectionAVRootPartitionReturnedBranch vertices partition orbit) :=
  subtypeListing (electionAVRootPartitionBranchListing vertices partition.val
    (permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition) orbit))
    (fun graph=>transportedRelation
      (electionRMTGammaOrbitReturnPrivateLabels (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)
        (fun C=>{v : Sum Unit U // electionAVRootPartitionCell partition.val C v}) (electionAVRootPartitionCellStepLabels partition) orbit) graph.val=graph.val)

noncomputable def electionAVRootPartitionBranchesActualReturnLabels {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U}
    (partition : EquivariantSetPartition permutation) :
    LabelIso (ElectionAVEquivariantRootPartitionBranches vertices partition)
      ((orbit : PermutationOrbit (equivariantPartitionBlockPermutation partition))→ElectionAVRootPartitionReturnedBranch vertices partition orbit) :=
  electionAVRootBranchFamilyActualReturnLabels (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)
    (fun C=>{v : Sum Unit U // electionAVRootPartitionCell partition.val C v}) (electionAVRootPartitionCellRoot partition.val)
    (electionAVRootPartitionCellListing vertices partition.val) (electionAVRootPartitionCellStepLabels partition) (fun _=>rfl)

/-- The complete fixed ORIGINAL rooted graph is BOTH ways an independent
equivariant private partition and ONE actual returned branch per cell orbit. -/
noncomputable def electionAVOriginalFixedRootPartitionReturnedGraphLabels {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    LabelIso (ElectionAVOriginalFixedRootedGraph permutation)
      (Sigma (fun partition : EquivariantSetPartition permutation=>
        (orbit : PermutationOrbit (equivariantPartitionBlockPermutation partition))→ElectionAVRootPartitionReturnedBranch vertices partition orbit)) :=
  (electionAVOriginalFixedRootPartitionGraphLabels vertices permutation).trans
    (fiberwiseLabelIso (electionAVRootPartitionBranchesActualReturnLabels vertices))

theorem election_AV_rooted_SET_ENTIRE_complete_covariant_BRANCH_section_IS_actual_returned_original_BRANCH_GRAPH_product
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U} (partition : EquivariantSetPartition permutation) :
    finiteCardinality ⟨electionAVEquivariantRootPartitionBranchesListing vertices partition⟩=
      ((permutationOrbitListing (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)).elements.map
        (fun orbit=>finiteCardinality ⟨electionAVRootPartitionReturnedBranchListing vertices partition orbit⟩)).prod := by
  let orbits:=permutationOrbitListing (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)
  let graphs:=electionAVRootPartitionReturnedBranchListing vertices partition
  let iso:=electionAVRootPartitionBranchesActualReturnLabels vertices partition
  exact (cardinality_bijection ⟨electionAVEquivariantRootPartitionBranchesListing vertices partition⟩
    ⟨generalPiListing orbits graphs⟩ iso.forward iso.backward iso.left_inverse iso.right_inverse).trans
      (cardinality_pi_general orbits (fun orbit=>⟨graphs orbit⟩) ⟨generalPiListing orbits graphs⟩)

theorem election_AV_rooted_SET_ENTIRE_ALL_original_FIXED_rooted_GRAPH_count_IS_complete_equivariant_PARTITION_SUM_actual_return_BRANCH_GRAPH_PRODUCT
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    finiteCardinality ⟨electionAVOriginalFixedRootedGraphListing vertices permutation⟩=
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition=>
        ((permutationOrbitListing (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)).elements.map
          (fun orbit=>finiteCardinality ⟨electionAVRootPartitionReturnedBranchListing vertices partition orbit⟩)).prod)).sum := by
  let iso:=electionAVOriginalFixedRootPartitionGraphLabels vertices permutation
  rw [cardinality_bijection _ ⟨electionAVEquivariantRootPartitionAssemblyListing vertices permutation⟩
    iso.forward iso.backward iso.left_inverse iso.right_inverse,
    cardinality_sigma (equivariantSetPartitionListing vertices permutation)
      (fun partition=>⟨electionAVEquivariantRootPartitionBranchesListing vertices partition⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  exact election_AV_rooted_SET_ENTIRE_complete_covariant_BRANCH_section_IS_actual_returned_original_BRANCH_GRAPH_product vertices partition

theorem election_AV_rooted_SET_ENTIRE_actual_protected_sigma_POWER_ALL_physical_coordinates
    {P U : Type} (permutation : LabelIso U U) (n : Nat) (v : Sum P U) :
    ((electionNetworkProtectedAction permutation).power n).forward v=
      (electionNetworkProtectedAction (permutation.power n)).forward v := by
  induction n with
  | zero=>cases v <;> rfl
  | succ n ih=>
    rw [label_power_succ_apply,ih]
    cases v <;> rfl

theorem election_AV_rooted_SET_ENTIRE_every_actual_root_COMPONENT_prefix_IS_sigma_POWER_on_ENTIRE_physical_branch
    {U : Type} {permutation : LabelIso U U} (partition : EquivariantSetPartition permutation) (n : Nat)
    (C : Quotient partition.val) (v : {v : Sum Unit U // electionAVRootPartitionCell partition.val C v}) :
    ((electionRMTGammaPowerPrivateLabels (equivariantPartitionBlockPermutation partition)
      (fun C=>{v : Sum Unit U // electionAVRootPartitionCell partition.val C v}) (electionAVRootPartitionCellStepLabels partition) n C).forward v).val=
      ((electionNetworkProtectedAction permutation).power n).forward v.val := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change (electionNetworkProtectedAction permutation).forward
      ((electionRMTGammaPowerPrivateLabels (equivariantPartitionBlockPermutation partition)
        (fun C=>{v : Sum Unit U // electionAVRootPartitionCell partition.val C v}) (electionAVRootPartitionCellStepLabels partition) n C).forward v).val=_
    rw [ih]
    rfl

theorem election_AV_rooted_SET_ENTIRE_root_COMPONENT_fiber_equality_keeps_every_physical_vertex
    {U : Type} (partition : Setoid U) {C D : Quotient partition} (same : C=D)
    (v : {v : Sum Unit U // electionAVRootPartitionCell partition C v}) :
    ((fiberEqualityLabels (fun C=>{v : Sum Unit U // electionAVRootPartitionCell partition C v}) same).forward v).val=v.val := by
  cases same
  rfl

/-- The returned branch action is the literal original sigma to its TRUE
component-orbit period on EVERY vertex, including its real protected root. -/
theorem election_AV_rooted_SET_ENTIRE_actual_returned_BRANCH_is_literal_sigma_to_TRUE_component_ORBIT_PERIOD_ALL_physical_vertices
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U} (partition : EquivariantSetPartition permutation)
    (orbit : PermutationOrbit (equivariantPartitionBlockPermutation partition))
    (v : {v : Sum Unit U // electionAVRootPartitionCell partition.val
      (permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition) orbit) v}) :
    ((electionRMTGammaOrbitReturnPrivateLabels (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)
      (fun C=>{v : Sum Unit U // electionAVRootPartitionCell partition.val C v}) (electionAVRootPartitionCellStepLabels partition) orbit).forward v).val=
      (electionNetworkProtectedAction (permutation.power (finiteOrbitPeriod (quotientListing vertices partition.val)
        (equivariantPartitionBlockPermutation partition) orbit))).forward v.val := by
  change ((fiberEqualityLabels (fun C=>{v : Sum Unit U // electionAVRootPartitionCell partition.val C v})
    (finite_orbit_period_exact (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit).2.1).forward
      ((electionRMTGammaPowerPrivateLabels (equivariantPartitionBlockPermutation partition)
        (fun C=>{v : Sum Unit U // electionAVRootPartitionCell partition.val C v}) (electionAVRootPartitionCellStepLabels partition)
        (finiteOrbitPeriod (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit)
        (permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition) orbit)).forward v)).val=_
  rw [election_AV_rooted_SET_ENTIRE_root_COMPONENT_fiber_equality_keeps_every_physical_vertex,
    election_AV_rooted_SET_ENTIRE_every_actual_root_COMPONENT_prefix_IS_sigma_POWER_on_ENTIRE_physical_branch,
    election_AV_rooted_SET_ENTIRE_actual_protected_sigma_POWER_ALL_physical_coordinates]

def electionAVRootPartitionCellSplitLabels {U : Type} (partition : Setoid U) (C : Quotient partition) :
    LabelIso {v : Sum Unit U // electionAVRootPartitionCell partition C v} (Sum Unit (PartitionBlock partition C)) where
  forward v:=match v with | ⟨.inl p,_⟩=>.inl p | ⟨.inr u,member⟩=>.inr ⟨u,member⟩
  backward v:=match v with | .inl p=>⟨.inl p,True.intro⟩ | .inr u=>⟨.inr u.val,u.property⟩
  left_inverse v:=by rcases v with ⟨v,member⟩;cases v <;> rfl
  right_inverse v:=by cases v <;> rfl

noncomputable def electionAVRootPartitionReturnInSum {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U}
    (partition : EquivariantSetPartition permutation) (orbit : PermutationOrbit (equivariantPartitionBlockPermutation partition)) :
    LabelIso (Sum Unit (PartitionBlock partition.val (permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition) orbit)))
      (Sum Unit (PartitionBlock partition.val (permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition) orbit))) :=
  let labels:=electionAVRootPartitionCellSplitLabels partition.val (permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition) orbit)
  labels.symm.trans ((electionRMTGammaOrbitReturnPrivateLabels (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)
    (fun C=>{v : Sum Unit U // electionAVRootPartitionCell partition.val C v}) (electionAVRootPartitionCellStepLabels partition) orbit).trans labels)

theorem election_AV_rooted_SET_ENTIRE_conjugated_actual_BRANCH_return_fixes_the_SAME_protected_root
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U} (partition : EquivariantSetPartition permutation)
    (orbit : PermutationOrbit (equivariantPartitionBlockPermutation partition)) (p : Unit) :
    (electionAVRootPartitionReturnInSum vertices partition orbit).forward (Sum.inl p)=Sum.inl p := by
  cases p
  change (electionAVRootPartitionCellSplitLabels partition.val (permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition) orbit)).forward
    ((electionRMTGammaOrbitReturnPrivateLabels (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)
      (fun C=>{v : Sum Unit U // electionAVRootPartitionCell partition.val C v}) (electionAVRootPartitionCellStepLabels partition) orbit).forward
        (electionAVRootPartitionCellRoot partition.val (permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition) orbit)))=Sum.inl ()
  rw [election_AV_rooted_SET_ENTIRE_actual_BRANCH_return_labels_fix_real_root (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition) _ (electionAVRootPartitionCellRoot partition.val)
    (electionAVRootPartitionCellStepLabels partition) (fun _=>rfl)]
  rfl

noncomputable def electionAVRootPartitionPrivateReturn {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U}
    (partition : EquivariantSetPartition permutation) (orbit : PermutationOrbit (equivariantPartitionBlockPermutation partition)) :
    LabelIso (PartitionBlock partition.val (permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition) orbit))
      (PartitionBlock partition.val (permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition) orbit)) :=
  electionAVOriginalGuardFixingOrdinaryLabels (electionAVRootPartitionReturnInSum vertices partition orbit)
    (election_AV_rooted_SET_ENTIRE_conjugated_actual_BRANCH_return_fixes_the_SAME_protected_root vertices partition orbit)

theorem election_AV_rooted_SET_ENTIRE_actual_returned_private_action_AND_SAME_root_ARE_full_branch_return
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U} (partition : EquivariantSetPartition permutation)
    (orbit : PermutationOrbit (equivariantPartitionBlockPermutation partition)) :
    electionNetworkProtectedAction (electionAVRootPartitionPrivateReturn vertices partition orbit)=electionAVRootPartitionReturnInSum vertices partition orbit :=
  election_AV_orbits_ENTIRE_guard_FIXING_labels_ARE_exact_full_PROTECTED_action _ _

theorem election_AV_rooted_SET_ENTIRE_split_physical_branch_commutes_WITH_actual_private_return
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U} (partition : EquivariantSetPartition permutation)
    (orbit : PermutationOrbit (equivariantPartitionBlockPermutation partition))
    (v : {v : Sum Unit U // electionAVRootPartitionCell partition.val (permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition) orbit) v}) :
    (electionAVRootPartitionCellSplitLabels partition.val (permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition) orbit)).forward
      ((electionRMTGammaOrbitReturnPrivateLabels (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)
        (fun C=>{v : Sum Unit U // electionAVRootPartitionCell partition.val C v}) (electionAVRootPartitionCellStepLabels partition) orbit).forward v)=
    (electionNetworkProtectedAction (electionAVRootPartitionPrivateReturn vertices partition orbit)).forward
      ((electionAVRootPartitionCellSplitLabels partition.val (permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition) orbit)).forward v) := by
  rw [election_AV_rooted_SET_ENTIRE_actual_returned_private_action_AND_SAME_root_ARE_full_branch_return]
  let labels:=electionAVRootPartitionCellSplitLabels partition.val (permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition) orbit)
  change labels.forward ((electionRMTGammaOrbitReturnPrivateLabels (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)
      (fun C=>{v : Sum Unit U // electionAVRootPartitionCell partition.val C v}) (electionAVRootPartitionCellStepLabels partition) orbit).forward v)=
    labels.forward ((electionRMTGammaOrbitReturnPrivateLabels (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)
      (fun C=>{v : Sum Unit U // electionAVRootPartitionCell partition.val C v}) (electionAVRootPartitionCellStepLabels partition) orbit).forward
        (labels.backward (labels.forward v)))
  rw [labels.left_inverse]

noncomputable def electionAVRootBranchInvariantRelabelLabels {V W : Type} (source : FiniteListing V) (target : FiniteListing W)
    (root : V) (nextRoot : W) (labels : LabelIso V W) (fixed : labels.forward root=nextRoot)
    (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v,labels.forward (first.forward v)=second.forward (labels.forward v)) :
    LabelIso {graph : ElectionAVOriginalRootBranchGraph V root // PermutationInvariant first graph.val}
      {graph : ElectionAVOriginalRootBranchGraph W nextRoot // PermutationInvariant second graph.val} :=
  restrictedLabelIso (electionAVOriginalRootBranchRelabelLabels source target root nextRoot labels fixed) _ _ (by
    intro graph
    constructor
    · exact transported_permutation_invariant labels first second commutes
    · intro invariant
      have back:=transported_permutation_invariant labels.symm second first
        (conjugate_backward_commutes labels first second commutes) invariant
      change PermutationInvariant first (transportedRelation labels.symm (transportedRelation labels graph.val)) at back
      rw [transported_relation_roundtrip] at back
      exact back)

noncomputable def electionAVRootPartitionReturnedBranchNativeFixedLabels {U : Type} (vertices : FiniteListing U)
    {permutation : LabelIso U U} (partition : EquivariantSetPartition permutation)
    (orbit : PermutationOrbit (equivariantPartitionBlockPermutation partition)) :
    LabelIso (ElectionAVRootPartitionReturnedBranch vertices partition orbit)
      {graph : ElectionAVOriginalRootBranchGraph
        (Sum Unit (PartitionBlock partition.val (permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition) orbit))) (Sum.inl ()) //
        PermutationInvariant (electionNetworkProtectedAction (electionAVRootPartitionPrivateReturn vertices partition orbit)) graph.val} := by
  let C:=permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition) orbit
  let returned:=electionRMTGammaOrbitReturnPrivateLabels (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)
    (fun C=>{v : Sum Unit U // electionAVRootPartitionCell partition.val C v}) (electionAVRootPartitionCellStepLabels partition) orbit
  let first:LabelIso (ElectionAVRootPartitionReturnedBranch vertices partition orbit)
      {graph : ElectionAVOriginalRootBranchGraph {v : Sum Unit U // electionAVRootPartitionCell partition.val C v}
        (electionAVRootPartitionCellRoot partition.val C) // PermutationInvariant returned graph.val}:={
    forward graph:=⟨graph.val,(election_relation_ENTIRE_invariant_iff_transport_fixed returned graph.val.val).mpr graph.property⟩
    backward graph:=⟨graph.val,(election_relation_ENTIRE_invariant_iff_transport_fixed returned graph.val.val).mp graph.property⟩
    left_inverse _:=Subtype.ext rfl
    right_inverse _:=Subtype.ext rfl}
  exact first.trans (electionAVRootBranchInvariantRelabelLabels (electionAVRootPartitionCellListing vertices partition.val C)
    (sumListing unitListing (partitionBlockListing vertices partition.val C))
    (electionAVRootPartitionCellRoot partition.val C) (Sum.inl ()) (electionAVRootPartitionCellSplitLabels partition.val C) rfl
    returned (electionNetworkProtectedAction (electionAVRootPartitionPrivateReturn vertices partition orbit))
    (election_AV_rooted_SET_ENTIRE_split_physical_branch_commutes_WITH_actual_private_return vertices partition orbit))

theorem election_AV_rooted_SET_ENTIRE_actual_returned_BRANCH_GRAPH_count_IS_genuine_original_Bprime_SOURCE_on_TRUE_private_return_PROFILE
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U} (partition : EquivariantSetPartition permutation)
    (orbit : PermutationOrbit (equivariantPartitionBlockPermutation partition)) :
    finiteCardinality ⟨electionAVRootPartitionReturnedBranchListing vertices partition orbit⟩=
      electionBOriginalWholeBlockNumericSourceCount true (actualPermutationNumericProfile
        (partitionBlockListing vertices partition.val (permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition) orbit))
        (electionAVRootPartitionPrivateReturn vertices partition orbit)) := by
  let C:=permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition) orbit
  let target:=electionAVOriginalRootBranchFixedListing (partitionBlockListing vertices partition.val C)
    (electionAVRootPartitionPrivateReturn vertices partition orbit)
  let iso:=electionAVRootPartitionReturnedBranchNativeFixedLabels vertices partition orbit
  exact (cardinality_bijection ⟨electionAVRootPartitionReturnedBranchListing vertices partition orbit⟩
    ⟨target⟩ iso.forward iso.backward iso.left_inverse iso.right_inverse).trans
      (election_AV_rooted_SET_ENTIRE_original_Bprime_numeric_counter_IS_complete_UNMARKED_original_root_BRANCH_fixed_GRAPH_count
        (partitionBlockListing vertices partition.val C) (electionAVRootPartitionPrivateReturn vertices partition orbit)).symm

/-- Complete ORIGINAL fixed-rooted graph census, using the genuine native
B-prime graph source at EACH actual component return. No fixed coefficient,
desired SET equation or source-model premise is assumed. -/
theorem election_AV_rooted_SET_ENTIRE_ALL_original_FIXED_rooted_GRAPH_count_IS_complete_equivariant_PARTITION_SUM_genuine_Bprime_SOURCE_return_PROFILE_PRODUCT
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    finiteCardinality ⟨electionAVOriginalFixedRootedGraphListing vertices permutation⟩=
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition=>
        ((permutationOrbitListing (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)).elements.map
          (fun orbit=>electionBOriginalWholeBlockNumericSourceCount true (actualPermutationNumericProfile
            (partitionBlockListing vertices partition.val (permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition) orbit))
            (electionAVRootPartitionPrivateReturn vertices partition orbit)))).prod)).sum := by
  rw [election_AV_rooted_SET_ENTIRE_ALL_original_FIXED_rooted_GRAPH_count_IS_complete_equivariant_PARTITION_SUM_actual_return_BRANCH_GRAPH_PRODUCT]
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  apply congrArg List.prod
  apply List.map_congr_left
  intro orbit _
  exact election_AV_rooted_SET_ENTIRE_actual_returned_BRANCH_GRAPH_count_IS_genuine_original_Bprime_SOURCE_on_TRUE_private_return_PROFILE vertices partition orbit

theorem election_AV_rooted_SET_ENTIRE_actual_private_return_IS_literal_original_sigma_TRUE_period_on_ALL_original_private_vertices
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U} (partition : EquivariantSetPartition permutation)
    (orbit : PermutationOrbit (equivariantPartitionBlockPermutation partition))
    (u : PartitionBlock partition.val (permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition) orbit)) :
    ((electionAVRootPartitionPrivateReturn vertices partition orbit).forward u).val=
      (permutation.power (finiteOrbitPeriod (quotientListing vertices partition.val)
        (equivariantPartitionBlockPermutation partition) orbit)).forward u.val := by
  let labels:=electionAVRootPartitionCellSplitLabels partition.val (permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition) orbit)
  let returned:=electionRMTGammaOrbitReturnPrivateLabels (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)
    (fun C=>{v : Sum Unit U // electionAVRootPartitionCell partition.val C v}) (electionAVRootPartitionCellStepLabels partition) orbit
  have full:=congrArg (fun p=>p.forward (Sum.inr u))
    (election_AV_rooted_SET_ENTIRE_actual_returned_private_action_AND_SAME_root_ARE_full_branch_return vertices partition orbit)
  have physical:=congrArg (fun w=>(labels.backward w).val) full
  change Sum.inr ((electionAVRootPartitionPrivateReturn vertices partition orbit).forward u).val=
    (labels.backward (labels.forward (returned.forward (labels.backward (Sum.inr u))))).val at physical
  rw [labels.left_inverse] at physical
  have power:=election_AV_rooted_SET_ENTIRE_actual_returned_BRANCH_is_literal_sigma_to_TRUE_component_ORBIT_PERIOD_ALL_physical_vertices
    vertices partition orbit (labels.backward (Sum.inr u))
  exact Sum.inr.inj (physical.trans power)

end


section
open Classical

def electionAVOriginalFixedRootedGraphRootSubsetLabels {U : Type} (permutation : LabelIso U U) :
    LabelIso (ElectionAVOriginalFixedRootedGraph permutation)
      {graph : RootSubsetGraph (Sum Unit U) (fun _=>True) // PermutationInvariant (electionNetworkProtectedAction permutation) graph.val} where
  forward graph:=⟨⟨graph.val.val,graph.val.property.2.1,graph.val.property.1,fun r _=>graph.val.property.2.2 r⟩,graph.property⟩
  backward graph:=⟨⟨graph.val.val,graph.val.property.2.1,graph.val.property.1,fun r=>graph.val.property.2.2 r True.intro⟩,graph.property⟩
  left_inverse _:=Subtype.ext (Subtype.ext rfl)
  right_inverse _:=Subtype.ext (Subtype.ext rfl)

theorem election_AV_rooted_SET_ENTIRE_original_fixed_root_GRAPH_stock_IS_same_original_F_C_rooted_count
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    finiteCardinality ⟨electionAVOriginalFixedRootedGraphListing vertices permutation⟩=
      electionRootedAllValidFixedNumber vertices permutation := by
  let population:=sumListing unitListing vertices
  let target:=subtypeListing (rootSubsetGraphListing population (fun _=>True))
    (fun graph=>PermutationInvariant (electionNetworkProtectedAction permutation) graph.val)
  let iso:=electionAVOriginalFixedRootedGraphRootSubsetLabels permutation
  have physical:finiteCardinality ⟨electionAVOriginalFixedRootedGraphListing vertices permutation⟩=
      actualAllValidStrongFixedNumber population (electionNetworkProtectedAction permutation):=
    cardinality_bijection _ ⟨target⟩ iso.forward iso.backward iso.left_inverse iso.right_inverse
  exact physical.trans (actual_all_valid_strong_fixed_number_ENTIRE_relabel population (optionListing vertices)
    (electionRMTRootedSingleGuardOptionLabels U) (electionNetworkProtectedAction permutation) (protectedOptionLabels permutation)
    (fun v=>by cases v <;> rfl))

/-- The complete independently equivariant partition/actual-return SOURCE
census. It is a proved graph count, not a replacement definition for MSET. -/
noncomputable def electionAVRootPartitionSourceCensus {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) : Nat :=
  ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition=>
    ((permutationOrbitListing (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)).elements.map
      (fun orbit=>electionBOriginalWholeBlockNumericSourceCount true (actualPermutationNumericProfile
        (partitionBlockListing vertices partition.val (permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition) orbit))
        (electionAVRootPartitionPrivateReturn vertices partition orbit)))).prod)).sum

theorem election_AV_rooted_SET_ENTIRE_same_original_F_C_rooted_count_IS_complete_actual_return_SOURCE_census
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    electionRootedAllValidFixedNumber vertices permutation=electionAVRootPartitionSourceCensus vertices permutation :=
  (election_AV_rooted_SET_ENTIRE_original_fixed_root_GRAPH_stock_IS_same_original_F_C_rooted_count vertices permutation).symm.trans
    (election_AV_rooted_SET_ENTIRE_ALL_original_FIXED_rooted_GRAPH_count_IS_complete_equivariant_PARTITION_SUM_genuine_Bprime_SOURCE_return_PROFILE_PRODUCT vertices permutation)

noncomputable def electionAVRootPartitionProfileSourceCensus (profile : NumericCycleProfile) : Nat :=
  electionAVRootPartitionSourceCensus (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)

theorem election_AV_rooted_SET_ENTIRE_profile_census_IS_same_original_numeric_rooted_graph_count (profile : NumericCycleProfile) :
    electionAVRootPartitionProfileSourceCensus profile=electionNumericRootedAllValidFixedNumber profile :=
  (election_AV_rooted_SET_ENTIRE_same_original_F_C_rooted_count_IS_complete_actual_return_SOURCE_census
    (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)).symm

theorem election_AV_rooted_SET_ENTIRE_complete_actual_return_SOURCE_census_models_EVERY_original_private_inventory
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) :
    electionAVRootPartitionSourceCensus vertices permutation=electionAVRootPartitionProfileSourceCensus profile :=
  (election_AV_rooted_SET_ENTIRE_same_original_F_C_rooted_count_IS_complete_actual_return_SOURCE_census vertices permutation).symm.trans
    ((election_rooted_all_valid_ENTIRE_numeric_profile_model vertices permutation profile same).trans
      (election_AV_rooted_SET_ENTIRE_profile_census_IS_same_original_numeric_rooted_graph_count profile).symm)

theorem election_AV_rooted_SET_ENTIRE_complete_SOURCE_census_invariant_UNDER_all_profile_presentations
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionAVRootPartitionProfileSourceCensus first=electionAVRootPartitionProfileSourceCensus second := by
  rw [election_AV_rooted_SET_ENTIRE_profile_census_IS_same_original_numeric_rooted_graph_count,
    election_AV_rooted_SET_ENTIRE_profile_census_IS_same_original_numeric_rooted_graph_count]
  exact election_numeric_rooted_all_valid_ENTIRE_profile_invariant first second same

theorem election_AV_rooted_SET_ENTIRE_actual_literal_F_C_rooted_SOURCE_ALL_profile_getters_ARE_normalized_complete_Bprime_return_census
    (bound : Nat) (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRationalCycleAllValidRootedResult bound) (unrestrictedCycleProfileWord profile)=
      if numericCycleProfileWeight profile≤bound then
        mkRat (electionAVRootPartitionProfileSourceCensus profile : Int) (numericCycleCentralizerFactor profile) else 0 := by
  rw [election_original_rooted_ENTIRE_actual_source_result_count]
  unfold electionOriginalRootedCycleCoefficient
  rw [election_AV_rooted_SET_ENTIRE_profile_census_IS_same_original_numeric_rooted_graph_count]

theorem election_AV_rooted_SET_ENTIRE_actual_literal_F_C_rooted_SOURCE_NATIVE_INTEGER_getter_IS_complete_return_census_ALL_cutoffs
    (bound : Nat) (profile : NumericCycleProfile) :
    electionBlockTreeRootedSourceCount bound profile=
      if numericCycleProfileWeight profile≤bound then electionAVRootPartitionProfileSourceCensus profile else 0 := by
  rw [election_block_tree_child_source_ENTIRE_literal_rooted_SOURCE_getter_ALL_profiles,
    election_AV_rooted_SET_ENTIRE_profile_census_IS_same_original_numeric_rooted_graph_count]

theorem election_AV_rooted_SET_ENTIRE_actual_canonical_ROOTED_cache_query_ALL_getters_normalized_complete_Bprime_return_census
    (state : ElectionRootedCycleCache) (canonical : ElectionRootedCycleCacheCanonical state) (bound : Nat) (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRootedCycleCacheQuery state bound).value (unrestrictedCycleProfileWord profile)=
      if numericCycleProfileWeight profile≤bound then
        mkRat (electionAVRootPartitionProfileSourceCensus profile : Int) (numericCycleCentralizerFactor profile) else 0 := by
  rw [election_rooted_cache_ENTIRE_query_actual_original_graph_get state canonical]
  unfold electionOriginalRootedCycleCoefficient
  rw [election_AV_rooted_SET_ENTIRE_profile_census_IS_same_original_numeric_rooted_graph_count]

theorem election_AV_rooted_SET_ENTIRE_actual_ROOTED_cache_AFTER_EVERY_history_ALL_getters_normalized_complete_Bprime_return_census
    (requests : List Nat) (bound : Nat) (profile : NumericCycleProfile) :
    electionRationalCycleGet (electionRootedCycleCacheQuery (electionRootedCycleCacheHistory requests) bound).value
      (unrestrictedCycleProfileWord profile)=
      if numericCycleProfileWeight profile≤bound then
        mkRat (electionAVRootPartitionProfileSourceCensus profile : Int) (numericCycleCentralizerFactor profile) else 0 :=
  election_AV_rooted_SET_ENTIRE_actual_canonical_ROOTED_cache_query_ALL_getters_normalized_complete_Bprime_return_census _
    (election_rooted_cache_ENTIRE_ALL_histories_actual_source_state requests) bound profile

/-- Complete univariate specialization: EVERY original private cycle type
and its exact original centralizer occurs at EVERY containing cutoff. -/
theorem election_AV_rooted_SET_ENTIRE_actual_literal_F_C_scalar_DEGREE_getter_IS_complete_normalized_cycle_CLASS_Bprime_return_census
    (bound n : Nat) (within : n≤bound) :
    electionAVCycleDegreeSeries (electionRationalCycleAllValidRootedResult bound) n=
      ((oeisArithmeticCyclePartitionListing n).elements.map (fun partition=>
        mkRat (electionAVRootPartitionProfileSourceCensus (cyclePartitionNumericProfile n partition) : Int)
          (numericCycleCentralizerFactor (cyclePartitionNumericProfile n partition)))).sum := by
  have complete:=election_AV_degree_ENTIRE_original_sparse_source_IS_complete_CYCLE_PARTITION_sum bound n within
    (electionRationalCycleAllValidRootedResult bound)
    (election_rational_cycle_ENTIRE_compose_unique bound _ _) (election_rational_cycle_ENTIRE_compose_ordered bound _ _)
    (election_rational_cycle_ENTIRE_compose_positive_keys bound _ _ (election_rational_cycle_ENTIRE_final_F_positive_keys bound)
      (election_rational_cycle_ENTIRE_C_iteration_positive_keys bound (bound+1)))
    (election_rational_cycle_ENTIRE_compose_bounded bound _ _)
  refine complete.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  rw [election_AV_rooted_SET_ENTIRE_actual_literal_F_C_rooted_SOURCE_ALL_profile_getters_ARE_normalized_complete_Bprime_return_census,
    cycle_partition_numeric_profile_weight,ite_eq_left within]

theorem election_AV_rooted_SET_ENTIRE_actual_literal_F_C_SOURCE_ALL_physical_permutations_normalized_independent_return_census
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (bound : Nat) :
    electionRationalCycleGet (electionRationalCycleAllValidRootedResult bound)
      (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation))=
      if vertices.elements.length≤bound then
        mkRat (electionAVRootPartitionSourceCensus vertices permutation : Int)
          (numericCycleCentralizerFactor (actualPermutationNumericProfile vertices permutation)) else 0 := by
  rw [election_AV_rooted_SET_ENTIRE_actual_literal_F_C_rooted_SOURCE_ALL_profile_getters_ARE_normalized_complete_Bprime_return_census,
    actual_permutation_numeric_profile_weight]
  rw [←election_AV_rooted_SET_ENTIRE_complete_actual_return_SOURCE_census_models_EVERY_original_private_inventory vertices permutation
    (actualPermutationNumericProfile vertices permutation) rfl]

theorem election_AV_rooted_SET_ENTIRE_actual_genuine_rooted_A_scalar_input_IS_literal_X_shift_of_SAME_F_C_SOURCE
    (bound n : Nat) (within : n≤bound) :
    electionAVCycleDegreeSeries (electionBlockTreeActualRootedArticulationSource bound) n=
      if n=0 then 0 else electionAVCycleDegreeSeries (electionRationalCycleAllValidRootedResult (bound-1)) (n-1) := by
  unfold electionBlockTreeActualRootedArticulationSource
  rw [election_AV_projection_ENTIRE_MUL_ALL_original_degree_coefficients bound n within,
    election_AV_projection_ENTIRE_Cauchy_ALL_original_sparse_pairs]
  change 1*electionRationalCycleObservation (electionRationalCycleAllValidRootedResult (bound-1))
    (fun word=>if 1+word.sum=n then 1 else 0)+0=_
  rw [Rat.one_mul,Rat.add_zero]
  by_cases zero:n=0
  · subst n
    rw [ite_eq_left rfl]
    have tests:(fun word : List Nat=>if 1+word.sum=0 then (1:Rat) else 0)=(fun _=>0):=by
      funext word
      rw [ite_eq_right (by omega)]
    rw [tests,election_rational_cycle_ENTIRE_observation_zero]
  · rw [ite_eq_right zero]
    apply congrArg (electionRationalCycleObservation _)
    funext word
    have same:1+word.sum=n↔word.sum=n-1:=by omega
    simp only [same]

/-- EVERY cell of the actual genuine A input used by the raw scalar caller
is the complete normalized B-prime-return census, with the SAME real root
shift and the actual N-minus-one ROOTED cutoff. This is not an iteration oracle. -/
theorem election_AV_rooted_SET_ENTIRE_actual_genuine_A_VECTOR_ALL_cells_ARE_complete_normalized_private_cycle_CLASS_return_SOURCE_census
    (bound n : Nat) (within : n≤bound) :
    rationalPolynomialRead (electionAVCycleDegreeVector bound (electionBlockTreeActualRootedArticulationSource bound)) n=
      if n=0 then 0 else
        ((oeisArithmeticCyclePartitionListing (n-1)).elements.map (fun partition=>
          mkRat (electionAVRootPartitionProfileSourceCensus (cyclePartitionNumericProfile (n-1) partition) : Int)
            (numericCycleCentralizerFactor (cyclePartitionNumericProfile (n-1) partition)))).sum := by
  rw [(election_AV_projection_ENTIRE_original_sparse_SOURCE_vector_ALL_degrees bound _).2 n within,
    election_AV_rooted_SET_ENTIRE_actual_genuine_rooted_A_scalar_input_IS_literal_X_shift_of_SAME_F_C_SOURCE bound n within]
  by_cases zero:n=0
  · rw [ite_eq_left zero,ite_eq_left zero]
  · rw [ite_eq_right zero,ite_eq_right zero]
    exact election_AV_rooted_SET_ENTIRE_actual_literal_F_C_scalar_DEGREE_getter_IS_complete_normalized_cycle_CLASS_Bprime_return_census
      (bound-1) (n-1) (by omega)

theorem election_AV_rooted_SET_ENTIRE_empty_original_PRIVATE_population_complete_SOURCE_census_IS_ONE
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (empty : ∀ _u : U,False) :
    electionAVRootPartitionSourceCensus vertices permutation=1 := by
  have single:∀ v : Sum Unit U,v=Sum.inl ():=by
    intro v
    cases v with
    | inl p=>cases p;rfl
    | inr u=>exact False.elim (empty u)
  let seed:ElectionAVOriginalFixedRootedGraph permutation:=⟨⟨(fun _ _=>False),(fun _ h=>h),
    (fun a b=>by rw [single a,single b];exact .refl),
    (fun r=>singleton_collapse (fun v=>(single v).trans (single r).symm))⟩,(fun _ _=>Iff.rfl)⟩
  have unique:∀ graph : ElectionAVOriginalFixedRootedGraph permutation,graph=seed:=by
    intro graph
    apply Subtype.ext
    apply Subtype.ext
    funext a b
    apply propext
    constructor
    · intro edge
      have same:a=b:=(single a).trans (single b).symm
      rw [←same] at edge
      exact graph.val.property.1 a edge
    · exact False.elim
  have count:finiteCardinality ⟨electionAVOriginalFixedRootedGraphListing vertices permutation⟩=1:=by
    rw [cardinality_from_listing _ (electionAVOriginalFixedRootedGraphListing vertices permutation),
      finite_listing_unique (electionAVOriginalFixedRootedGraphListing vertices permutation) seed unique]
    rfl
  exact (election_AV_rooted_SET_ENTIRE_same_original_F_C_rooted_count_IS_complete_actual_return_SOURCE_census vertices permutation).symm.trans
    ((election_AV_rooted_SET_ENTIRE_original_fixed_root_GRAPH_stock_IS_same_original_F_C_rooted_count vertices permutation).symm.trans count)

theorem election_AV_rooted_SET_ENTIRE_every_ZERO_weight_profile_complete_SOURCE_census_IS_ONE
    (profile : NumericCycleProfile) (zero : numericCycleProfileWeight profile=0) :
    electionAVRootPartitionProfileSourceCensus profile=1 := by
  apply election_AV_rooted_SET_ENTIRE_empty_original_PRIVATE_population_complete_SOURCE_census_IS_ONE
  intro v
  have positive:=finite_listing_positive (numericCycleProfileVertexListing profile) v
  rw [numeric_cycle_profile_vertex_weight,zero] at positive
  exact Nat.lt_irrefl 0 positive

def electionAVOriginalRootedGraphTransport {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U)
    (graph : ElectionAVOriginalRootedGraph U) : ElectionAVOriginalRootedGraph U :=
  ⟨transportedRelation (electionNetworkProtectedAction labels) graph.val,
    (fun v=>graph.property.1 ((electionNetworkProtectedAction labels).backward v)),
    graph_iso_strong (transportedRelationIso (electionNetworkProtectedAction labels) graph.val) graph.property.2.1,
    (finite_strong_election_mode_iso (sumListing unitListing vertices) (sumListing unitListing vertices) .every
      (transportedRelationIso (electionNetworkProtectedAction labels) graph.val) graph.property.2.1).mp graph.property.2.2⟩

def electionAVOriginalRootedGraphAction {U : Type} (vertices : FiniteListing U) :
    FiniteGroupAction (LabelIso U U) (ElectionAVOriginalRootedGraph U) where
  one:=(labelIsoPointAction U).one
  multiply:=(labelIsoPointAction U).multiply
  inverse:=(labelIsoPointAction U).inverse
  one_multiply:=(labelIsoPointAction U).one_multiply
  multiply_one:=(labelIsoPointAction U).multiply_one
  multiply_assoc:=(labelIsoPointAction U).multiply_assoc
  inverse_multiply:=(labelIsoPointAction U).inverse_multiply
  multiply_inverse:=(labelIsoPointAction U).multiply_inverse
  act:=electionAVOriginalRootedGraphTransport vertices
  one_act:=fun _=>Subtype.ext (by funext a b;cases a <;> cases b <;> rfl)
  multiply_act:=fun _ _ _=>Subtype.ext (by funext a b;cases a <;> cases b <;> rfl)

def electionAVOriginalRootedGraphActionFixedLabels {U : Type} (vertices : FiniteListing U) (labels : LabelIso U U) :
    LabelIso {graph : ElectionAVOriginalRootedGraph U // (electionAVOriginalRootedGraphAction vertices).act labels graph=graph}
      (ElectionAVOriginalFixedRootedGraph labels) where
  forward graph:=⟨graph.val,(election_relation_ENTIRE_invariant_iff_transport_fixed (electionNetworkProtectedAction labels) graph.val.val).mpr
    (congrArg Subtype.val graph.property)⟩
  backward graph:=⟨graph.val,Subtype.ext
    ((election_relation_ENTIRE_invariant_iff_transport_fixed (electionNetworkProtectedAction labels) graph.val.val).mp graph.property)⟩
  left_inverse _:=Subtype.ext rfl
  right_inverse _:=Subtype.ext rfl

theorem election_AV_rooted_SET_ENTIRE_genuine_original_ROOTED_graph_action_ORBITS_IFF_full_root_FIXING_GRAPH_ISO
    {U : Type} (vertices : FiniteListing U) (first second : ElectionAVOriginalRootedGraph U) :
    (∃ labels,(electionAVOriginalRootedGraphAction vertices).act labels first=second) ↔
      ∃ iso : GraphIso first.val second.val,iso.forward (Sum.inl ())=Sum.inl () := by
  constructor
  · rintro ⟨labels,same⟩
    have edges:=congrArg Subtype.val same
    refine ⟨{
      forward:=(electionNetworkProtectedAction labels).forward
      backward:=(electionNetworkProtectedAction labels).backward
      left_inverse:=(electionNetworkProtectedAction labels).left_inverse
      right_inverse:=(electionNetworkProtectedAction labels).right_inverse
      edge_iff:=?_},rfl⟩
    intro a b
    rw [←edges]
    exact (transportedRelationIso (electionNetworkProtectedAction labels) first.val).edge_iff a b
  · rintro ⟨iso,fixed⟩
    let physical:LabelIso (Sum Unit U) (Sum Unit U):=⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩
    have allFixed:∀ p,physical.forward (Sum.inl p)=Sum.inl p:=by intro p;cases p;exact fixed
    let labels:=electionAVOriginalGuardFixingOrdinaryLabels physical allFixed
    have full:electionNetworkProtectedAction labels=physical:=
      election_AV_orbits_ENTIRE_guard_FIXING_labels_ARE_exact_full_PROTECTED_action physical allFixed
    refine ⟨labels,Subtype.ext ?_⟩
    change transportedRelation (electionNetworkProtectedAction labels) first.val=second.val
    rw [full]
    funext a b
    exact propext (iso.symm.edge_iff a b).symm

noncomputable def electionAVOriginalRootedGraphOrbitCount {U : Type} (vertices : FiniteListing U) : Nat :=
  (groupActionOrbitListing (electionAVOriginalRootedGraphAction vertices) (electionAVOriginalRootedGraphListing vertices)).elements.length

theorem election_AV_rooted_SET_ENTIRE_complete_original_F_C_return_SOURCE_census_ALL_permutations_SUM_IS_true_rooted_GRAPH_orbits_times_FACTORIAL
    {U : Type} (vertices : FiniteListing U) :
    ((labelIsoListing vertices).elements.map (electionAVRootPartitionSourceCensus vertices)).sum=
      electionAVOriginalRootedGraphOrbitCount vertices*Factorial vertices.elements.length := by
  have counted:=finite_group_burnside_sum (electionAVOriginalRootedGraphAction vertices) (labelIsoListing vertices)
    (electionAVOriginalRootedGraphListing vertices)
  rw [label_iso_listing_factorial] at counted
  refine Eq.trans ?_ counted
  apply congrArg List.sum
  apply List.map_congr_left
  intro labels _
  have source:=(election_AV_rooted_SET_ENTIRE_same_original_F_C_rooted_count_IS_complete_actual_return_SOURCE_census vertices labels).symm.trans
    (election_AV_rooted_SET_ENTIRE_original_fixed_root_GRAPH_stock_IS_same_original_F_C_rooted_count vertices labels).symm
  rw [cardinality_from_listing _ (electionAVOriginalFixedRootedGraphListing vertices labels)] at source
  let iso:=electionAVOriginalRootedGraphActionFixedLabels vertices labels
  exact source.trans (bijection_listing_length _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse).symm

/-- Exact normalized cycle-class reindexing for ANY whole original
numeric count. This uses the complete original permutation fibres. -/
theorem election_AV_rooted_SET_ENTIRE_complete_normalized_cycle_CLASS_fraction_IS_exact_full_permutation_average
    {U : Type} (vertices : FiniteListing U) (evaluate : NumericCycleProfile→Nat) :
    ((oeisArithmeticCyclePartitionListing vertices.elements.length).elements.map (fun partition=>
      mkRat (evaluate (cyclePartitionNumericProfile vertices.elements.length partition) : Int)
        (numericCycleCentralizerFactor (cyclePartitionNumericProfile vertices.elements.length partition)))).sum=
      mkRat (((labelIsoListing vertices).elements.map (fun labels=>
        evaluate (cyclePartitionNumericProfile vertices.elements.length (actualCyclePartition vertices labels)))).sum : Int)
        (Factorial vertices.elements.length) := by
  have regroup:=election_AV_loops_ENTIRE_original_permutation_class_regrouping_ALL_natural_weights vertices
    (fun partition=>evaluate (cyclePartitionNumericProfile vertices.elements.length partition))
  rw [regroup,←sum_map_nat_cast,sum_mk_rat_common_den _ _ _ (factorial_nonzero vertices.elements.length)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  have normalized:=election_AV_degree_ENTIRE_fixed_count_OVER_centralizer_IS_full_class_fraction
    (cyclePartitionNumericProfile vertices.elements.length partition) (evaluate (cyclePartitionNumericProfile vertices.elements.length partition))
  rw [cycle_partition_numeric_profile_weight] at normalized
  exact normalized

theorem election_AV_rooted_SET_ENTIRE_actual_F_C_scalar_DEGREE_coefficient_IS_true_original_ROOTED_GRAPH_isomorphism_orbit_count
    {U : Type} (vertices : FiniteListing U) (bound : Nat) (within : vertices.elements.length≤bound) :
    electionAVCycleDegreeSeries (electionRationalCycleAllValidRootedResult bound) vertices.elements.length=
      (electionAVOriginalRootedGraphOrbitCount vertices : Rat) := by
  rw [election_AV_rooted_SET_ENTIRE_actual_literal_F_C_scalar_DEGREE_getter_IS_complete_normalized_cycle_CLASS_Bprime_return_census bound _ within,
    election_AV_rooted_SET_ENTIRE_complete_normalized_cycle_CLASS_fraction_IS_exact_full_permutation_average vertices electionAVRootPartitionProfileSourceCensus]
  have rows:∀ labels,labels∈(labelIsoListing vertices).elements→
      electionAVRootPartitionProfileSourceCensus (cyclePartitionNumericProfile vertices.elements.length (actualCyclePartition vertices labels))=
        electionAVRootPartitionSourceCensus vertices labels:=by
    intro labels _
    exact (election_AV_rooted_SET_ENTIRE_complete_actual_return_SOURCE_census_models_EVERY_original_private_inventory vertices labels _ rfl).symm
  rw [congrArg List.sum (List.map_congr_left rows),
    election_AV_rooted_SET_ENTIRE_complete_original_F_C_return_SOURCE_census_ALL_permutations_SUM_IS_true_rooted_GRAPH_orbits_times_FACTORIAL,
    Int.natCast_mul]
  have cancel:=Rat.mkRat_mul_right (n:=(electionAVOriginalRootedGraphOrbitCount vertices:Int)) (d:=1)
    (factorial_nonzero vertices.elements.length)
  simpa only [Nat.one_mul,mk_rat_integer,Rat.intCast_natCast] using cancel

section
attribute [local irreducible] electionAVOriginalRootedGraphOrbitCount electionBlockTreeActualRootedArticulationSource

/-- The SAME genuine scalar A input has integral coefficients counting
all original vertex-rooted graph isomorphism classes, with its literal
root shift. Public iterative production of that input remains separate. -/
theorem election_AV_rooted_SET_ENTIRE_actual_genuine_scalar_A_INPUT_ALL_degree_DEN_NUM_INTEGER_getters_count_original_ROOTED_GRAPH_orbits
    (bound n : Nat) (within : n≤bound) :
    let values:=electionAVCycleDegreeVector bound (electionBlockTreeActualRootedArticulationSource bound)
    let count:=if n=0 then 0 else electionAVOriginalRootedGraphOrbitCount (finListing (n-1))
    rationalPolynomialRead values n=(count:Rat) ∧ (rationalPolynomialRead values n).den=1 ∧
      (rationalPolynomialRead values n).num=(count:Int) ∧ (rationalPolynomialRead values n).floor.toNat=count := by
  dsimp only
  let count:=if n=0 then 0 else electionAVOriginalRootedGraphOrbitCount (finListing (n-1))
  have counted:rationalPolynomialRead (electionAVCycleDegreeVector bound (electionBlockTreeActualRootedArticulationSource bound)) n=(count:Rat):=by
    rw [(election_AV_projection_ENTIRE_original_sparse_SOURCE_vector_ALL_degrees bound _).2 n within,
      election_AV_rooted_SET_ENTIRE_actual_genuine_rooted_A_scalar_input_IS_literal_X_shift_of_SAME_F_C_SOURCE bound n within]
    by_cases zero:n=0
    · simp only [count,ite_eq_left zero]
      exact Rat.intCast_natCast 0
    · simp only [count,ite_eq_right zero]
      have source:=election_AV_rooted_SET_ENTIRE_actual_F_C_scalar_DEGREE_coefficient_IS_true_original_ROOTED_GRAPH_isomorphism_orbit_count
        (finListing (n-1)) (bound-1) (by rw [fin_listing_length];omega)
      rw [fin_listing_length] at source
      exact source
  refine ⟨counted,?_⟩
  rw [counted,←Rat.intCast_natCast,Rat.den_intCast,Rat.num_intCast,Rat.floor_intCast,Int.toNat_natCast]
  exact ⟨rfl,rfl,rfl⟩

end
end



section
open Classical

theorem election_AV_rooted_SET_ENTIRE_assignment_actual_return_cycle_inventory_IS_original_period_QUOTIENT
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U} {length : Nat} {anchor : U}
    (assignment : OrbitRegionAssignment permutation length anchor) :
    PermutationOrbitInventory (orbitAssignedRegionListing vertices assignment 0) (orbitAssignedReturn assignment)=
      fun q=>PermutationOrbitInventory vertices permutation ((length+1)*q) := by
  let regions:=orbitAssignedRegionListing vertices assignment 0
  let returned:=orbitAssignedReturn assignment
  let labels:=orbitReturnCycleLabels assignment (fun v=>by
    obtain ⟨n,_,exactReturn⟩:=finite_permutation_exact_period regions returned v
    exact ⟨n,exactReturn⟩)
  have periods : ∀ orbit,PermutationOrbitLength vertices permutation (labels.forward orbit)=
      (length+1)*PermutationOrbitLength regions returned orbit := by
    intro orbit
    let v:=permutationOrbitRepresentative returned orbit
    have lifted:=orbit_return_period_lift assignment v (finiteOrbitPeriod regions returned orbit)
      (finite_orbit_period_exact regions returned orbit)
    have mapped:permutationOrbitOf permutation v.val=labels.forward orbit:=
      congrArg labels.forward (permutation_orbit_representative_member returned orbit)
    have same:SamePermutationOrbit permutation v.val
        (permutationOrbitRepresentative permutation (labels.forward orbit)):=
      Quotient.exact (mapped.trans (permutation_orbit_representative_member permutation (labels.forward orbit)).symm)
    have atRepresentative:=(exact_period_constant_on_orbit permutation _ _ _ same).mp lifted
    rw [finite_orbit_length_eq_period,finite_orbit_length_eq_period]
    exact exact_permutation_period_unique permutation _ _ _
      (finite_orbit_period_exact vertices permutation (labels.forward orbit)) atRepresentative
  funext q
  apply weighted_sum_relabel (permutationOrbitListing regions returned) (permutationOrbitListing vertices permutation) labels
  intro orbit
  have same : PermutationOrbitLength regions returned orbit=q ↔
      PermutationOrbitLength vertices permutation (labels.forward orbit)=(length+1)*q := by
    rw [periods]
    constructor
    · intro h;rw [h]
    · exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ length)
  change (if PermutationOrbitLength regions returned orbit=q then (1:Nat) else 0)=
    (if PermutationOrbitLength vertices permutation (labels.forward orbit)=(length+1)*q then 1 else 0)
  by_cases h:PermutationOrbitLength regions returned orbit=q
  · rw [ite_eq_left h,ite_eq_left (same.mp h)]
  · rw [ite_eq_right h,ite_eq_right (fun k=>h (same.mpr k))]

theorem election_AV_rooted_SET_ENTIRE_actual_private_return_IS_existing_full_physical_orbit_return
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U} (partition : EquivariantSetPartition permutation)
    (orbit : PermutationOrbit (equivariantPartitionBlockPermutation partition)) :
    electionAVRootPartitionPrivateReturn vertices partition orbit=strongSetOrbitReturn vertices partition orbit := by
  apply label_iso_ext
  intro u
  apply Subtype.ext
  exact (election_AV_rooted_SET_ENTIRE_actual_private_return_IS_literal_original_sigma_TRUE_period_on_ALL_original_private_vertices vertices partition orbit u).trans
    (strong_set_orbit_return_value vertices partition orbit u).symm

theorem election_AV_rooted_SET_ENTIRE_single_component_ORBIT_actual_private_return_PROFILE_IS_original_quotient
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U} (length : Nat) (anchor : U)
    (partition : ExactSingleBlockOrbitPartition permutation length anchor)
    (orbit : PermutationOrbit (equivariantPartitionBlockPermutation partition.val)) :
    (actualPermutationNumericProfile
      (partitionBlockListing vertices partition.val.val (permutationOrbitRepresentative (equivariantPartitionBlockPermutation partition.val) orbit))
      (electionAVRootPartitionPrivateReturn vertices partition.val orbit)).multiplicity=
      (numericCycleProfileQuotient (actualPermutationNumericProfile vertices permutation) (length+1) (Nat.zero_lt_succ length)).multiplicity := by
  let slots:=equivariantPartitionBlockPermutation partition.val
  let C:=permutationOrbitRepresentative slots orbit
  obtain ⟨a,ha⟩:=Quotient.exists_rep C
  have exactAtA:=single_block_orbit_period_change_anchor partition.val anchor a (length+1) partition.property.1 partition.property.2
  have period:finiteOrbitPeriod (quotientListing vertices partition.val.val) slots orbit=length+1:=by
    apply exact_permutation_period_unique slots C
    · exact finite_orbit_period_exact (quotientListing vertices partition.val.val) slots orbit
    · simpa only [ha] using exactAtA
  let p:=blockPeriodSingleOrbitPartition partition.val a length
    (partition_single_block_orbit_change_anchor partition.val anchor a partition.property.1) exactAtA
  let assignment:=singleOrbitPartitionAssignment p
  let labels:LabelIso (PartitionBlock partition.val.val C) (OrbitAssignedRegion assignment 0):={
    forward u:=⟨u.val,by
      change singleOrbitPartitionPosition p u.val=0
      rw [←single_orbit_partition_position_anchor p]
      apply (single_orbit_partition_position_relation p u.val a).mp
      exact Quotient.exact (u.property.trans ha.symm)⟩
    backward u:=⟨u.val,by
      apply Eq.trans (b:=Quotient.mk partition.val.val a)
      · apply Quotient.sound
        exact (single_orbit_partition_position_relation p u.val a).mpr
          (u.property.trans (single_orbit_partition_position_anchor p).symm)
      · exact ha⟩
    left_inverse _:=Subtype.ext rfl
    right_inverse _:=Subtype.ext rfl}
  have commutes:∀ u,labels.forward ((electionAVRootPartitionPrivateReturn vertices partition.val orbit).forward u)=
      (orbitAssignedReturn assignment).forward (labels.forward u):=by
    intro u
    apply Subtype.ext
    change ((electionAVRootPartitionPrivateReturn vertices partition.val orbit).forward u).val=(permutation.power (length+1)).forward u.val
    rw [election_AV_rooted_SET_ENTIRE_actual_private_return_IS_literal_original_sigma_TRUE_period_on_ALL_original_private_vertices,period]
  exact (permutation_orbit_inventory_relabel (partitionBlockListing vertices partition.val.val C)
    (orbitAssignedRegionListing vertices assignment 0) labels _ _ commutes).trans
      (election_AV_rooted_SET_ENTIRE_assignment_actual_return_cycle_inventory_IS_original_period_QUOTIENT vertices assignment)


theorem election_AV_rooted_SET_ENTIRE_genuine_WHOLE_Bprime_SOURCE_count_inventory_invariant
    (first second : NumericCycleProfile) (same : first.multiplicity=second.multiplicity) :
    electionBOriginalWholeBlockNumericSourceCount true first=electionBOriginalWholeBlockNumericSourceCount true second := by
  let bound:=numericCycleProfileWeight first+numericCycleProfileWeight second
  have f:=election_B_source_ENTIRE_BOTH_independent_original_WHOLE_count_SPECIFICATION_ALL_profile_getters_ARE_full_original_GRAPH_counts_EVERY_N true bound first
  have g:=election_B_source_ENTIRE_BOTH_independent_original_WHOLE_count_SPECIFICATION_ALL_profile_getters_ARE_full_original_GRAPH_counts_EVERY_N true bound second
  rw [ite_eq_left (show numericCycleProfileWeight first≤bound by dsimp only [bound];omega)] at f
  rw [ite_eq_left (show numericCycleProfileWeight second≤bound by dsimp only [bound];omega)] at g
  rw [ggf_profile_word_inventory_equal _ _ same,numeric_centralizer_factor_profile_invariant _ _ same] at f
  have result:=congrArg (fun value : Rat=>(value*(numericCycleCentralizerFactor second : Rat)).floor.toNat) (f.symm.trans g)
  rw [election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    election_normalized_integer_ENTIRE_centralizer_cancel _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive _)),
    Rat.floor_intCast,Rat.floor_intCast,Int.toNat_natCast,Int.toNat_natCast] at result
  exact result

theorem election_AV_rooted_SET_ENTIRE_exact_single_component_ORBIT_complete_original_BRANCH_section_IS_genuine_Bprime_quotient_SOURCE
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U} (length : Nat) (anchor : U)
    (partition : ExactSingleBlockOrbitPartition permutation length anchor) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) :
    finiteCardinality ⟨electionAVEquivariantRootPartitionBranchesListing vertices partition.val⟩=
      electionBOriginalWholeBlockNumericSourceCount true (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length)) := by
  let slots:=equivariantPartitionBlockPermutation partition.val
  let orbit0:=permutationOrbitOf slots (Quotient.mk partition.val.val anchor)
  let singleton:FiniteListing (PermutationOrbit slots):=⟨[orbit0],by simp,fun orbit=>List.mem_singleton.mpr
    (transitive_permutation_unique_orbit slots (Quotient.mk partition.val.val anchor) partition.property.1 orbit)⟩
  let weight:=fun orbit=>finiteCardinality ⟨electionAVRootPartitionReturnedBranchListing vertices partition.val orbit⟩
  have reindex:=weighted_product_relabel
    (permutationOrbitListing (quotientListing vertices partition.val.val) slots) singleton (LabelIso.identity _) weight weight (fun _=>rfl)
  have product:=election_AV_rooted_SET_ENTIRE_complete_covariant_BRANCH_section_IS_actual_returned_original_BRANCH_GRAPH_product vertices partition.val
  have one:((singleton.elements.map weight).prod)=weight orbit0:=by
    change weight orbit0*1=weight orbit0
    exact Nat.mul_one _
  refine product.trans (reindex.trans (one.trans ?_))
  refine (election_AV_rooted_SET_ENTIRE_actual_returned_BRANCH_GRAPH_count_IS_genuine_original_Bprime_SOURCE_on_TRUE_private_return_PROFILE vertices partition.val orbit0).trans ?_
  apply election_AV_rooted_SET_ENTIRE_genuine_WHOLE_Bprime_SOURCE_count_inventory_invariant
  exact (election_AV_rooted_SET_ENTIRE_single_component_ORBIT_actual_private_return_PROFILE_IS_original_quotient vertices length anchor partition orbit0).trans
    (congrArg (fun inventory q=>inventory ((length+1)*q)) same)

abbrev ElectionAVExactSingleOrbitBranchPopulation {U : Type} (permutation : LabelIso U U) (length : Nat) (anchor : U)
    (vertices : FiniteListing U) :=
  Sigma (fun partition : ExactSingleBlockOrbitPartition permutation length anchor=>ElectionAVEquivariantRootPartitionBranches vertices partition.val)

noncomputable def electionAVExactSingleOrbitBranchPopulationListing {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (length : Nat) (anchor : U) :
    FiniteListing (ElectionAVExactSingleOrbitBranchPopulation permutation length anchor vertices) :=
  sigmaListing (exactSingleBlockOrbitListing vertices permutation length anchor)
    (fun partition=>electionAVEquivariantRootPartitionBranchesListing vertices partition.val)

noncomputable def electionAVExactSingleOrbitBranchNumber {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (length : Nat) (anchor : U) : Nat :=
  finiteCardinality ⟨electionAVExactSingleOrbitBranchPopulationListing vertices permutation length anchor⟩

theorem election_AV_rooted_SET_ENTIRE_exact_single_component_ORBIT_count_IS_full_physical_partition_SUM
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (length : Nat) (anchor : U) :
    electionAVExactSingleOrbitBranchNumber vertices permutation length anchor=
      ((exactSingleBlockOrbitListing vertices permutation length anchor).elements.map (fun partition=>
        finiteCardinality ⟨electionAVEquivariantRootPartitionBranchesListing vertices partition.val⟩)).sum :=
  cardinality_sigma (exactSingleBlockOrbitListing vertices permutation length anchor)
    (fun partition=>⟨electionAVEquivariantRootPartitionBranchesListing vertices partition.val⟩)
    ⟨electionAVExactSingleOrbitBranchPopulationListing vertices permutation length anchor⟩

theorem election_AV_rooted_SET_ENTIRE_exact_single_component_ORBIT_original_GRAPH_count_IS_exact_phase_times_Bprime_SOURCE
    {U I : Type} (vertices : FiniteListing U) (cycles : FiniteListing I) (witness : I)
    (permutation : LabelIso U U) (sizes : I→Nat) (positive : ∀ i,0<sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (length : Nat)
    (divides : ∀ i,length+1∣sizes i) (profile : NumericCycleProfile)
    (same : CycleIndexLengthInventory cycles sizes=profile.multiplicity) (anchor : U) :
    electionAVExactSingleOrbitBranchNumber vertices permutation length anchor=
      (length+1)^(cycles.elements.length-1)*electionBOriginalWholeBlockNumericSourceCount true
        (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length)) := by
  let offsets:=normalizedCycleOffsets cycles witness sizes length
  let chart:=normalizedCycleAtlas cycles witness permutation sizes positive atlas length divides
  let origin:=chart.labels.backward (orbitCycleOrigin length offsets 0)
  let parts:=exactSingleBlockOrbitListing vertices permutation length anchor
  let canonical:=exactSingleBlockOrbitListing vertices permutation length origin
  let labels:=exactSingleBlockOrbitAnchorLabels permutation length anchor origin
  have size:=bijection_listing_length parts canonical labels.forward labels.backward labels.left_inverse labels.right_inverse
  have canonicalSize:canonical.elements.length=(length+1)^(cycles.elements.length-1):=by
    exact (cardinality_from_listing ⟨canonical⟩ canonical).symm.trans
      (exact_single_block_orbit_partition_count vertices permutation length offsets chart)
  have inventory:PermutationOrbitInventory vertices permutation=profile.multiplicity:=
    (permutation_orbit_inventory_atlas vertices cycles permutation sizes positive atlas).trans same
  rw [election_AV_rooted_SET_ENTIRE_exact_single_component_ORBIT_count_IS_full_physical_partition_SUM]
  have entries:=congrArg List.sum (List.map_congr_left (l:=parts.elements) (fun partition _=>
    election_AV_rooted_SET_ENTIRE_exact_single_component_ORBIT_complete_original_BRANCH_section_IS_genuine_Bprime_quotient_SOURCE vertices length anchor partition profile inventory))
  exact entries.trans ((sum_map_constant _ _).trans (congrArg (fun n=>n*_) (size.trans canonicalSize)))

theorem election_AV_rooted_SET_ENTIRE_exact_single_component_ORBIT_original_GRAPH_count_ZERO_for_incompatible_occupied_cycle
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (length : Nat) (anchor vertex : U)
    (n : Nat) (returns : (permutation.power n).forward vertex=vertex) (missing : ¬length+1∣n) :
    electionAVExactSingleOrbitBranchNumber vertices permutation length anchor=0 := by
  apply cardinality_empty ⟨electionAVExactSingleOrbitBranchPopulationListing vertices permutation length anchor⟩
  intro population
  exact missing (partition_block_period_divides_occupied_return population.fst.val anchor vertex (length+1) n
    population.fst.property.2 (population.fst.property.1 (Quotient.mk population.fst.val.val vertex)) returns)

noncomputable def electionAVBprimeSingleOrbitContent (profile : NumericCycleProfile) (length : Nat) : Nat :=
  if numericCycleProfileCycleCount profile=0 then 0 else
    if NumericCycleProfileDivisible profile (length+1) then
      (length+1)^(numericCycleProfileCycleCount profile-1)*electionBOriginalWholeBlockNumericSourceCount true
        (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length)) else 0

theorem election_AV_rooted_SET_ENTIRE_exact_single_component_ORBIT_original_GRAPH_count_IS_complete_numeric_Bprime_CONTENT
    {U I : Type} (vertices : FiniteListing U) (cycles : FiniteListing I) (permutation : LabelIso U U)
    (sizes : I→Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (profile : NumericCycleProfile) (same : CycleIndexLengthInventory cycles sizes=profile.multiplicity)
    (length : Nat) (anchor : U) :
    electionAVExactSingleOrbitBranchNumber vertices permutation length anchor=electionAVBprimeSingleOrbitContent profile length := by
  have cycleCount:=numeric_cycle_profile_atlas_cycle_count vertices cycles permutation sizes positive atlas profile same
  have present:numericCycleProfileCycleCount profile≠0:=by
    rw [cycleCount]
    exact Nat.ne_of_gt (finite_listing_positive cycles (atlas.labels.forward anchor).fst)
  unfold electionAVBprimeSingleOrbitContent
  rw [ite_eq_right present]
  by_cases divisible:NumericCycleProfileDivisible profile (length+1)
  · rw [ite_eq_left divisible,cycleCount]
    exact election_AV_rooted_SET_ENTIRE_exact_single_component_ORBIT_original_GRAPH_count_IS_exact_phase_times_Bprime_SOURCE vertices cycles
      (atlas.labels.forward anchor).fst permutation sizes positive atlas length
      ((numeric_cycle_profile_divisible_model cycles sizes profile same (length+1)).mp divisible) profile same anchor
  · rw [ite_eq_right divisible]
    have incompatible:∃ i,¬length+1∣sizes i:=by
      by_cases found:∃ i,¬length+1∣sizes i
      · exact found
      · apply False.elim
        apply divisible
        apply (numeric_cycle_profile_divisible_model cycles sizes profile same (length+1)).mpr
        intro i
        by_cases fits:length+1∣sizes i
        · exact fits
        · exact False.elim (found ⟨i,fits⟩)
    obtain ⟨i,missing⟩:=incompatible
    let vertex:=atlas.labels.backward (cyclicAtlasOrigin sizes positive i)
    have returns:=(cycle_atlas_exact_period atlas vertex).2.1
    change (permutation.power (sizes (atlas.labels.forward (atlas.labels.backward (cyclicAtlasOrigin sizes positive i))).fst)).forward vertex=vertex at returns
    rw [atlas.labels.right_inverse] at returns
    exact election_AV_rooted_SET_ENTIRE_exact_single_component_ORBIT_original_GRAPH_count_ZERO_for_incompatible_occupied_cycle vertices permutation length anchor vertex (sizes i) returns missing


/-- Restriction to the ACTUAL extracted root-deleted component orbit;
all original graph conditions and every physical arc remain in the stock. -/
abbrev ElectionAVExactSingleOrbitOriginalRootedGraph {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (length : Nat) (anchor : U) :=
  {graph : ElectionAVOriginalFixedRootedGraph permutation //
    PartitionSingleBlockOrbit (electionAVOriginalFixedRootPartitionExtract vertices permutation graph).fst anchor ∧
      ExactPermutationPeriod (equivariantPartitionBlockPermutation (electionAVOriginalFixedRootPartitionExtract vertices permutation graph).fst)
        (Quotient.mk (electionAVOriginalFixedRootPartitionExtract vertices permutation graph).fst.val anchor) (length+1)}

noncomputable def electionAVExactSingleOrbitOriginalRootedGraphListing {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (length : Nat) (anchor : U) :
    FiniteListing (ElectionAVExactSingleOrbitOriginalRootedGraph vertices permutation length anchor) :=
  subtypeListing (electionAVOriginalFixedRootedGraphListing vertices permutation) _

noncomputable def electionAVOriginalRootedGraphPartitionRestrictionLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (predicate : EquivariantSetPartition permutation→Prop) :
    LabelIso {graph : ElectionAVOriginalFixedRootedGraph permutation // predicate (electionAVOriginalFixedRootPartitionExtract vertices permutation graph).fst}
      (Sigma (fun partition : {partition : EquivariantSetPartition permutation // predicate partition}=>
        ElectionAVEquivariantRootPartitionBranches vertices partition.val)) := by
  let restrict:=restrictedLabelIso (electionAVOriginalFixedRootPartitionGraphLabels vertices permutation)
    (fun graph=>predicate (electionAVOriginalFixedRootPartitionExtract vertices permutation graph).fst)
    (fun data=>predicate data.fst) (fun _=>Iff.rfl)
  let regroup:LabelIso {data : ElectionAVEquivariantRootPartitionAssembly vertices permutation // predicate data.fst}
      (Sigma (fun partition : {partition : EquivariantSetPartition permutation // predicate partition}=>
        ElectionAVEquivariantRootPartitionBranches vertices partition.val)):={
    forward data:=⟨⟨data.val.fst,data.property⟩,data.val.snd⟩
    backward data:=⟨⟨data.fst.val,data.snd⟩,data.fst.property⟩
    left_inverse data:=by rcases data with ⟨⟨partition,branches⟩,valid⟩;rfl
    right_inverse data:=by rcases data with ⟨⟨partition,valid⟩,branches⟩;rfl}
  exact restrict.trans regroup

noncomputable def electionAVExactSingleOrbitOriginalGraphBranchLabels {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (length : Nat) (anchor : U) :
    LabelIso (ElectionAVExactSingleOrbitOriginalRootedGraph vertices permutation length anchor)
      (ElectionAVExactSingleOrbitBranchPopulation permutation length anchor vertices) :=
  electionAVOriginalRootedGraphPartitionRestrictionLabels vertices permutation (fun partition=>
    PartitionSingleBlockOrbit partition anchor ∧ ExactPermutationPeriod (equivariantPartitionBlockPermutation partition)
      (Quotient.mk partition.val anchor) (length+1))

theorem election_AV_rooted_SET_ENTIRE_exact_single_component_ORBIT_original_FIXED_GRAPH_count_IS_complete_independent_BRANCH_population
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (length : Nat) (anchor : U) :
    finiteCardinality ⟨electionAVExactSingleOrbitOriginalRootedGraphListing vertices permutation length anchor⟩=
      electionAVExactSingleOrbitBranchNumber vertices permutation length anchor := by
  let iso:=electionAVExactSingleOrbitOriginalGraphBranchLabels vertices permutation length anchor
  exact cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse

noncomputable def electionAVBprimeAdamsOrbitCoefficient (profile : NumericCycleProfile) (length : Nat) : Rat :=
  if NumericCycleProfileDivisible profile (length+1) then mkRat 1 (length+1)*
    mkRat (electionBOriginalWholeBlockNumericSourceCount true
      (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length)) : Int)
      (numericCycleCentralizerFactor (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length))) else 0

theorem election_AV_rooted_SET_ENTIRE_numeric_single_component_ORBIT_Bprime_CONTENT_normalizes_TO_exact_ONE_over_d_Adams
    (profile : NumericCycleProfile) (length : Nat) (nonempty : numericCycleProfileCycleCount profile≠0) :
    mkRat (electionAVBprimeSingleOrbitContent profile length : Int) (numericCycleCentralizerFactor profile)=
      electionAVBprimeAdamsOrbitCoefficient profile length := by
  unfold electionAVBprimeSingleOrbitContent electionAVBprimeAdamsOrbitCoefficient
  rw [ite_eq_right nonempty]
  by_cases divisible:NumericCycleProfileDivisible profile (length+1)
  · rw [ite_eq_left divisible,ite_eq_left divisible,numeric_centralizer_quotient_dilation profile length nonempty divisible]
    exact election_focus_ENTIRE_phase_centralizer_cancel (length+1) (numericCycleProfileCycleCount profile)
      (numericCycleCentralizerFactor (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length)))
      (electionBOriginalWholeBlockNumericSourceCount true (numericCycleProfileQuotient profile (length+1) (Nat.zero_lt_succ length)))
      (Nat.zero_lt_succ length) (Nat.pos_of_ne_zero nonempty)
  · rw [ite_eq_right divisible,ite_eq_right divisible]
    exact Rat.zero_mkRat _

/-- ENTIRE original physical rooted fixed graphs, not a factor-only stock:
exact component periods and ALL private cycle profiles give (1/d)Adams_d(B').
The protected root is separate, so no private m1 guard occurs. -/
theorem election_AV_rooted_SET_ENTIRE_original_FIXED_GRAPH_single_component_ORBIT_full_centralizer_IS_genuine_Bprime_ADAMS
    {U I : Type} (vertices : FiniteListing U) (cycles : FiniteListing I) (permutation : LabelIso U U)
    (sizes : I→Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (profile : NumericCycleProfile) (same : CycleIndexLengthInventory cycles sizes=profile.multiplicity)
    (length : Nat) (anchor : U) :
    mkRat (finiteCardinality ⟨electionAVExactSingleOrbitOriginalRootedGraphListing vertices permutation length anchor⟩ : Int)
      (numericCycleCentralizerFactor profile)=electionAVBprimeAdamsOrbitCoefficient profile length := by
  have present:numericCycleProfileCycleCount profile≠0:=by
    rw [numeric_cycle_profile_atlas_cycle_count vertices cycles permutation sizes positive atlas profile same]
    exact Nat.ne_of_gt (finite_listing_positive cycles (atlas.labels.forward anchor).fst)
  rw [election_AV_rooted_SET_ENTIRE_exact_single_component_ORBIT_original_FIXED_GRAPH_count_IS_complete_independent_BRANCH_population,
    election_AV_rooted_SET_ENTIRE_exact_single_component_ORBIT_original_GRAPH_count_IS_complete_numeric_Bprime_CONTENT vertices cycles permutation sizes positive atlas profile same]
  exact election_AV_rooted_SET_ENTIRE_numeric_single_component_ORBIT_Bprime_CONTENT_normalizes_TO_exact_ONE_over_d_Adams profile length present


abbrev ElectionAVSingleOrbitOriginalRootedGraph {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (anchor : U) :=
  {graph : ElectionAVOriginalFixedRootedGraph permutation //
    PartitionSingleBlockOrbit (electionAVOriginalFixedRootPartitionExtract vertices permutation graph).fst anchor}

noncomputable def electionAVSingleOrbitOriginalRootedGraphListing {U : Type} (vertices : FiniteListing U)
    (permutation : LabelIso U U) (anchor : U) :
    FiniteListing (ElectionAVSingleOrbitOriginalRootedGraph vertices permutation anchor) :=
  subtypeListing (electionAVOriginalFixedRootedGraphListing vertices permutation) _

theorem election_AV_rooted_SET_ENTIRE_single_component_ORBIT_original_FIXED_GRAPH_count_IS_complete_ALL_exact_periods_SUM
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (anchor : U) :
    finiteCardinality ⟨electionAVSingleOrbitOriginalRootedGraphListing vertices permutation anchor⟩=
      ((finListing vertices.elements.length).elements.map (fun length=>
        finiteCardinality ⟨electionAVExactSingleOrbitOriginalRootedGraphListing vertices permutation length.val anchor⟩)).sum := by
  let partitions:=subtypeListing (equivariantSetPartitionListing vertices permutation)
    (fun partition=>PartitionSingleBlockOrbit partition anchor)
  let listing:=sigmaListing partitions (fun partition=>electionAVEquivariantRootPartitionBranchesListing vertices partition.val)
  let labels:=electionAVOriginalRootedGraphPartitionRestrictionLabels vertices permutation (fun partition=>PartitionSingleBlockOrbit partition anchor)
  have codes:=cardinality_bijection ⟨electionAVSingleOrbitOriginalRootedGraphListing vertices permutation anchor⟩
    ⟨listing⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  have sums:=cardinality_sigma partitions (fun partition=>⟨electionAVEquivariantRootPartitionBranchesListing vertices partition.val⟩) ⟨listing⟩
  refine codes.trans (sums.trans ((single_block_orbit_period_weighted_sum vertices permutation anchor
    (fun partition=>finiteCardinality ⟨electionAVEquivariantRootPartitionBranchesListing vertices partition⟩)).trans ?_))
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  exact (election_AV_rooted_SET_ENTIRE_exact_single_component_ORBIT_count_IS_full_physical_partition_SUM vertices permutation length.val anchor).symm.trans
    (election_AV_rooted_SET_ENTIRE_exact_single_component_ORBIT_original_FIXED_GRAPH_count_IS_complete_independent_BRANCH_population vertices permutation length.val anchor).symm

/-- All periods of the ACTUAL extracted single component orbit, at every
physical order, give the complete genuine B-prime Adams sum. -/
theorem election_AV_rooted_SET_ENTIRE_single_component_ORBIT_original_FIXED_GRAPH_full_normalized_count_IS_complete_Bprime_ADAMS_SUM
    {U I : Type} (vertices : FiniteListing U) (cycles : FiniteListing I) (permutation : LabelIso U U)
    (sizes : I→Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (profile : NumericCycleProfile) (same : CycleIndexLengthInventory cycles sizes=profile.multiplicity) (anchor : U) :
    mkRat (finiteCardinality ⟨electionAVSingleOrbitOriginalRootedGraphListing vertices permutation anchor⟩ : Int)
      (numericCycleCentralizerFactor profile)=
      ((finListing vertices.elements.length).elements.map (fun length=>electionAVBprimeAdamsOrbitCoefficient profile length.val)).sum := by
  rw [election_AV_rooted_SET_ENTIRE_single_component_ORBIT_original_FIXED_GRAPH_count_IS_complete_ALL_exact_periods_SUM]
  rw [←sum_map_nat_cast]
  rw [sum_mk_rat_common_den _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  exact election_AV_rooted_SET_ENTIRE_original_FIXED_GRAPH_single_component_ORBIT_full_centralizer_IS_genuine_Bprime_ADAMS
    vertices cycles permutation sizes positive atlas profile same length.val anchor

end


section
open Classical

abbrev ElectionAVPhysicalRootPartitionBranch {U : Type} (partition : Setoid U) (C : Quotient partition) :=
  ElectionAVOriginalRootBranchGraph {v : Sum Unit U // electionAVRootPartitionCell partition C v}
    (electionAVRootPartitionCellRoot partition C)

noncomputable def electionAVRestrictedRootPartitionCellLabels {U : Type} {permutation : LabelIso U U}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val)
    (C : Quotient (restrictSetPartition partition.val selected.val)) :
    LabelIso {v : Sum Unit {u : U // selected.val u} // electionAVRootPartitionCell (restrictSetPartition partition.val selected.val) C v}
      {v : Sum Unit U // electionAVRootPartitionCell partition.val (restrictedPartitionBlockEmbedding partition.val selected.val C) v} := by
  let privateLabels:=restrictedPartitionFiberLabels partition selected saturated C
  let full:LabelIso (Sum Unit (PartitionBlock (restrictSetPartition partition.val selected.val) C))
      (Sum Unit (PartitionBlock partition.val (restrictedPartitionBlockEmbedding partition.val selected.val C))):={
    forward v:=match v with | .inl p=>.inl p | .inr u=>.inr (privateLabels.forward u)
    backward v:=match v with | .inl p=>.inl p | .inr u=>.inr (privateLabels.backward u)
    left_inverse v:=by cases v with | inl p=>rfl | inr u=>exact congrArg Sum.inr (privateLabels.left_inverse u)
    right_inverse v:=by cases v with | inl p=>rfl | inr u=>exact congrArg Sum.inr (privateLabels.right_inverse u)}
  exact (electionAVRootPartitionCellSplitLabels (restrictSetPartition partition.val selected.val) C).trans
    (full.trans (electionAVRootPartitionCellSplitLabels partition.val (restrictedPartitionBlockEmbedding partition.val selected.val C)).symm)

noncomputable def electionAVRestrictedRootPartitionBranchLabels {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val)
    (C : Quotient (restrictSetPartition partition.val selected.val)) :
    LabelIso (ElectionAVPhysicalRootPartitionBranch (restrictSetPartition partition.val selected.val) C)
      (ElectionAVPhysicalRootPartitionBranch partition.val (restrictedPartitionBlockEmbedding partition.val selected.val C)) :=
  electionAVOriginalRootBranchRelabelLabels
    (electionAVRootPartitionCellListing (subtypeListing vertices selected.val) (restrictSetPartition partition.val selected.val) C)
    (electionAVRootPartitionCellListing vertices partition.val (restrictedPartitionBlockEmbedding partition.val selected.val C))
    (electionAVRootPartitionCellRoot (restrictSetPartition partition.val selected.val) C)
    (electionAVRootPartitionCellRoot partition.val (restrictedPartitionBlockEmbedding partition.val selected.val C))
    (electionAVRestrictedRootPartitionCellLabels partition selected saturated C) rfl

abbrev ElectionAVSelectedRootPartitionBranches {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) :=
  EquivariantSection
    (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition) (equivariantPartitionBlockSelection partition selected saturated))
    (fun C=>ElectionAVPhysicalRootPartitionBranch partition.val C.val)
    (restrictedSectionStep (equivariantPartitionBlockPermutation partition) (equivariantPartitionBlockSelection partition selected saturated)
      (fun C=>ElectionAVPhysicalRootPartitionBranch partition.val C) (electionAVRootPartitionBranchStep vertices partition))

theorem election_AV_rooted_SET_ENTIRE_restricted_physical_BRANCH_steps_commute
    {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val)
    (C : Quotient (restrictSetPartition partition.val selected.val))
    (graph : ElectionAVPhysicalRootPartitionBranch (restrictSetPartition partition.val selected.val) C) :
    reindexedSectionStep (restrictedPartitionBlockLabels partition selected saturated)
      (equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition selected))
      (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition) (equivariantPartitionBlockSelection partition selected saturated))
      (restricted_partition_block_labels_commutes partition selected saturated)
      (fun C=>ElectionAVPhysicalRootPartitionBranch partition.val C.val)
      (restrictedSectionStep (equivariantPartitionBlockPermutation partition) (equivariantPartitionBlockSelection partition selected saturated)
        (fun C=>ElectionAVPhysicalRootPartitionBranch partition.val C) (electionAVRootPartitionBranchStep vertices partition)) C
      ((electionAVRestrictedRootPartitionBranchLabels vertices partition selected saturated C).forward graph)=
    (electionAVRestrictedRootPartitionBranchLabels vertices partition selected saturated
      ((equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition selected)).forward C)).forward
      (electionAVRootPartitionBranchStep (subtypeListing vertices selected.val) (equivariantPartitionRestriction partition selected) C graph) := by
  revert graph
  induction C using Quotient.inductionOn with
  | h v=>
    intro graph
    change electionAVRootPartitionBranchStep vertices partition (Quotient.mk partition.val v.val)
      ((electionAVRestrictedRootPartitionBranchLabels vertices partition selected saturated (Quotient.mk _ v)).forward graph)=
      (electionAVRestrictedRootPartitionBranchLabels vertices partition selected saturated
        (Quotient.mk _ ((invariantSubsetPermutation permutation selected).forward v))).forward
        (electionAVRootPartitionBranchStep (subtypeListing vertices selected.val) (equivariantPartitionRestriction partition selected)
          (Quotient.mk _ v) graph)
    apply Subtype.ext
    funext a b
    rcases a with ⟨a,ha⟩
    rcases b with ⟨b,hb⟩
    cases a <;> cases b <;> rfl

noncomputable def electionAVRestrictedRootPartitionBranchesLabels {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) :
    LabelIso (ElectionAVEquivariantRootPartitionBranches (subtypeListing vertices selected.val) (equivariantPartitionRestriction partition selected))
      (ElectionAVSelectedRootPartitionBranches vertices partition selected saturated) :=
  (equivariantSectionFiberLabels
    (equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition selected))
    (fun C=>ElectionAVPhysicalRootPartitionBranch (restrictSetPartition partition.val selected.val) C)
    (fun C=>ElectionAVPhysicalRootPartitionBranch partition.val (restrictedPartitionBlockEmbedding partition.val selected.val C))
    (electionAVRootPartitionBranchStep (subtypeListing vertices selected.val) (equivariantPartitionRestriction partition selected))
    (reindexedSectionStep (restrictedPartitionBlockLabels partition selected saturated) _ _
      (restricted_partition_block_labels_commutes partition selected saturated)
      (fun C=>ElectionAVPhysicalRootPartitionBranch partition.val C.val)
      (restrictedSectionStep (equivariantPartitionBlockPermutation partition) (equivariantPartitionBlockSelection partition selected saturated)
        (fun C=>ElectionAVPhysicalRootPartitionBranch partition.val C) (electionAVRootPartitionBranchStep vertices partition)))
    (fun C=>electionAVRestrictedRootPartitionBranchLabels vertices partition selected saturated C)
    (election_AV_rooted_SET_ENTIRE_restricted_physical_BRANCH_steps_commute vertices partition selected saturated)).trans
    (equivariantSectionReindexLabels (restrictedPartitionBlockLabels partition selected saturated) _ _
      (restricted_partition_block_labels_commutes partition selected saturated)
      (fun C=>ElectionAVPhysicalRootPartitionBranch partition.val C.val)
      (restrictedSectionStep (equivariantPartitionBlockPermutation partition) (equivariantPartitionBlockSelection partition selected saturated)
        (fun C=>ElectionAVPhysicalRootPartitionBranch partition.val C) (electionAVRootPartitionBranchStep vertices partition))).symm

noncomputable def electionAVRootPartitionBranchesSplitLabels {U : Type} (vertices : FiniteListing U) {permutation : LabelIso U U}
    (partition : EquivariantSetPartition permutation) (selected : InvariantPredicate permutation)
    (saturated : PartitionSaturated partition.val selected.val) :
    LabelIso (ElectionAVEquivariantRootPartitionBranches vertices partition)
      (ElectionAVEquivariantRootPartitionBranches (subtypeListing vertices selected.val) (equivariantPartitionRestriction partition selected) ×
        ElectionAVEquivariantRootPartitionBranches (subtypeListing vertices (fun v=>¬selected.val v))
          (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))) := by
  let selection:=equivariantPartitionBlockSelection partition selected saturated
  let split:=equivariantSectionSplitLabels (equivariantPartitionBlockPermutation partition) selection
    (fun C=>ElectionAVPhysicalRootPartitionBranch partition.val C) (electionAVRootPartitionBranchStep vertices partition)
  let left:=(electionAVRestrictedRootPartitionBranchesLabels vertices partition selected saturated).symm
  have right:LabelIso
      (EquivariantSection
        (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition)
          (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) selection))
        (fun C=>ElectionAVPhysicalRootPartitionBranch partition.val C.val)
        (restrictedSectionStep (equivariantPartitionBlockPermutation partition)
          (complementInvariantPredicate (equivariantPartitionBlockPermutation partition) selection)
          (fun C=>ElectionAVPhysicalRootPartitionBranch partition.val C) (electionAVRootPartitionBranchStep vertices partition)))
      (ElectionAVEquivariantRootPartitionBranches (subtypeListing vertices (fun v=>¬selected.val v))
        (equivariantPartitionRestriction partition (complementInvariantPredicate permutation selected))):=by
    have labels:=(electionAVRestrictedRootPartitionBranchesLabels vertices partition
      (complementInvariantPredicate permutation selected) (complementPartitionSaturated partition.val selected.val saturated)).symm
    unfold ElectionAVSelectedRootPartitionBranches at labels
    rw [equivariant_partition_block_selection_complement] at labels
    exact labels
  exact split.trans {
    forward pair:=(left.forward pair.fst,right.forward pair.snd)
    backward pair:=(left.backward pair.fst,right.backward pair.snd)
    left_inverse pair:=Prod.ext (left.left_inverse pair.fst) (right.left_inverse pair.snd)
    right_inverse pair:=Prod.ext (left.right_inverse pair.fst) (right.right_inverse pair.snd)}


abbrev ElectionAVAnchorRootPartitionSplitData {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (anchor : U) :=
  Sigma (fun data : EquivariantAnchorOrbitSplit permutation anchor=>
    ElectionAVEquivariantRootPartitionBranches (subtypeListing vertices data.fst.val.val) data.snd.fst.val ×
      ElectionAVEquivariantRootPartitionBranches (subtypeListing vertices (fun v=>¬data.fst.val.val v)) data.snd.snd)

noncomputable def electionAVAnchorRootPartitionSplitLabels {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (anchor : U) :
    LabelIso (ElectionAVEquivariantRootPartitionAssembly vertices permutation) (ElectionAVAnchorRootPartitionSplitData vertices permutation anchor) :=
  (dependentSigmaReindexLabels (equivariantAnchorOrbitSplitLabels permutation anchor).symm
    (fun partition=>ElectionAVEquivariantRootPartitionBranches vertices partition)).symm.trans
    (sigmaFiberwiseLabels
      (fun data : EquivariantAnchorOrbitSplit permutation anchor=>
        ElectionAVEquivariantRootPartitionBranches vertices (joinEquivariantAnchorOrbitSplit permutation anchor data))
      (fun data=>ElectionAVEquivariantRootPartitionBranches (subtypeListing vertices data.fst.val.val) data.snd.fst.val ×
        ElectionAVEquivariantRootPartitionBranches (subtypeListing vertices (fun v=>¬data.fst.val.val v)) data.snd.snd)
      (fun data=>by
        have labels:=electionAVRootPartitionBranchesSplitLabels vertices
          (joinEquivariantPartitions permutation data.fst.val data.snd.fst.val data.snd.snd) data.fst.val
          (joined_equivariant_partition_saturated permutation data.fst.val data.snd.fst.val data.snd.snd)
        rw [restrict_join_equivariant_partition_left,restrict_join_equivariant_partition_right] at labels
        exact labels))

noncomputable def electionAVAnchorOriginalRootedGraphLabels {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (anchor : U) :
    LabelIso (ElectionAVOriginalFixedRootedGraph permutation) (ElectionAVAnchorRootPartitionSplitData vertices permutation anchor) :=
  (electionAVOriginalFixedRootPartitionGraphLabels vertices permutation).trans (electionAVAnchorRootPartitionSplitLabels vertices permutation anchor)

theorem election_AV_rooted_SET_ENTIRE_anchor_split_selected_support_IS_actual_original_root_DELETED_component_ORBIT
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (anchor : U)
    (graph : ElectionAVOriginalFixedRootedGraph permutation) :
    ((electionAVAnchorOriginalRootedGraphLabels vertices permutation anchor).forward graph).fst.fst.val.val=
      partitionAnchorOrbitSupport (electionAVOriginalFixedRootPartitionExtract vertices permutation graph).fst anchor := rfl

theorem election_AV_rooted_SET_ENTIRE_anchor_split_original_GRAPH_reconstruction_recovers_joined_physical_COMPONENT_partition
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (anchor : U)
    (data : ElectionAVAnchorRootPartitionSplitData vertices permutation anchor) :
    (electionAVOriginalFixedRootPartitionExtract vertices permutation
      ((electionAVAnchorOriginalRootedGraphLabels vertices permutation anchor).backward data)).fst=
      joinEquivariantAnchorOrbitSplit permutation anchor data.fst :=
  congrArg Sigma.fst ((electionAVOriginalFixedRootPartitionGraphLabels vertices permutation).right_inverse
    ((electionAVAnchorRootPartitionSplitLabels vertices permutation anchor).backward data))

noncomputable def electionAVAnchorRootPartitionSplitDataListing {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (anchor : U) :
    FiniteListing (ElectionAVAnchorRootPartitionSplitData vertices permutation anchor) :=
  sigmaListing (equivariantAnchorOrbitSplitListing vertices permutation anchor) (fun data=>productListing
    (electionAVEquivariantRootPartitionBranchesListing (subtypeListing vertices data.fst.val.val) data.snd.fst.val)
    (electionAVEquivariantRootPartitionBranchesListing (subtypeListing vertices (fun v=>¬data.fst.val.val v)) data.snd.snd))

theorem election_AV_rooted_SET_ENTIRE_original_F_C_rooted_GRAPH_count_IS_complete_independent_anchor_COMPONENT_orbit_data
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (anchor : U) :
    electionRootedAllValidFixedNumber vertices permutation=finiteCardinality ⟨electionAVAnchorRootPartitionSplitDataListing vertices permutation anchor⟩ := by
  let labels:=electionAVAnchorOriginalRootedGraphLabels vertices permutation anchor
  exact (election_AV_rooted_SET_ENTIRE_original_fixed_root_GRAPH_stock_IS_same_original_F_C_rooted_count vertices permutation).symm.trans
    (cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse)

theorem election_AV_rooted_SET_ENTIRE_original_F_C_rooted_GRAPH_count_IS_complete_physical_COMPONENT_partition_SUM
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) :
    electionRootedAllValidFixedNumber vertices permutation=
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition=>
        finiteCardinality ⟨electionAVEquivariantRootPartitionBranchesListing vertices partition⟩)).sum := by
  let labels:=electionAVOriginalFixedRootPartitionGraphLabels vertices permutation
  exact (election_AV_rooted_SET_ENTIRE_original_fixed_root_GRAPH_stock_IS_same_original_F_C_rooted_count vertices permutation).symm.trans
    ((cardinality_bijection _ ⟨electionAVEquivariantRootPartitionAssemblyListing vertices permutation⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (cardinality_sigma (equivariantSetPartitionListing vertices permutation)
        (fun partition=>⟨electionAVEquivariantRootPartitionBranchesListing vertices partition⟩)
        ⟨electionAVEquivariantRootPartitionAssemblyListing vertices permutation⟩))

theorem election_AV_rooted_SET_ENTIRE_selected_anchor_single_component_ORBIT_GRAPH_count_IS_complete_selected_partition_SUM
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (anchor : U)
    (selected : AnchoredInvariantSelection permutation anchor) :
    finiteCardinality ⟨electionAVSingleOrbitOriginalRootedGraphListing (subtypeListing vertices selected.val.val)
      (invariantSubsetPermutation permutation selected.val) ⟨anchor,selected.property⟩⟩=
      ((selectedSingleBlockOrbitListing vertices permutation anchor selected).elements.map (fun partition=>
        finiteCardinality ⟨electionAVEquivariantRootPartitionBranchesListing (subtypeListing vertices selected.val.val) partition.val⟩)).sum := by
  let listing:=sigmaListing (selectedSingleBlockOrbitListing vertices permutation anchor selected)
    (fun partition=>electionAVEquivariantRootPartitionBranchesListing (subtypeListing vertices selected.val.val) partition.val)
  let labels:=electionAVOriginalRootedGraphPartitionRestrictionLabels (subtypeListing vertices selected.val.val)
    (invariantSubsetPermutation permutation selected.val) (fun partition=>PartitionSingleBlockOrbit partition ⟨anchor,selected.property⟩)
  exact (cardinality_bijection _ ⟨listing⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (cardinality_sigma (selectedSingleBlockOrbitListing vertices permutation anchor selected)
      (fun partition=>⟨electionAVEquivariantRootPartitionBranchesListing (subtypeListing vertices selected.val.val) partition.val⟩) ⟨listing⟩)

theorem election_AV_rooted_SET_ENTIRE_original_F_C_GRAPH_full_anchor_component_ORBIT_convolution {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V) (anchor : V) :
    electionRootedAllValidFixedNumber vertices permutation=
      ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map (fun selected : AnchoredInvariantSelection permutation anchor =>
        finiteCardinality ⟨electionAVSingleOrbitOriginalRootedGraphListing (subtypeListing vertices selected.val.val)
          (invariantSubsetPermutation permutation selected.val) ⟨anchor,selected.property⟩⟩ *
        electionRootedAllValidFixedNumber (subtypeListing vertices (fun v => ¬ selected.val.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)))).sum := by
  rw [election_AV_rooted_SET_ENTIRE_original_F_C_rooted_GRAPH_count_IS_complete_independent_anchor_COMPONENT_orbit_data vertices permutation anchor]
  have all := cardinality_sigma (equivariantAnchorOrbitSplitListing vertices permutation anchor)
    (fun data => ⟨productListing
      (electionAVEquivariantRootPartitionBranchesListing (subtypeListing vertices data.fst.val.val) data.snd.fst.val)
      (electionAVEquivariantRootPartitionBranchesListing (subtypeListing vertices (fun v => ¬ data.fst.val.val v)) data.snd.snd)⟩)
    ⟨electionAVAnchorRootPartitionSplitDataListing vertices permutation anchor⟩
  have products := congrArg List.sum (List.map_congr_left
    (l := (equivariantAnchorOrbitSplitListing vertices permutation anchor).elements)
    (fun data _ => cardinality_product
      ⟨electionAVEquivariantRootPartitionBranchesListing (subtypeListing vertices data.fst.val.val) data.snd.fst.val⟩
      ⟨electionAVEquivariantRootPartitionBranchesListing (subtypeListing vertices (fun v => ¬ data.fst.val.val v)) data.snd.snd⟩
      ⟨productListing (electionAVEquivariantRootPartitionBranchesListing (subtypeListing vertices data.fst.val.val) data.snd.fst.val)
        (electionAVEquivariantRootPartitionBranchesListing (subtypeListing vertices (fun v => ¬ data.fst.val.val v)) data.snd.snd)⟩))
  refine all.trans (products.trans ?_)
  refine (weighted_sigma_sum (anchoredInvariantSelectionListing vertices permutation anchor)
    (fun selected => productListing (selectedSingleBlockOrbitListing vertices permutation anchor selected)
      (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))))
    (fun data : EquivariantAnchorOrbitSplit permutation anchor =>
      finiteCardinality ⟨electionAVEquivariantRootPartitionBranchesListing (subtypeListing vertices data.fst.val.val) data.snd.fst.val⟩ *
        finiteCardinality ⟨electionAVEquivariantRootPartitionBranchesListing (subtypeListing vertices (fun v => ¬ data.fst.val.val v)) data.snd.snd⟩)).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [weighted_product_sum]
  have inner := congrArg List.sum (List.map_congr_left
    (l := (selectedSingleBlockOrbitListing vertices permutation anchor selected).elements)
    (fun left _ => sum_map_mul_left_nat
      (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))).elements
      (finiteCardinality ⟨electionAVEquivariantRootPartitionBranchesListing (subtypeListing vertices selected.val.val) left.val⟩)
      (fun right => finiteCardinality ⟨electionAVEquivariantRootPartitionBranchesListing (subtypeListing vertices (fun v => ¬ selected.val.val v)) right⟩)))
  refine inner.trans ?_
  rw [sum_map_mul_right_nat,←election_AV_rooted_SET_ENTIRE_selected_anchor_single_component_ORBIT_GRAPH_count_IS_complete_selected_partition_SUM]
  exact congrArg (fun count => _*count)
    (election_AV_rooted_SET_ENTIRE_original_F_C_rooted_GRAPH_count_IS_complete_physical_COMPONENT_partition_SUM
      (subtypeListing vertices (fun v => ¬ selected.val.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))).symm



variable {V : Type}

noncomputable def electionAVBprimeSingleOrbitWholeNumber (profile : NumericCycleProfile) : Nat :=
  NatPrefixSum (numericCycleProfileWeight profile) (electionAVBprimeSingleOrbitContent profile)

theorem election_AV_rooted_SET_ENTIRE_single_component_ORBIT_original_GRAPH_count_IS_numeric_complete_Bprime_period_SUM (vertices : FiniteListing V)
    (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation=profile.multiplicity) (anchor : V) :
    finiteCardinality ⟨electionAVSingleOrbitOriginalRootedGraphListing vertices permutation anchor⟩=
      electionAVBprimeSingleOrbitWholeNumber profile := by
  have size : vertices.elements.length=numericCycleProfileWeight profile :=
    (actual_permutation_numeric_profile_weight vertices permutation).symm.trans
      (numeric_cycle_profile_weight_invariant (actualPermutationNumericProfile vertices permutation) profile same)
  have periods := election_AV_rooted_SET_ENTIRE_single_component_ORBIT_original_FIXED_GRAPH_count_IS_complete_ALL_exact_periods_SUM vertices permutation anchor
  refine periods.trans ?_
  change _=((finListing (numericCycleProfileWeight profile)).elements.map
    (fun length => electionAVBprimeSingleOrbitContent profile length.val)).sum
  rw [←size]
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  exact (election_AV_rooted_SET_ENTIRE_exact_single_component_ORBIT_original_FIXED_GRAPH_count_IS_complete_independent_BRANCH_population vertices permutation length.val anchor).trans
    (election_AV_rooted_SET_ENTIRE_exact_single_component_ORBIT_original_GRAPH_count_IS_complete_numeric_Bprime_CONTENT vertices (permutationOrbitListing vertices permutation)
      permutation (finiteOrbitPeriod vertices permutation) (finite_orbit_period_positive vertices permutation)
      (finitePermutationCycleAtlas vertices permutation) profile
      ((permutation_orbit_inventory_atlas vertices (permutationOrbitListing vertices permutation) permutation
        (finiteOrbitPeriod vertices permutation) (finite_orbit_period_positive vertices permutation)
        (finitePermutationCycleAtlas vertices permutation)).symm.trans same) length.val anchor)

theorem election_AV_rooted_SET_ENTIRE_complete_Bprime_period_SUM_inventory_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity=second.multiplicity) :
    electionAVBprimeSingleOrbitWholeNumber first=electionAVBprimeSingleOrbitWholeNumber second := by
  classical
  have cycles := numeric_cycle_profile_cycle_count_invariant first second same
  have weight := numeric_cycle_profile_weight_invariant first second same
  have divisible (period : Nat) : NumericCycleProfileDivisible first period ↔ NumericCycleProfileDivisible second period :=
    (numeric_cycle_profile_divisible_model (numericCycleProfileIndexListing first) (numericCycleProfileIndexLength first)
      first (numeric_cycle_profile_index_inventory first) period).trans
      (numeric_cycle_profile_divisible_model (numericCycleProfileIndexListing first) (numericCycleProfileIndexLength first)
        second ((numeric_cycle_profile_index_inventory first).trans same) period).symm
  unfold electionAVBprimeSingleOrbitWholeNumber NatPrefixSum
  rw [weight]
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  unfold electionAVBprimeSingleOrbitContent
  rw [cycles,propext (divisible (length.val+1))]
  by_cases empty : numericCycleProfileCycleCount second=0
  · rw [ite_eq_left empty,ite_eq_left empty]
  · rw [ite_eq_right empty,ite_eq_right empty]
    by_cases fits : NumericCycleProfileDivisible second (length.val+1)
    · rw [ite_eq_left fits,ite_eq_left fits]
      exact congrArg (fun count => (length.val+1)^(numericCycleProfileCycleCount second-1)*count)
        (election_AV_rooted_SET_ENTIRE_genuine_WHOLE_Bprime_SOURCE_count_inventory_invariant _ _
          (funext (fun size => congrFun same ((length.val+1)*size))))
    · rw [ite_eq_right fits,ite_eq_right fits]

noncomputable def electionAVBprimeOrbitRootedMass (selected remainder : NumericCycleProfile) : Int :=
  (electionAVBprimeSingleOrbitWholeNumber selected : Int)*(electionNumericRootedAllValidFixedNumber remainder : Int)

theorem election_AV_rooted_SET_ENTIRE_Bprime_ORBIT_rooted_mass_inventory_invariant
    (firstSelected secondSelected firstRemainder secondRemainder : NumericCycleProfile)
    (left : firstSelected.multiplicity=secondSelected.multiplicity)
    (right : firstRemainder.multiplicity=secondRemainder.multiplicity) :
    electionAVBprimeOrbitRootedMass firstSelected firstRemainder=
      electionAVBprimeOrbitRootedMass secondSelected secondRemainder := by
  unfold electionAVBprimeOrbitRootedMass
  rw [election_AV_rooted_SET_ENTIRE_complete_Bprime_period_SUM_inventory_invariant firstSelected secondSelected left,
    election_numeric_rooted_all_valid_ENTIRE_profile_invariant firstRemainder secondRemainder right]

/-- Every original physical anchor sees the SAME full selected support
mass; only membership of that anchor restricts the support sum. -/
theorem election_AV_rooted_SET_ENTIRE_original_F_C_GRAPH_full_profile_anchor_component_ORBIT_convolution (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) :
    (electionRootedAllValidFixedNumber vertices permutation : Int)=
      ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map
        (fun selected : AnchoredInvariantSelection permutation anchor =>
          electionAVBprimeOrbitRootedMass
            (actualPermutationNumericProfile (subtypeListing vertices selected.val.val)
              (invariantSubsetPermutation permutation selected.val))
            (actualPermutationNumericProfile (subtypeListing vertices (fun v => ¬ selected.val.val v))
              (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))))).sum := by
  have counts := congrArg (fun value : Nat => (value : Int))
    (election_AV_rooted_SET_ENTIRE_original_F_C_GRAPH_full_anchor_component_ORBIT_convolution vertices permutation anchor)
  refine counts.trans ?_
  rw [←sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  unfold electionAVBprimeOrbitRootedMass
  rw [Int.natCast_mul]
  exact congr (congrArg Int.mul (congrArg (fun count : Nat => (count : Int))
    (election_AV_rooted_SET_ENTIRE_single_component_ORBIT_original_GRAPH_count_IS_numeric_complete_Bprime_period_SUM (subtypeListing vertices selected.val.val)
      (invariantSubsetPermutation permutation selected.val) _ rfl ⟨anchor,selected.property⟩)))
    (congrArg (fun count : Nat => (count : Int)) (election_rooted_all_valid_ENTIRE_numeric_profile_model
      (subtypeListing vertices (fun v => ¬ selected.val.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)) _ rfl))


noncomputable def electionAVPhysicalBprimeOrbitRootedMass (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) : Int :=
  electionAVBprimeOrbitRootedMass
    (actualMarkedNumericProfile vertices permutation selected) (actualUnmarkedNumericProfile vertices permutation selected)

/-- Sum over EVERY actual physical anchor, then exchange the complete
support/anchor sums. Each support contributes exactly its vertex weight. -/
theorem election_AV_rooted_SET_ENTIRE_original_F_C_GRAPH_ALL_anchor_degree_support_convolution (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    (vertices.elements.length : Int)*(electionRootedAllValidFixedNumber vertices permutation : Int)=
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        ((subtypeListing vertices selected.val).elements.length : Int)*
          electionAVPhysicalBprimeOrbitRootedMass vertices permutation selected)).sum := by
  classical
  let listing := invariantPredicateListing vertices permutation
  let weight := electionAVPhysicalBprimeOrbitRootedMass vertices permutation
  have atAnchor (anchor : V) : (electionRootedAllValidFixedNumber vertices permutation : Int)=
      (listing.elements.map (fun selected => if selected.val anchor then weight selected else 0)).sum :=
    (election_AV_rooted_SET_ENTIRE_original_F_C_GRAPH_full_profile_anchor_component_ORBIT_convolution vertices permutation anchor).trans
      (weighted_subtype_sum_integer listing (fun selected => selected.val anchor) weight)
  calc
    _ = (vertices.elements.map (fun _ => (electionRootedAllValidFixedNumber vertices permutation : Int))).sum :=
      (election_focus_SET_ENTIRE_sum_constant_integer vertices.elements _).symm
    _ = (vertices.elements.map (fun anchor =>
        (listing.elements.map (fun selected => if selected.val anchor then weight selected else 0)).sum)).sum :=
      congrArg List.sum (List.map_congr_left (fun anchor _ => atAnchor anchor))
    _ = (listing.elements.map (fun selected =>
        (vertices.elements.map (fun anchor => if selected.val anchor then weight selected else 0)).sum)).sum :=
      sum_map_exchange_integer vertices.elements listing.elements _
    _ = _ := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro selected _
      exact (weighted_subtype_sum_integer vertices selected.val (fun _ => weight selected)).symm.trans
        (election_focus_SET_ENTIRE_sum_constant_integer (subtypeListing vertices selected.val).elements (weight selected))

noncomputable def electionAVRootedSetDegreeMass (selected remainder : NumericCycleProfile) : Int :=
  (numericCycleProfileWeight selected : Int)*electionAVBprimeOrbitRootedMass selected remainder

theorem election_AV_rooted_SET_ENTIRE_degree_mass_inventory_invariant
    (firstSelected secondSelected firstRemainder secondRemainder : NumericCycleProfile)
    (left : firstSelected.multiplicity=secondSelected.multiplicity)
    (right : firstRemainder.multiplicity=secondRemainder.multiplicity) :
    electionAVRootedSetDegreeMass firstSelected firstRemainder=electionAVRootedSetDegreeMass secondSelected secondRemainder := by
  unfold electionAVRootedSetDegreeMass
  rw [numeric_cycle_profile_weight_invariant firstSelected secondSelected left,
    election_AV_rooted_SET_ENTIRE_Bprime_ORBIT_rooted_mass_inventory_invariant firstSelected secondSelected firstRemainder secondRemainder left right]

/-- ENTIRE original SET count, now grouped over ALL independent numeric
cycle inventories. Repeated cycles contribute their EXACT binomial
multiplicity. The degree derivative is derived from original anchors. -/
theorem election_AV_rooted_SET_ENTIRE_original_F_C_GRAPH_complete_degree_cycle_VECTOR_BINOMIAL_recursion (profile : NumericCycleProfile) :
    (numericCycleProfileWeight profile : Int)*(electionNumericRootedAllValidFixedNumber profile : Int)=
      ((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
        numericCycleSelectionBinomial profile vector *
          electionAVRootedSetDegreeMass (numericCycleSelectedProfile profile vector)
            (numericCycleRemainderProfile profile vector))).sum := by
  let vertices := numericCycleProfileVertexListing profile
  let permutation := numericCycleProfilePermutation profile
  have physical := election_AV_rooted_SET_ENTIRE_original_F_C_GRAPH_ALL_anchor_degree_support_convolution vertices permutation
  have weights : vertices.elements.length=numericCycleProfileWeight profile := numeric_cycle_profile_vertex_weight profile
  change (vertices.elements.length : Int)*(electionNumericRootedAllValidFixedNumber profile : Int)=_ at physical
  rw [weights] at physical
  refine physical.trans ?_
  have values : ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
      ((subtypeListing vertices selected.val).elements.length : Int)*
        electionAVPhysicalBprimeOrbitRootedMass vertices permutation selected)).sum =
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        electionAVRootedSetDegreeMass (actualMarkedNumericProfile vertices permutation selected)
          (actualUnmarkedNumericProfile vertices permutation selected))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    exact congrArg (fun size : Nat => (size : Int)*electionAVPhysicalBprimeOrbitRootedMass vertices permutation selected)
      (actual_permutation_numeric_profile_weight (subtypeListing vertices selected.val)
        (invariantSubsetPermutation permutation selected)).symm
  exact values.trans (numeric_invariant_profile_vector_sum profile electionAVRootedSetDegreeMass
    election_AV_rooted_SET_ENTIRE_degree_mass_inventory_invariant)



theorem election_AV_rooted_SET_ENTIRE_anchor_reconstruction_HAS_NO_private_arc_crossing_selected_COMPONENT_orbit_boundary
    {U : Type} (vertices : FiniteListing U) (permutation : LabelIso U U) (anchor : U)
    (data : ElectionAVAnchorRootPartitionSplitData vertices permutation anchor) (u v : U)
    (different : ¬(data.fst.fst.val.val u↔data.fst.fst.val.val v)) :
    ¬((electionAVAnchorOriginalRootedGraphLabels vertices permutation anchor).backward data).val.val (Sum.inr u) (Sum.inr v) := by
  intro edge
  let graph:=(electionAVAnchorOriginalRootedGraphLabels vertices permutation anchor).backward data
  have related:(electionAVOriginalFixedRootPartitionExtract vertices permutation graph).fst.val.r u v:=
    Quotient.exact (election_AV_rooted_SET_ENTIRE_original_PRIVATE_arc_preserves_actual_root_DELETED_COMPONENT graph.val.val u v edge)
  rw [election_AV_rooted_SET_ENTIRE_anchor_split_original_GRAPH_reconstruction_recovers_joined_physical_COMPONENT_partition vertices permutation anchor data] at related
  exact different (joined_equivariant_partition_saturated permutation data.fst.fst.val data.fst.snd.fst.val data.fst.snd.snd u v related)

noncomputable def electionAVBprimeAdamsContentCoefficient (profile : NumericCycleProfile) : Rat :=
  mkRat (electionAVBprimeSingleOrbitWholeNumber profile : Int) (numericCycleCentralizerFactor profile)

theorem election_AV_rooted_SET_ENTIRE_original_F_C_GRAPH_full_normalized_EULER_recursion (profile : NumericCycleProfile) :
    (numericCycleProfileWeight profile : Rat)*electionOriginalRootedCycleCoefficient profile=
      ((numericCycleVectorArithmeticListing profile).elements.map (fun vector =>
        (numericCycleProfileWeight (numericCycleSelectedProfile profile vector) : Rat)*
          electionAVBprimeAdamsContentCoefficient (numericCycleSelectedProfile profile vector)*
          electionOriginalRootedCycleCoefficient (numericCycleRemainderProfile profile vector))).sum := by
  have castDegree : (numericCycleProfileWeight profile : Rat)=mkRat (numericCycleProfileWeight profile : Int) 1 := by
    simpa only [Rat.intCast_natCast] using (mk_rat_integer (numericCycleProfileWeight profile : Int)).symm
  unfold electionOriginalRootedCycleCoefficient
  rw [castDegree,Rat.mkRat_mul_mkRat,Nat.one_mul,election_AV_rooted_SET_ENTIRE_original_F_C_GRAPH_complete_degree_cycle_VECTOR_BINOMIAL_recursion,
    sum_mk_rat_common_den _ _ _ (Nat.ne_of_gt (numeric_cycle_centralizer_factor_positive profile))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  unfold electionAVRootedSetDegreeMass electionAVBprimeOrbitRootedMass electionAVBprimeAdamsContentCoefficient
  exact (congrArg (fun numerator => mkRat numerator (numericCycleCentralizerFactor profile))
    (Int.mul_assoc (numericCycleSelectionBinomial profile vector)
      (numericCycleProfileWeight (numericCycleSelectedProfile profile vector) : Int)
      ((electionAVBprimeSingleOrbitWholeNumber (numericCycleSelectedProfile profile vector) : Int)*
        (electionNumericRootedAllValidFixedNumber (numericCycleRemainderProfile profile vector) : Int))).symm).trans
      (by
        rw [←Int.mul_assoc]
        exact election_focus_SET_ENTIRE_binomial_centralizer_rational_cell profile vector _ _ _)



theorem election_AV_rooted_SET_ENTIRE_complete_Bprime_exponent_coefficient_IS_ALL_actual_periods_Adams_SUM
    (profile : NumericCycleProfile) :
    electionAVBprimeAdamsContentCoefficient profile=
      ((finListing (numericCycleProfileWeight profile)).elements.map (fun length=>electionAVBprimeAdamsOrbitCoefficient profile length.val)).sum := by
  by_cases zero:numericCycleProfileWeight profile=0
  · unfold electionAVBprimeAdamsContentCoefficient electionAVBprimeSingleOrbitWholeNumber NatPrefixSum
    rw [zero]
    exact Rat.zero_mkRat _
  · obtain ⟨anchor⟩:=numeric_cycle_profile_vertices_nonempty profile (Nat.pos_of_ne_zero zero)
    let vertices:=numericCycleProfileVertexListing profile
    let permutation:=numericCycleProfilePermutation profile
    have count:=election_AV_rooted_SET_ENTIRE_single_component_ORBIT_original_GRAPH_count_IS_numeric_complete_Bprime_period_SUM
      vertices permutation profile (numeric_cycle_profile_permutation_inventory profile) anchor
    have normalized:=election_AV_rooted_SET_ENTIRE_single_component_ORBIT_original_FIXED_GRAPH_full_normalized_count_IS_complete_Bprime_ADAMS_SUM
      vertices (numericCycleProfileIndexListing profile) permutation (numericCycleProfileIndexLength profile)
      (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile) profile
      (numeric_cycle_profile_index_inventory profile) anchor
    have size:vertices.elements.length=numericCycleProfileWeight profile:=numeric_cycle_profile_vertex_weight profile
    rw [size] at normalized
    exact (congrArg (fun value : Nat=>mkRat (value : Int) (numericCycleCentralizerFactor profile)) count.symm).trans normalized

/-- The Euler equation for the SAME original F(C) graph count, with its
COMPLETE B-prime Adams sum on every selected inventory, derived from
actual anchor graph inverses and exact repeated-cycle multiplicities. -/
theorem election_AV_rooted_SET_ENTIRE_original_F_C_GRAPH_normalized_EULER_IS_complete_Bprime_Adams_inventory_CONVOLUTION
    (profile : NumericCycleProfile) :
    (numericCycleProfileWeight profile : Rat)*electionOriginalRootedCycleCoefficient profile=
      ((numericCycleVectorArithmeticListing profile).elements.map (fun vector=>
        (numericCycleProfileWeight (numericCycleSelectedProfile profile vector) : Rat)*
          ((finListing (numericCycleProfileWeight (numericCycleSelectedProfile profile vector))).elements.map
            (fun length=>electionAVBprimeAdamsOrbitCoefficient (numericCycleSelectedProfile profile vector) length.val)).sum*
          electionOriginalRootedCycleCoefficient (numericCycleRemainderProfile profile vector))).sum := by
  refine (election_AV_rooted_SET_ENTIRE_original_F_C_GRAPH_full_normalized_EULER_recursion profile).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  exact congrArg (fun value=>(numericCycleProfileWeight (numericCycleSelectedProfile profile vector) : Rat)*value*
    electionOriginalRootedCycleCoefficient (numericCycleRemainderProfile profile vector))
    (election_AV_rooted_SET_ENTIRE_complete_Bprime_exponent_coefficient_IS_ALL_actual_periods_Adams_SUM (numericCycleSelectedProfile profile vector))

end


section
open Classical

noncomputable def electionAVBprimeCycleCoefficient (profile : NumericCycleProfile) : Rat :=
  mkRat (electionBOriginalWholeBlockNumericSourceCount true profile : Int) (numericCycleCentralizerFactor profile)

theorem election_AV_rooted_SET_ENTIRE_genuine_original_Bprime_ZERO_weight_profile_count_IS_ZERO
    (profile : NumericCycleProfile) (zero : numericCycleProfileWeight profile=0) :
    electionBOriginalWholeBlockNumericSourceCount true profile=0 := by
  let vertices:=numericCycleProfileVertexListing profile
  let permutation:=numericCycleProfilePermutation profile
  have invariant:=election_AV_rooted_SET_ENTIRE_genuine_WHOLE_Bprime_SOURCE_count_inventory_invariant profile
    (actualPermutationNumericProfile vertices permutation) (numeric_cycle_profile_permutation_inventory profile).symm
  refine invariant.trans ((election_AV_rooted_SET_ENTIRE_original_Bprime_numeric_counter_IS_complete_UNMARKED_original_root_BRANCH_fixed_GRAPH_count vertices permutation).trans ?_)
  apply cardinality_empty ⟨electionAVOriginalRootBranchFixedListing vertices permutation⟩
  intro graph
  obtain ⟨v,apart⟩:=graph.val.property.2.2.2.2
  cases v with
  | inl p=>cases p;exact apart rfl
  | inr u=>exact numeric_cycle_profile_zero_weight_empty profile zero u

theorem election_AV_rooted_SET_ENTIRE_genuine_original_Bprime_EMPTY_native_WORD_coefficient_IS_ZERO :
    electionRMTNativeIndexWordValue (electionBOriginalWholeBlockNumericSourceCount true) []=0 := by
  have positive:∀ length,length∈([]:List Nat)→0<length:=by intro length member;cases member
  unfold electionRMTNativeIndexWordValue
  rw [dite_eq_left positive,election_AV_rooted_SET_ENTIRE_genuine_original_Bprime_ZERO_weight_profile_count_IS_ZERO
    (standaloneUnlabeledWordProfile [] positive) (standalone_unlabeled_word_profile_mass [] positive)]
  exact Rat.zero_mkRat _

theorem election_AV_rooted_SET_ENTIRE_original_F_C_ZERO_weight_coefficient_IS_ONE
    (profile : NumericCycleProfile) (zero : numericCycleProfileWeight profile=0) :
    electionOriginalRootedCycleCoefficient profile=1 := by
  have centralizer:numericCycleCentralizerFactor profile=1:=
    (numeric_centralizer_factor_profile_invariant profile emptyNumericCycleProfile
      ((numeric_cycle_profile_weight_zero_inventory profile).mp zero)).trans rfl
  have count:electionNumericRootedAllValidFixedNumber profile=1:=
    (election_AV_rooted_SET_ENTIRE_profile_census_IS_same_original_numeric_rooted_graph_count profile).symm.trans
      (election_AV_rooted_SET_ENTIRE_every_ZERO_weight_profile_complete_SOURCE_census_IS_ONE profile zero)
  unfold electionOriginalRootedCycleCoefficient
  rw [count,centralizer]
  rfl

theorem election_AV_rooted_SET_ENTIRE_genuine_Bprime_native_WORD_coefficient_ON_every_profile
    (profile : NumericCycleProfile) :
    electionRMTNativeIndexWordValue (electionBOriginalWholeBlockNumericSourceCount true) (unrestrictedCycleProfileWord profile)=
      electionAVBprimeCycleCoefficient profile :=
  election_B_rooted_ENTIRE_independent_native_BODY_WORD_value_IS_full_profile_coefficient
    (electionBOriginalWholeBlockNumericSourceCount true) election_AV_rooted_SET_ENTIRE_genuine_WHOLE_Bprime_SOURCE_count_inventory_invariant profile

noncomputable def electionAVBprimeAdamsSourceTerm (bound period : Nat) (word : List Nat) : Rat :=
  if word.sum≤bound ∧ (∀ length,length∈word→period∣length) then mkRat 1 period*
    electionRMTNativeIndexWordValue (electionBOriginalWholeBlockNumericSourceCount true) (standaloneUnlabeledQuotientWord period word) else 0


theorem election_AV_rooted_SET_ENTIRE_literal_Bprime_Adams_SOURCE_term_IS_original_orbit_coefficient (bound : Nat) (profile : NumericCycleProfile)
    (bounded : numericCycleProfileWeight profile ≤ bound) (length : Nat) :
    electionAVBprimeAdamsSourceTerm bound (length+1) (unrestrictedCycleProfileWord profile)=
      electionAVBprimeAdamsOrbitCoefficient profile length := by
  classical
  have weight : (unrestrictedCycleProfileWord profile).sum ≤ bound := by
    rw [unrestricted_profile_word_weight]
    exact bounded
  have compatibility : (∀ size,size ∈ unrestrictedCycleProfileWord profile → length+1 ∣ size) ↔
      NumericCycleProfileDivisible profile (length+1) := by
    constructor
    · intro divides size occupied
      apply divides size.val
      exact List.count_pos_iff.mp (by rw [unrestricted_profile_word_multiplicity]; exact occupied)
    · exact standalone_unlabeled_profile_word_divisible profile (length+1)
  unfold electionAVBprimeAdamsSourceTerm electionAVBprimeAdamsOrbitCoefficient
  by_cases divides : NumericCycleProfileDivisible profile (length+1)
  · rw [ite_eq_left ⟨weight,compatibility.mpr divides⟩,ite_eq_left divides,
      standalone_unlabeled_quotient_word_native profile (length+1) (Nat.zero_lt_succ length) divides,
      election_AV_rooted_SET_ENTIRE_genuine_Bprime_native_WORD_coefficient_ON_every_profile]
    rfl
  · rw [ite_eq_right (fun fits => divides (compatibility.mp fits.2)),ite_eq_right divides]

/-- ENTIRE ORIGINAL one-component-orbit rooted graph count equals the complete
literal source Adams content loop, with its actual bound and genuine B-prime
coefficients. The subsequent SET exponential is a separate obligation. -/
theorem election_AV_rooted_SET_ENTIRE_original_GRAPH_single_component_ORBIT_IS_literal_Bprime_Adams_SOURCE_SUM
    {V I : Type} (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i,0<sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (profile : NumericCycleProfile) (same : CycleIndexLengthInventory cycles sizes=profile.multiplicity) (anchor : V) :
    mkRat (finiteCardinality ⟨electionAVSingleOrbitOriginalRootedGraphListing vertices permutation anchor⟩ : Int)
        (numericCycleCentralizerFactor profile)=
      ((finListing vertices.elements.length).elements.map (fun length =>
        electionAVBprimeAdamsSourceTerm vertices.elements.length (length.val+1) (unrestrictedCycleProfileWord profile))).sum := by
  refine (election_AV_rooted_SET_ENTIRE_single_component_ORBIT_original_FIXED_GRAPH_full_normalized_count_IS_complete_Bprime_ADAMS_SUM vertices cycles permutation sizes positive atlas profile same anchor).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  apply (election_AV_rooted_SET_ENTIRE_literal_Bprime_Adams_SOURCE_term_IS_original_orbit_coefficient vertices.elements.length profile _ length.val).symm
  have inventory := (permutation_orbit_inventory_atlas vertices cycles permutation sizes positive atlas).trans same
  exact Nat.le_of_eq ((numeric_cycle_profile_weight_invariant
    (actualPermutationNumericProfile vertices permutation) profile inventory).symm.trans
      (actual_permutation_numeric_profile_weight vertices permutation))

end
end ReducibleFlow.Formal
