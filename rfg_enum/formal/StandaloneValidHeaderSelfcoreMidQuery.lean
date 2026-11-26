module
public import StandaloneValidHeaderSelfcoreMidTerminalQuery

@[expose] public section

/-! Whole literal _sc_mid query port: actual M/FS/Is queries, sequential
alphabet/table/context cache state and mutable degree restoration. -/
namespace ReducibleFlow.Formal

structure StandaloneValidHeaderSelfcoreMidQueryState (Other : Type) where
  alphabet : StandaloneValidHeaderSelfcoreAlphabetState
  tables : StandaloneValidHeaderFMMSMSharedCache Other
  contexts : StandaloneValidHeaderSelfcoreContextState

def StandaloneValidHeaderSelfcoreMidQueryModels {Other : Type} (state : StandaloneValidHeaderSelfcoreMidQueryState Other) : Prop :=
  StandaloneValidHeaderSelfcoreAlphabetStateModels state.alphabet ∧ StandaloneValidHeaderFMMSMCacheModels state.tables ∧
  StandaloneValidHeaderSelfcoreContextOwned state.contexts ∧ StandaloneValidHeaderSelfcoreContextUniqueIds state.contexts ∧
  StandaloneValidHeaderSelfcoreCidCacheModels state.contexts

def standaloneValidHeaderSelfcoreMidQueryItems {Other : Type} :
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey → StandaloneValidHeaderSelfcoreMidHistory → List Nat →
    (StandaloneValidHeaderSelfcoreMidHistory → List Nat → StandaloneValidHeaderSelfcoreMidQueryState Other →
      Option (Int × List Nat × StandaloneValidHeaderSelfcoreMidQueryState Other)) →
    StandaloneValidHeaderSelfcoreMidQueryState Other → Option (Int × List Nat × StandaloneValidHeaderSelfcoreMidQueryState Other)
  | [],_history,degrees,_next,state => some (0,degrees,state)
  | entry::rest,history,degrees,next,state =>
    (next (history++[[entry.1.1,entry.1.2.1]]) (degrees++[entry.1.2.2]) state).bind (fun child =>
      (standaloneValidHeaderSelfcoreMidQueryItems rest history child.2.1.dropLast next child.2.2).map
        (fun later => (entry.2*child.1+later.1,later.2)))

def standaloneValidHeaderSelfcoreMidQueryRec {Other : Type} (k : Nat) (sizes : Nat → Nat) (entryMark : Bool) (base : Nat)
    (j : Fin (k+1)) (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other) :
    Option (Int × List Nat × StandaloneValidHeaderSelfcoreMidQueryState Other) :=
  if terminal : j.val=k then
    (standaloneValidHeaderSelfcoreMidTerminalQuery entryMark (sizes k) base history degrees
      state.alphabet state.tables state.contexts).map
      (fun result => (result.1,degrees,⟨result.2.1,result.2.2.1,result.2.2.2⟩))
  else (standaloneValidHeaderSelfcoreTableQuery "M" (sizes j.val) state.alphabet state.tables).bind (fun computed =>
    match computed.1 with
    | Sum.inl table => standaloneValidHeaderSelfcoreMidQueryItems table history degrees
        (fun h d s => standaloneValidHeaderSelfcoreMidQueryRec k sizes entryMark base ⟨j.val+1,by omega⟩ h d s)
        ⟨computed.2.1,computed.2.2,state.contexts⟩
    | _ => none)
termination_by k-j.val

public theorem terminalExecution {Other : Type} (entryMark : Bool) (size base : Nat)
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other) (valid : StandaloneValidHeaderSelfcoreMidQueryModels state) :
    ∃ value updated, standaloneValidHeaderSelfcoreMidTerminalQuery entryMark size base history degrees
      state.alphabet state.tables state.contexts=some (value,updated.alphabet,updated.tables,updated.contexts) ∧
      StandaloneValidHeaderSelfcoreMidQueryModels updated := by
  cases entryMark with
  | true =>
    obtain ⟨payload,alphabet,tables,executed,counted,a,t⟩ :=
      standalone_valid_header_selfcore_five_kind_actual_memo_count_cache_models "FS" size (by simp)
        state.alphabet state.tables valid.1 valid.2.1
    have typed : payload=Sum.inr (Sum.inr (FlatStrongNumber (size+1) : Int)) := by
      simpa [StandaloneValidHeaderSelfcoreAlphabetValueModels] using counted
    subst payload
    let result := standaloneValidHeaderSelfcoreMidMemoRec 0 (fun _ => []) true size (FlatStrongNumber (size+1) : Int)
      [] base ⟨0,by omega⟩ history degrees state.contexts
    have models := standalone_valid_header_selfcore_mid_actual_memo_WHOLE_schedule_models 0 (fun _ => []) true size
      (FlatStrongNumber (size+1) : Int) [] base ⟨0,by omega⟩ history degrees state.contexts valid.2.2.1 valid.2.2.2.1 valid.2.2.2.2
    refine ⟨result.1,⟨alphabet,tables,result.2.2⟩,?_,a,t,models.2.2⟩
    simp only [standaloneValidHeaderSelfcoreMidTerminalQuery,ite_true,executed,Option.bind_some]
    rfl
  | false =>
    obtain ⟨payload,alphabet,tables,executed,counted,a,t⟩ :=
      standalone_valid_header_selfcore_five_kind_actual_memo_count_cache_models "Is" size (by simp)
        state.alphabet state.tables valid.1 valid.2.1
    have typed : ∃ table, payload=Sum.inr (Sum.inl table) ∧ StandaloneValidHeaderSelfcoreIsTableModels size table := by
      simpa [StandaloneValidHeaderSelfcoreAlphabetValueModels] using counted
    obtain ⟨table,equal,_⟩ := typed
    subst payload
    let result := standaloneValidHeaderSelfcoreMidMemoRec 0 (fun _ => []) false size 0 table base
      ⟨0,by omega⟩ history degrees state.contexts
    have models := standalone_valid_header_selfcore_mid_actual_memo_WHOLE_schedule_models 0 (fun _ => []) false size
      0 table base ⟨0,by omega⟩ history degrees state.contexts valid.2.2.1 valid.2.2.2.1 valid.2.2.2.2
    refine ⟨result.1,⟨alphabet,tables,result.2.2⟩,?_,a,t,models.2.2⟩
    simp only [standaloneValidHeaderSelfcoreMidTerminalQuery,executed,Option.bind_some]
    rfl

public theorem itemsExecution {Other : Type} (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (next : StandaloneValidHeaderSelfcoreMidHistory → List Nat → StandaloneValidHeaderSelfcoreMidQueryState Other →
      Option (Int × List Nat × StandaloneValidHeaderSelfcoreMidQueryState Other))
    (correct : ∀ h d s, StandaloneValidHeaderSelfcoreMidQueryModels s → ∃ value updated,
      next h d s=some (value,d,updated) ∧ StandaloneValidHeaderSelfcoreMidQueryModels updated)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other) (valid : StandaloneValidHeaderSelfcoreMidQueryModels state) :
    ∃ value updated, standaloneValidHeaderSelfcoreMidQueryItems table history degrees next state=some (value,degrees,updated) ∧
      StandaloneValidHeaderSelfcoreMidQueryModels updated := by
  induction table generalizing state with
  | nil => exact ⟨0,state,rfl,valid⟩
  | cons entry rest ih =>
    obtain ⟨child,childState,childRun,childValid⟩ := correct (history++[[entry.1.1,entry.1.2.1]]) (degrees++[entry.1.2.2]) state valid
    obtain ⟨later,laterState,laterRun,laterValid⟩ := ih childState childValid
    refine ⟨entry.2*child+later,laterState,?_,laterValid⟩
    simp only [standaloneValidHeaderSelfcoreMidQueryItems,childRun,Option.bind_some,List.dropLast_concat,laterRun,Option.map_some]

theorem standalone_valid_header_selfcore_mid_actual_ALL_table_query_execution_models
    {Other : Type} (k : Nat) (sizes : Nat → Nat) (entryMark : Bool) (base : Nat)
    (j : Fin (k+1)) (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other) (valid : StandaloneValidHeaderSelfcoreMidQueryModels state) :
    ∃ value updated, standaloneValidHeaderSelfcoreMidQueryRec k sizes entryMark base j history degrees state=
      some (value,degrees,updated) ∧ StandaloneValidHeaderSelfcoreMidQueryModels updated := by
  have all : ∀ distance, ∀ index : Fin (k+1), k-index.val=distance → ∀ history degrees (state : StandaloneValidHeaderSelfcoreMidQueryState Other),
      StandaloneValidHeaderSelfcoreMidQueryModels state → ∃ value updated,
      standaloneValidHeaderSelfcoreMidQueryRec k sizes entryMark base index history degrees state=
        some (value,degrees,updated) ∧ StandaloneValidHeaderSelfcoreMidQueryModels updated := by
    intro distance
    induction distance using Nat.strongRecOn with
    | ind distance ih =>
      intro index measured history degrees state valid
      by_cases terminal : index.val=k
      · obtain ⟨value,updated,executed,models⟩ := terminalExecution entryMark (sizes k) base history degrees state valid
        refine ⟨value,updated,?_,models⟩
        rw [standaloneValidHeaderSelfcoreMidQueryRec.eq_def]
        simp only [dite_eq_left terminal,executed,Option.map_some]
      · have bounded : index.val+1<k+1 := by omega
        have less : k-(index.val+1)<distance := by omega
        obtain ⟨payload,alphabet,tables,executed,counted,a,t⟩ :=
          standalone_valid_header_selfcore_five_kind_actual_memo_count_cache_models "M" (sizes index.val) (by simp)
            state.alphabet state.tables valid.1 valid.2.1
        have typed : ∃ table, payload=Sum.inl table ∧ StandaloneValidHeaderSelfcoreMTableModels (sizes index.val) table := by
          simpa [StandaloneValidHeaderSelfcoreAlphabetValueModels] using counted
        obtain ⟨table,equal,_⟩ := typed
        subst payload
        let nextIndex : Fin (k+1) := ⟨index.val+1,bounded⟩
        have child := fun h d s v => ih _ less nextIndex rfl h d s v
        obtain ⟨value,updated,items,models⟩ := itemsExecution table history degrees _ child
          ⟨alphabet,tables,state.contexts⟩ ⟨a,t,valid.2.2⟩
        refine ⟨value,updated,?_,models⟩
        rw [standaloneValidHeaderSelfcoreMidQueryRec.eq_def]
        simp only [dite_eq_right terminal,executed,Option.bind_some]
        exact items
  exact all (k-j.val) j rfl history degrees state valid

def standaloneValidHeaderSelfcoreMidWholeQuery {Other : Type} (n k : Nat) (positive : 0<k)
    (sizes : Nat → Nat) (entryMark : Bool) (initialDegree : Nat) (state : StandaloneValidHeaderSelfcoreMidQueryState Other) :
    Option (Int × List Nat × StandaloneValidHeaderSelfcoreMidQueryState Other) :=
  standaloneValidHeaderSelfcoreMidQueryRec k sizes entryMark (n+1) ⟨1,by omega⟩ [] [initialDegree] state

theorem standalone_valid_header_selfcore_mid_actual_WHOLE_query_models
    {Other : Type} (n k : Nat) (positive : 0<k) (sizes : Nat → Nat) (entryMark : Bool) (initialDegree : Nat)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other) (valid : StandaloneValidHeaderSelfcoreMidQueryModels state) :
    ∃ value updated, standaloneValidHeaderSelfcoreMidWholeQuery n k positive sizes entryMark initialDegree state=
      some (value,[initialDegree],updated) ∧ StandaloneValidHeaderSelfcoreMidQueryModels updated :=
  standalone_valid_header_selfcore_mid_actual_ALL_table_query_execution_models k sizes entryMark (n+1)
    _ [] [initialDegree] state valid

theorem standalone_valid_header_selfcore_mid_actual_WHOLE_cold_query_models
    {Other : Type} (n k : Nat) (positive : 0<k) (sizes : Nat → Nat) (entryMark : Bool) (initialDegree : Nat) :
    ∃ value updated, standaloneValidHeaderSelfcoreMidWholeQuery n k positive sizes entryMark initialDegree
      (⟨[],[],⟨[],[],[]⟩⟩ : StandaloneValidHeaderSelfcoreMidQueryState Other)=some (value,[initialDegree],updated) ∧
      StandaloneValidHeaderSelfcoreMidQueryModels updated :=
  standalone_valid_header_selfcore_mid_actual_WHOLE_query_models n k positive sizes entryMark initialDegree _
    ⟨standalone_valid_header_selfcore_alphabet_empty_state_models,standalone_valid_header_fmm_sm3_memo_cold_models,
      standalone_valid_header_selfcore_context_empty_owned,standalone_valid_header_selfcore_context_empty_unique_ids,
      standalone_valid_header_selfcore_cold_context_caches_models⟩

end ReducibleFlow.Formal

