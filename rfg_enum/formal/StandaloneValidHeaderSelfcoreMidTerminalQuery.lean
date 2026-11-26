module
public import StandaloneValidHeaderSelfcoreMidMemo

@[expose] public section

/-! Terminal _sc_mid dispatch executes the actual FS/Is table query before
its stateful histogram loop. Counts are of the whole literal populations. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderSelfcoreMidTerminalQuery {Other : Type} (entryMark : Bool) (size base : Nat)
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (alphabet : StandaloneValidHeaderSelfcoreAlphabetState) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (contexts : StandaloneValidHeaderSelfcoreContextState) :
    Option (Int × StandaloneValidHeaderSelfcoreAlphabetState × StandaloneValidHeaderFMMSMSharedCache Other ×
      StandaloneValidHeaderSelfcoreContextState) :=
  if entryMark then
    (standaloneValidHeaderSelfcoreTableQuery "FS" size alphabet cache).bind (fun computed =>
      match computed.1 with
      | Sum.inr (Sum.inr scalar) =>
        let result := standaloneValidHeaderSelfcoreMidMemoRec 0 (fun _ => []) true size scalar [] base
          ⟨0,by omega⟩ history degrees contexts
        some (result.1,computed.2.1,computed.2.2,result.2.2)
      | _ => none)
  else
    (standaloneValidHeaderSelfcoreTableQuery "Is" size alphabet cache).bind (fun computed =>
      match computed.1 with
      | Sum.inr (Sum.inl table) =>
        let result := standaloneValidHeaderSelfcoreMidMemoRec 0 (fun _ => []) false size 0 table base
          ⟨0,by omega⟩ history degrees contexts
        some (result.1,computed.2.1,computed.2.2,result.2.2)
      | _ => none)

theorem standalone_valid_header_selfcore_mid_terminal_FS_actual_query_WHOLE_graph_count
    {V Other : Type} (s : Nat) (vertices : FiniteListing V) (size : vertices.elements.length=s+1) (h : V)
    (base : Nat) (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (alphabet : StandaloneValidHeaderSelfcoreAlphabetState) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (contexts : StandaloneValidHeaderSelfcoreContextState)
    (alphabetValid : StandaloneValidHeaderSelfcoreAlphabetStateModels alphabet)
    (cacheValid : StandaloneValidHeaderFMMSMCacheModels cache)
    (owned : StandaloneValidHeaderSelfcoreContextOwned contexts) (unique : StandaloneValidHeaderSelfcoreContextUniqueIds contexts)
    (valid : StandaloneValidHeaderSelfcoreCidCacheModels contexts) :
    ∃ value newAlphabet newCache newContexts,
      standaloneValidHeaderSelfcoreMidTerminalQuery true s base history degrees alphabet cache contexts=
        some (value,newAlphabet,newCache,newContexts) ∧
      value=((flatStrongGraphListing vertices h).elements.map (fun _ =>
        ((predicateCandidates vertices.elements).map (fun selected =>
          standaloneValidHeaderSelfcoreFsumPacked base (history++[[selectionSize vertices.elements selected]]) degrees)).sum)).sum ∧
      StandaloneValidHeaderSelfcoreAlphabetStateModels newAlphabet ∧ StandaloneValidHeaderFMMSMCacheModels newCache ∧
      StandaloneValidHeaderSelfcoreContextOwned newContexts ∧ StandaloneValidHeaderSelfcoreContextUniqueIds newContexts ∧
      StandaloneValidHeaderSelfcoreCidCacheModels newContexts := by
  obtain ⟨payload,newAlphabet,newCache,executed,counted,alphabetModels,cacheModels⟩ :=
    standalone_valid_header_selfcore_five_kind_actual_memo_count_cache_models "FS" s (by simp) alphabet cache alphabetValid cacheValid
  have typed : payload=Sum.inr (Sum.inr (FlatStrongNumber (s+1) : Int)) := by
    simpa [StandaloneValidHeaderSelfcoreAlphabetValueModels] using counted
  subst payload
  let result := standaloneValidHeaderSelfcoreMidMemoRec 0 (fun _ => []) true s (FlatStrongNumber (s+1) : Int) [] base
    ⟨0,by omega⟩ history degrees contexts
  have models := standalone_valid_header_selfcore_mid_actual_memo_WHOLE_schedule_models 0 (fun _ => []) true s
    (FlatStrongNumber (s+1) : Int) [] base ⟨0,by omega⟩ history degrees contexts owned unique valid
  have sumCorrect : result.1=standaloneValidHeaderSelfcoreMidTerminal true s (FlatStrongNumber (s+1) : Int) []
      history degrees (standaloneValidHeaderSelfcoreFsumPacked base) := by
    exact models.1.trans (by
      rw [standaloneValidHeaderSelfcoreMidDecorationSum.eq_def]
      rfl)
  refine ⟨result.1,newAlphabet,newCache,result.2.2,?_,?_,alphabetModels,cacheModels,models.2.2⟩
  · simp only [standaloneValidHeaderSelfcoreMidTerminalQuery,ite_true,executed,Option.bind_some]
    rfl
  · exact sumCorrect.trans (standalone_valid_header_selfcore_mid_terminal_FS_WHOLE_graph_subset_count
      s vertices size h [] history degrees (standaloneValidHeaderSelfcoreFsumPacked base))

theorem standalone_valid_header_selfcore_mid_terminal_Is_actual_query_WHOLE_graph_count
    {V Other : Type} (s : Nat) (vertices : FiniteListing V) (size : vertices.elements.length=s+2)
    (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (base : Nat) (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (alphabet : StandaloneValidHeaderSelfcoreAlphabetState) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (contexts : StandaloneValidHeaderSelfcoreContextState)
    (alphabetValid : StandaloneValidHeaderSelfcoreAlphabetStateModels alphabet)
    (cacheValid : StandaloneValidHeaderFMMSMCacheModels cache)
    (owned : StandaloneValidHeaderSelfcoreContextOwned contexts) (unique : StandaloneValidHeaderSelfcoreContextUniqueIds contexts)
    (valid : StandaloneValidHeaderSelfcoreCidCacheModels contexts) :
    ∃ value newAlphabet newCache newContexts,
      standaloneValidHeaderSelfcoreMidTerminalQuery false s base history degrees alphabet cache contexts=
        some (value,newAlphabet,newCache,newContexts) ∧
      value=((flatMarkedWholeIsGraphListing vertices h x r).elements.map (fun graph =>
        standaloneValidHeaderSelfcoreFsumPacked base (history++[[graphInDegree vertices graph.val.val.val r]]) degrees)).sum ∧
      StandaloneValidHeaderSelfcoreAlphabetStateModels newAlphabet ∧ StandaloneValidHeaderFMMSMCacheModels newCache ∧
      StandaloneValidHeaderSelfcoreContextOwned newContexts ∧ StandaloneValidHeaderSelfcoreContextUniqueIds newContexts ∧
      StandaloneValidHeaderSelfcoreCidCacheModels newContexts := by
  obtain ⟨payload,newAlphabet,newCache,executed,counted,alphabetModels,cacheModels⟩ :=
    standalone_valid_header_selfcore_five_kind_actual_memo_count_cache_models "Is" s (by simp) alphabet cache alphabetValid cacheValid
  have typed : ∃ table, payload=Sum.inr (Sum.inl table) ∧ StandaloneValidHeaderSelfcoreIsTableModels s table := by
    simpa [StandaloneValidHeaderSelfcoreAlphabetValueModels] using counted
  obtain ⟨table,equal,tableModels⟩ := typed
  subst payload
  let result := standaloneValidHeaderSelfcoreMidMemoRec 0 (fun _ => []) false s 0 table base
    ⟨0,by omega⟩ history degrees contexts
  have models := standalone_valid_header_selfcore_mid_actual_memo_WHOLE_schedule_models 0 (fun _ => []) false s
    0 table base ⟨0,by omega⟩ history degrees contexts owned unique valid
  have sumCorrect : result.1=standaloneValidHeaderSelfcoreMidTerminal false s 0 table history degrees
      (standaloneValidHeaderSelfcoreFsumPacked base) := by
    exact models.1.trans (by
      rw [standaloneValidHeaderSelfcoreMidDecorationSum.eq_def]
      rfl)
  refine ⟨result.1,newAlphabet,newCache,result.2.2,?_,?_,alphabetModels,cacheModels,models.2.2⟩
  · simp only [standaloneValidHeaderSelfcoreMidTerminalQuery,executed,Option.bind_some]
    rfl
  · exact sumCorrect.trans (standalone_valid_header_selfcore_mid_terminal_Is_WHOLE_original_count
      s vertices size h x r hx hr xr 0 table tableModels history degrees (standaloneValidHeaderSelfcoreFsumPacked base))

end ReducibleFlow.Formal

