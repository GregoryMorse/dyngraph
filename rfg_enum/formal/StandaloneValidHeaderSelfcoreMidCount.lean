module
public import StandaloneValidHeaderSelfcoreIsZeroCache

@[expose] public section

/-! Cache-independent mid numerical sum from WHOLE physical M/Is graph
observations, retaining the actual size-zero Is boundary. -/
namespace ReducibleFlow.Formal

noncomputable def standaloneValidHeaderSelfcorePhysicalMTable (s : Nat) : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey :=
  ((flatMarkedWholeIsGraphListing (finListing (s+3)) ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩).elements.map
    (fun graph => (flatMarkedPhysicalMSourceKey (finListing (s+3)) graph.val.val.val ⟨1,by omega⟩ ⟨2,by omega⟩,(1 : Int))))

noncomputable def standaloneValidHeaderSelfcorePhysicalIsTable : Nat → FiniteWeightedTable Nat
  | 0 => []
  | s+1 => ((flatMarkedWholeIsGraphListing (finListing (s+3)) ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩).elements.map
      (fun graph => (graphInDegree (finListing (s+3)) graph.val.val.val ⟨2,by omega⟩,(1 : Int))))

theorem standalone_valid_header_selfcore_M_table_WHOLE_physical_observation
    (s : Nat) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (counted : StandaloneValidHeaderSelfcoreMTableModels s table) (observe : StandaloneValidHeaderFMMP2bMKey → Int) :
    weightedTableObservation table observe=weightedTableObservation (standaloneValidHeaderSelfcorePhysicalMTable s) observe := by
  have physical := standalone_valid_header_selfcore_M_table_WHOLE_weighted_callbacks s (finListing (s+3)) (fin_listing_length _)
    (⟨0,by omega⟩ : Fin (s+3)) ⟨1,by omega⟩ ⟨2,by omega⟩
    (by intro equal; have equalVal := congrArg Fin.val equal; change 1=0 at equalVal; omega)
    (by intro equal; have equalVal := congrArg Fin.val equal; change 0=2 at equalVal; omega)
    (by intro equal; have equalVal := congrArg Fin.val equal; change 1=2 at equalVal; omega)
    table counted observe
  simpa only [standaloneValidHeaderSelfcorePhysicalMTable,weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul] using physical

theorem standalone_valid_header_selfcore_Is_table_WHOLE_physical_observation
    (s : Nat) (table : FiniteWeightedTable Nat) (counted : StandaloneValidHeaderSelfcoreIsTableModels s table)
    (zero : s=0 → table=[]) (observe : Nat → Int) :
    weightedTableObservation table observe=weightedTableObservation (standaloneValidHeaderSelfcorePhysicalIsTable s) observe := by
  cases s with
  | zero => rw [zero rfl]; rfl
  | succ s =>
    have physical := standalone_valid_header_selfcore_Is_table_WHOLE_weighted_callbacks (s+1) (finListing (s+3))
      (fin_listing_length _) (⟨0,by omega⟩ : Fin (s+3)) ⟨1,by omega⟩ ⟨2,by omega⟩
      (by intro equal; have equalVal := congrArg Fin.val equal; change 1=0 at equalVal; omega)
      (by intro equal; have equalVal := congrArg Fin.val equal; change 0=2 at equalVal; omega)
      (by intro equal; have equalVal := congrArg Fin.val equal; change 1=2 at equalVal; omega)
      table counted observe
    simpa only [standaloneValidHeaderSelfcorePhysicalIsTable,weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul] using physical

noncomputable def standaloneValidHeaderSelfcorePhysicalMidSum (k : Nat) (sizes : Nat → Nat) (entryMark : Bool) (base : Nat)
    (j : Fin (k+1)) (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat) : Int :=
  standaloneValidHeaderSelfcoreMidDecorationSum k (fun index => standaloneValidHeaderSelfcorePhysicalMTable (sizes index))
    entryMark (sizes k) (FlatStrongNumber (sizes k+1) : Int) (standaloneValidHeaderSelfcorePhysicalIsTable (sizes k))
    (standaloneValidHeaderSelfcoreFsumPacked base) j history degrees

public theorem terminalCount {Other : Type} (entryMark : Bool) (size base : Nat)
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other) (valid : StandaloneValidHeaderSelfcoreMidQueryModels state)
    (zero : StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet)
    (output : Int × StandaloneValidHeaderSelfcoreAlphabetState × StandaloneValidHeaderFMMSMSharedCache Other ×
      StandaloneValidHeaderSelfcoreContextState)
    (run : standaloneValidHeaderSelfcoreMidTerminalQuery entryMark size base history degrees state.alphabet state.tables state.contexts=some output) :
    output.1=standaloneValidHeaderSelfcoreMidTerminal entryMark size (FlatStrongNumber (size+1) : Int)
      (standaloneValidHeaderSelfcorePhysicalIsTable size) history degrees (standaloneValidHeaderSelfcoreFsumPacked base) := by
  cases entryMark with
  | true =>
    obtain ⟨payload,alphabet,tables,executed,counted,a,t⟩ :=
      standalone_valid_header_selfcore_five_kind_actual_memo_count_cache_models "FS" size (by simp) state.alphabet state.tables valid.1 valid.2.1
    have typed : payload=Sum.inr (Sum.inr (FlatStrongNumber (size+1) : Int)) := by
      simpa [StandaloneValidHeaderSelfcoreAlphabetValueModels] using counted
    subst payload
    simp only [standaloneValidHeaderSelfcoreMidTerminalQuery,ite_true,executed,Option.bind_some] at run
    cases run
    have models := standalone_valid_header_selfcore_mid_actual_memo_WHOLE_schedule_models 0 (fun _ => []) true size
      (FlatStrongNumber (size+1) : Int) [] base ⟨0,by omega⟩ history degrees state.contexts valid.2.2.1 valid.2.2.2.1 valid.2.2.2.2
    exact models.1.trans (by
      rw [standaloneValidHeaderSelfcoreMidDecorationSum.eq_def]
      rfl)
  | false =>
    obtain ⟨payload,alphabet,tables,executed,counted,a,t⟩ :=
      standalone_valid_header_selfcore_five_kind_actual_memo_count_cache_models "Is" size (by simp) state.alphabet state.tables valid.1 valid.2.1
    have typed : ∃ table, payload=Sum.inr (Sum.inl table) ∧ StandaloneValidHeaderSelfcoreIsTableModels size table := by
      simpa [StandaloneValidHeaderSelfcoreAlphabetValueModels] using counted
    obtain ⟨table,equal,tableModels⟩ := typed
    subst payload
    have empty : size=0 → table=[] := by
      intro equalSize
      subst size
      obtain ⟨updated,zeroRun,_⟩ := standalone_valid_header_selfcore_actual_Is_zero_table_query_exact_empty state.alphabet state.tables zero
      rw [zeroRun] at executed
      cases executed
      rfl
    simp only [standaloneValidHeaderSelfcoreMidTerminalQuery,executed,Option.bind_some] at run
    cases run
    have models := standalone_valid_header_selfcore_mid_actual_memo_WHOLE_schedule_models 0 (fun _ => []) false size
      0 table base ⟨0,by omega⟩ history degrees state.contexts valid.2.2.1 valid.2.2.2.1 valid.2.2.2.2
    have terminalValue : _=standaloneValidHeaderSelfcoreMidTerminal false size 0 table history degrees
        (standaloneValidHeaderSelfcoreFsumPacked base) := models.1.trans (by
      rw [standaloneValidHeaderSelfcoreMidDecorationSum.eq_def]
      rfl)
    exact terminalValue.trans (standalone_valid_header_selfcore_Is_table_WHOLE_physical_observation size table tableModels empty
      (fun q => standaloneValidHeaderSelfcoreFsumPacked base (history++[[q]]) degrees))

public theorem itemsCount {Other : Type} (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (next : StandaloneValidHeaderSelfcoreMidHistory → List Nat → StandaloneValidHeaderSelfcoreMidQueryState Other →
      Option (Int × List Nat × StandaloneValidHeaderSelfcoreMidQueryState Other))
    (pure : StandaloneValidHeaderSelfcoreMidHistory → List Nat → Int)
    (correct : ∀ h d s, StandaloneValidHeaderSelfcoreMidQueryModels s → StandaloneValidHeaderSelfcoreIsZeroCacheModels s.alphabet →
      ∃ value updated, next h d s=some (value,d,updated) ∧ value=pure h d ∧
        StandaloneValidHeaderSelfcoreMidQueryModels updated ∧ StandaloneValidHeaderSelfcoreIsZeroCacheModels updated.alphabet)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other) (valid : StandaloneValidHeaderSelfcoreMidQueryModels state)
    (zero : StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet) :
    ∃ value updated, standaloneValidHeaderSelfcoreMidQueryItems table history degrees next state=some (value,degrees,updated) ∧
      value=weightedTableObservation table (fun key => pure (history++[[key.1,key.2.1]]) (degrees++[key.2.2])) ∧
      StandaloneValidHeaderSelfcoreMidQueryModels updated ∧ StandaloneValidHeaderSelfcoreIsZeroCacheModels updated.alphabet := by
  induction table generalizing state with
  | nil => exact ⟨0,state,rfl,rfl,valid,zero⟩
  | cons entry rest ih =>
    obtain ⟨child,childState,childRun,childCount,childValid,childZero⟩ :=
      correct (history++[[entry.1.1,entry.1.2.1]]) (degrees++[entry.1.2.2]) state valid zero
    obtain ⟨later,laterState,laterRun,laterCount,laterValid,laterZero⟩ := ih childState childValid childZero
    refine ⟨entry.2*child+later,laterState,?_,?_,laterValid,laterZero⟩
    · simp only [standaloneValidHeaderSelfcoreMidQueryItems,childRun,Option.bind_some,List.dropLast_concat,laterRun,Option.map_some]
    · rw [childCount,laterCount]
      rfl

theorem standalone_valid_header_selfcore_mid_actual_WHOLE_physical_sum
    {Other : Type} (k : Nat) (sizes : Nat → Nat) (entryMark : Bool) (base : Nat)
    (j : Fin (k+1)) (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other) (valid : StandaloneValidHeaderSelfcoreMidQueryModels state)
    (zero : StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet) :
    ∃ value updated, standaloneValidHeaderSelfcoreMidQueryRec k sizes entryMark base j history degrees state=
      some (value,degrees,updated) ∧ value=standaloneValidHeaderSelfcorePhysicalMidSum k sizes entryMark base j history degrees ∧
      StandaloneValidHeaderSelfcoreMidQueryModels updated ∧ StandaloneValidHeaderSelfcoreIsZeroCacheModels updated.alphabet := by
  have all : ∀ distance, ∀ index : Fin (k+1), k-index.val=distance → ∀ history degrees
      (state : StandaloneValidHeaderSelfcoreMidQueryState Other), StandaloneValidHeaderSelfcoreMidQueryModels state →
      StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet → ∃ value updated,
      standaloneValidHeaderSelfcoreMidQueryRec k sizes entryMark base index history degrees state=some (value,degrees,updated) ∧
      value=standaloneValidHeaderSelfcorePhysicalMidSum k sizes entryMark base index history degrees ∧
      StandaloneValidHeaderSelfcoreMidQueryModels updated ∧ StandaloneValidHeaderSelfcoreIsZeroCacheModels updated.alphabet := by
    intro distance
    induction distance using Nat.strongRecOn with
    | ind distance ih =>
      intro index measured history degrees state valid zero
      by_cases terminal : index.val=k
      · obtain ⟨value,updated,run,models⟩ := standalone_valid_header_selfcore_mid_actual_ALL_table_query_execution_models
          k sizes entryMark base index history degrees state valid
        have nextZero := standalone_valid_header_selfcore_mid_actual_WHOLE_query_preserves_Is_zero_boundary
          k sizes entryMark base index history degrees state zero (value,degrees,updated) run
        refine ⟨value,updated,run,?_,models,nextZero⟩
        rw [standaloneValidHeaderSelfcoreMidQueryRec.eq_def] at run
        simp only [dite_eq_left terminal] at run
        cases executed : standaloneValidHeaderSelfcoreMidTerminalQuery entryMark (sizes k) base history degrees
          state.alphabet state.tables state.contexts with
        | none => simp only [executed,Option.map_none] at run; cases run
        | some output =>
          have count := terminalCount entryMark (sizes k) base history degrees state valid zero output executed
          simp only [executed,Option.map_some] at run
          cases run
          unfold standaloneValidHeaderSelfcorePhysicalMidSum
          rw [standaloneValidHeaderSelfcoreMidDecorationSum.eq_def]
          simpa only [dite_eq_left terminal] using count
      · have bounded : index.val+1<k+1 := by omega
        have less : k-(index.val+1)<distance := by omega
        let nextIndex : Fin (k+1) := ⟨index.val+1,bounded⟩
        obtain ⟨payload,alphabet,tables,executed,counted,a,t⟩ :=
          standalone_valid_header_selfcore_five_kind_actual_memo_count_cache_models "M" (sizes index.val) (by simp)
            state.alphabet state.tables valid.1 valid.2.1
        have typed : ∃ table, payload=Sum.inl table ∧ StandaloneValidHeaderSelfcoreMTableModels (sizes index.val) table := by
          simpa [StandaloneValidHeaderSelfcoreAlphabetValueModels] using counted
        obtain ⟨table,equal,tableModels⟩ := typed
        subst payload
        have nextZero := standalone_valid_header_selfcore_actual_table_query_preserves_Is_zero_boundary "M" (sizes index.val)
          state.alphabet state.tables zero (Sum.inl table) alphabet tables executed
        have child := fun h d s v z => ih _ less nextIndex rfl h d s v z
        obtain ⟨value,updated,items,count,models,finalZero⟩ := itemsCount table history degrees _ _ child
          ⟨alphabet,tables,state.contexts⟩ ⟨a,t,valid.2.2⟩ nextZero
        refine ⟨value,updated,?_,?_,models,finalZero⟩
        · rw [standaloneValidHeaderSelfcoreMidQueryRec.eq_def]
          simp only [dite_eq_right terminal,executed,Option.bind_some]
          exact items
        · rw [count,standalone_valid_header_selfcore_M_table_WHOLE_physical_observation (sizes index.val) table tableModels]
          unfold standaloneValidHeaderSelfcorePhysicalMidSum
          rw [standaloneValidHeaderSelfcoreMidDecorationSum.eq_def]
          simp only [dite_eq_right terminal]
          rfl
  exact all (k-j.val) j rfl history degrees state valid zero

theorem standalone_valid_header_selfcore_mid_actual_WHOLE_cold_physical_sum
    {Other : Type} (n k : Nat) (positive : 0<k) (sizes : Nat → Nat) (entryMark : Bool) (initialDegree : Nat) :
    ∃ value updated, standaloneValidHeaderSelfcoreMidWholeQuery n k positive sizes entryMark initialDegree
      (⟨[],[],⟨[],[],[]⟩⟩ : StandaloneValidHeaderSelfcoreMidQueryState Other)=some (value,[initialDegree],updated) ∧
      value=standaloneValidHeaderSelfcorePhysicalMidSum k sizes entryMark (n+1) ⟨1,by omega⟩ [] [initialDegree] ∧
      StandaloneValidHeaderSelfcoreMidQueryModels updated ∧ StandaloneValidHeaderSelfcoreIsZeroCacheModels updated.alphabet :=
  standalone_valid_header_selfcore_mid_actual_WHOLE_physical_sum k sizes entryMark (n+1) _ [] [initialDegree] _
    ⟨standalone_valid_header_selfcore_alphabet_empty_state_models,standalone_valid_header_fmm_sm3_memo_cold_models,
      standalone_valid_header_selfcore_context_empty_owned,standalone_valid_header_selfcore_context_empty_unique_ids,
      standalone_valid_header_selfcore_cold_context_caches_models⟩
    standalone_valid_header_selfcore_Is_zero_empty_alphabet_models

end ReducibleFlow.Formal

