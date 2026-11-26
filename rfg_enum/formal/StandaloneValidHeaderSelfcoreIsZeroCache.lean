module
public import StandaloneValidHeaderSelfcoreMidQuery

@[expose] public section

/-! The actual Is size-zero producer is empty. Preserve this boundary through
alphabet histories explicitly; three distinct physical labels cannot be inferred
from the size-zero two-label graph-count model. -/
namespace ReducibleFlow.Formal

def StandaloneValidHeaderSelfcoreIsZeroCacheModels (state : StandaloneValidHeaderSelfcoreAlphabetState) : Prop :=
  ∀ value, state.lookup ("closed","Is",0)=some value → value=Sum.inr (Sum.inl [])

theorem standalone_valid_header_selfcore_Is_zero_literal_alphabet_body {Other : Type}
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    standaloneValidHeaderSelfcoreAlphabetBody "Is" 0 cache=some (Sum.inr (Sum.inl []),cache) := by
  simp [standaloneValidHeaderSelfcoreAlphabetBody,standalone_valid_header_selfcore_Is_zero_actual_no_writes]

theorem standalone_valid_header_selfcore_Is_zero_empty_alphabet_models :
    StandaloneValidHeaderSelfcoreIsZeroCacheModels [] := by
  intro value impossible
  simp only [List.lookup_nil] at impossible
  cases impossible

theorem standalone_valid_header_selfcore_alphabet_store_Is_zero_boundary
    (kind : String) (s : Nat) (value : StandaloneValidHeaderSelfcoreAlphabetValue)
    (state : StandaloneValidHeaderSelfcoreAlphabetState) (valid : StandaloneValidHeaderSelfcoreIsZeroCacheModels state)
    (zero : kind="Is" → s=0 → value=Sum.inr (Sum.inl [])) :
    StandaloneValidHeaderSelfcoreIsZeroCacheModels (standaloneValidHeaderSelfcoreAlphabetStore kind s value state) := by
  intro payload hit
  by_cases same : ("closed","Is",0)=("closed",kind,s)
  · have equalKind := congrArg (fun key : StandaloneValidHeaderSelfcoreTableKey => key.2.1) same
    have equalSize := congrArg (fun key : StandaloneValidHeaderSelfcoreTableKey => key.2.2) same
    change "Is"=kind at equalKind
    change 0=s at equalSize
    subst kind
    subst s
    have current : (standaloneValidHeaderSelfcoreAlphabetStore "Is" 0 value state).lookup ("closed","Is",0)=some value := by
      simp [standaloneValidHeaderSelfcoreAlphabetStore]
    rw [current] at hit
    cases hit
    exact zero rfl rfl
  · exact valid payload ((standalone_valid_header_selfcore_alphabet_store_foreign_lookup kind s value state _ same).symm.trans hit)

theorem standalone_valid_header_selfcore_actual_table_query_preserves_Is_zero_boundary
    {Other : Type} (kind : String) (s : Nat)
    (state : StandaloneValidHeaderSelfcoreAlphabetState) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderSelfcoreIsZeroCacheModels state)
    (value : StandaloneValidHeaderSelfcoreAlphabetValue) (updated : StandaloneValidHeaderSelfcoreAlphabetState)
    (updatedCache : StandaloneValidHeaderFMMSMSharedCache Other)
    (executed : standaloneValidHeaderSelfcoreTableQuery kind s state cache=some (value,updated,updatedCache)) :
    StandaloneValidHeaderSelfcoreIsZeroCacheModels updated := by
  cases found : state.lookup ("closed",kind,s) with
  | some cached =>
    simp only [standaloneValidHeaderSelfcoreTableQuery,found] at executed
    cases executed
    exact valid
  | none =>
    cases body : standaloneValidHeaderSelfcoreAlphabetBody kind s cache with
    | none =>
      simp only [standaloneValidHeaderSelfcoreTableQuery,found,body,Option.map_none] at executed
      cases executed
    | some computed =>
      simp only [standaloneValidHeaderSelfcoreTableQuery,found,body,Option.map_some] at executed
      cases executed
      apply standalone_valid_header_selfcore_alphabet_store_Is_zero_boundary kind s computed.1 state valid
      intro kindEqual sizeEqual
      subst kind
      subst s
      rw [standalone_valid_header_selfcore_Is_zero_literal_alphabet_body] at body
      cases body
      rfl

theorem standalone_valid_header_selfcore_actual_Is_zero_table_query_exact_empty
    {Other : Type} (state : StandaloneValidHeaderSelfcoreAlphabetState)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderSelfcoreIsZeroCacheModels state) :
    ∃ updated, standaloneValidHeaderSelfcoreTableQuery "Is" 0 state cache=
      some (Sum.inr (Sum.inl []),updated,cache) ∧ StandaloneValidHeaderSelfcoreIsZeroCacheModels updated := by
  cases found : state.lookup ("closed","Is",0) with
  | some cached =>
    have typed := valid cached found
    subst cached
    refine ⟨state,?_,valid⟩
    simp only [standaloneValidHeaderSelfcoreTableQuery,found]
  | none =>
    refine ⟨standaloneValidHeaderSelfcoreAlphabetStore "Is" 0 (Sum.inr (Sum.inl [])) state,?_,?_⟩
    · simp only [standaloneValidHeaderSelfcoreTableQuery,found,standalone_valid_header_selfcore_Is_zero_literal_alphabet_body,Option.map_some]
    · exact standalone_valid_header_selfcore_alphabet_store_Is_zero_boundary "Is" 0 _ state valid (fun _ _ => rfl)

public theorem terminalZero {Other : Type} (entryMark : Bool) (size base : Nat)
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other) (valid : StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet)
    (result : Int × StandaloneValidHeaderSelfcoreAlphabetState × StandaloneValidHeaderFMMSMSharedCache Other ×
      StandaloneValidHeaderSelfcoreContextState)
    (executed : standaloneValidHeaderSelfcoreMidTerminalQuery entryMark size base history degrees state.alphabet state.tables state.contexts=some result) :
    StandaloneValidHeaderSelfcoreIsZeroCacheModels result.2.1 := by
  cases entryMark with
  | true =>
    cases found : standaloneValidHeaderSelfcoreTableQuery "FS" size state.alphabet state.tables with
    | none => simp only [standaloneValidHeaderSelfcoreMidTerminalQuery,ite_true,found,Option.bind_none] at executed; cases executed
    | some computed =>
      have zero := standalone_valid_header_selfcore_actual_table_query_preserves_Is_zero_boundary "FS" size
        state.alphabet state.tables valid computed.1 computed.2.1 computed.2.2 found
      cases typed : computed.1 with
      | inl table => simp only [standaloneValidHeaderSelfcoreMidTerminalQuery,ite_true,found,Option.bind_some,typed] at executed; cases executed
      | inr payload =>
        cases scalar : payload with
        | inl table => simp only [standaloneValidHeaderSelfcoreMidTerminalQuery,ite_true,found,Option.bind_some,typed,scalar] at executed; cases executed
        | inr value =>
          simp only [standaloneValidHeaderSelfcoreMidTerminalQuery,ite_true,found,Option.bind_some,typed,scalar] at executed
          cases executed
          exact zero
  | false =>
    cases found : standaloneValidHeaderSelfcoreTableQuery "Is" size state.alphabet state.tables with
    | none => simp [standaloneValidHeaderSelfcoreMidTerminalQuery,found] at executed
    | some computed =>
      have zero := standalone_valid_header_selfcore_actual_table_query_preserves_Is_zero_boundary "Is" size
        state.alphabet state.tables valid computed.1 computed.2.1 computed.2.2 found
      cases typed : computed.1 with
      | inl table => simp [standaloneValidHeaderSelfcoreMidTerminalQuery,found,typed] at executed
      | inr payload =>
        cases scalar : payload with
        | inr value => simp [standaloneValidHeaderSelfcoreMidTerminalQuery,found,typed,scalar] at executed
        | inl table =>
          simp only [standaloneValidHeaderSelfcoreMidTerminalQuery,found,Option.bind_some,typed,scalar] at executed
          cases executed
          exact zero

public theorem itemsZero {Other : Type} (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (next : StandaloneValidHeaderSelfcoreMidHistory → List Nat → StandaloneValidHeaderSelfcoreMidQueryState Other →
      Option (Int × List Nat × StandaloneValidHeaderSelfcoreMidQueryState Other))
    (correct : ∀ h d s result, StandaloneValidHeaderSelfcoreIsZeroCacheModels s.alphabet →
      next h d s=some result → StandaloneValidHeaderSelfcoreIsZeroCacheModels result.2.2.alphabet)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other) (valid : StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet)
    (result : Int × List Nat × StandaloneValidHeaderSelfcoreMidQueryState Other)
    (executed : standaloneValidHeaderSelfcoreMidQueryItems table history degrees next state=some result) :
    StandaloneValidHeaderSelfcoreIsZeroCacheModels result.2.2.alphabet := by
  induction table generalizing state degrees result with
  | nil => cases executed; exact valid
  | cons entry rest ih =>
    cases childRun : next (history++[[entry.1.1,entry.1.2.1]]) (degrees++[entry.1.2.2]) state with
    | none => simp only [standaloneValidHeaderSelfcoreMidQueryItems,childRun,Option.bind_none] at executed; cases executed
    | some child =>
      have zero := correct _ _ state child valid childRun
      cases laterRun : standaloneValidHeaderSelfcoreMidQueryItems rest history child.2.1.dropLast next child.2.2 with
      | none => simp only [standaloneValidHeaderSelfcoreMidQueryItems,childRun,Option.bind_some,laterRun,Option.map_none] at executed; cases executed
      | some later =>
        have laterZero := ih child.2.1.dropLast child.2.2 zero later laterRun
        simp only [standaloneValidHeaderSelfcoreMidQueryItems,childRun,Option.bind_some,laterRun,Option.map_some] at executed
        cases executed
        exact laterZero

theorem standalone_valid_header_selfcore_mid_actual_WHOLE_query_preserves_Is_zero_boundary
    {Other : Type} (k : Nat) (sizes : Nat → Nat) (entryMark : Bool) (base : Nat)
    (j : Fin (k+1)) (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (state : StandaloneValidHeaderSelfcoreMidQueryState Other) (valid : StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet)
    (result : Int × List Nat × StandaloneValidHeaderSelfcoreMidQueryState Other)
    (executed : standaloneValidHeaderSelfcoreMidQueryRec k sizes entryMark base j history degrees state=some result) :
    StandaloneValidHeaderSelfcoreIsZeroCacheModels result.2.2.alphabet := by
  have all : ∀ distance, ∀ index : Fin (k+1), k-index.val=distance → ∀ history degrees
      (state : StandaloneValidHeaderSelfcoreMidQueryState Other) (result : Int × List Nat × StandaloneValidHeaderSelfcoreMidQueryState Other),
      StandaloneValidHeaderSelfcoreIsZeroCacheModels state.alphabet →
      standaloneValidHeaderSelfcoreMidQueryRec k sizes entryMark base index history degrees state=some result →
      StandaloneValidHeaderSelfcoreIsZeroCacheModels result.2.2.alphabet := by
    intro distance
    induction distance using Nat.strongRecOn with
    | ind distance ih =>
      intro index measured history degrees state result valid executed
      rw [standaloneValidHeaderSelfcoreMidQueryRec.eq_def] at executed
      by_cases terminal : index.val=k
      · simp only [dite_eq_left terminal] at executed
        cases run : standaloneValidHeaderSelfcoreMidTerminalQuery entryMark (sizes k) base history degrees state.alphabet state.tables state.contexts with
        | none => simp only [run,Option.map_none] at executed; cases executed
        | some output =>
          have zero := terminalZero entryMark (sizes k) base history degrees state valid output run
          simp only [run,Option.map_some] at executed
          cases executed
          exact zero
      · simp only [dite_eq_right terminal] at executed
        cases run : standaloneValidHeaderSelfcoreTableQuery "M" (sizes index.val) state.alphabet state.tables with
        | none => simp only [run,Option.bind_none] at executed; cases executed
        | some computed =>
          have zero := standalone_valid_header_selfcore_actual_table_query_preserves_Is_zero_boundary "M" (sizes index.val)
            state.alphabet state.tables valid computed.1 computed.2.1 computed.2.2 run
          simp only [run,Option.bind_some] at executed
          cases typed : computed.1 with
          | inr bad => simp only [typed] at executed; cases executed
          | inl table =>
            simp only [typed] at executed
            have bounded : index.val+1<k+1 := by omega
            have less : k-(index.val+1)<distance := by omega
            let nextIndex : Fin (k+1) := ⟨index.val+1,bounded⟩
            exact itemsZero table history degrees _ (fun h d s output v e => ih _ less nextIndex rfl h d s output v e)
              ⟨computed.2.1,computed.2.2,state.contexts⟩ zero result executed
  exact all (k-j.val) j rfl history degrees state result valid executed

end ReducibleFlow.Formal

