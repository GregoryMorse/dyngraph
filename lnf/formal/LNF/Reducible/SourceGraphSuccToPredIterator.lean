module

public import LNF.Reducible.SourceGraphPredIteratorWork

public section

/-! The SAME succ_to_pred birth/receiver trace, now with literal lazy nested
iterator execution. Normal and failed-add prefixes carry exact scan/next counts.
Outgoing frames and history-capacity bounds are derived internally. Successful
object/dictionary births, stable decoded keys and ordinary dictionary order
remain API inputs; native heap/ABI/vendor/hash/refcount/runtime remains open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem sourceGraphPredBirthRun_outgoing_records (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (vertices : List V) (receivers : V → Nat)
    {state born : SourceGraphSetState V}
    (birth : SourceGraphSetRun elementBytes hash hashWord objectValue (sourceGraphPredBirthEvents vertices receivers) (sourceGraphPredDictionaryInit state) born false)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (node : V) :
    sourceGraphSetObservedRecord born true node = sourceGraphSetObservedRecord state true node := by
  rw [sourceGraphPredBirthRun_observed _ pointerBytes _ _ _ vertices receivers birth (sourceGraphPredDictionaryInit_valid _ _ _ _ state valid) true node]
  simp [sourceGraphSetObservedRecord, sourceGraphPredDictionaryInit]

def SourceGraphSuccToPredIteratorRun (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (vertices : List V) (receivers identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    (state : SourceGraphSetState V) (events : List (SourceGraphSetEvent V)) (result : SourceGraphSetState V) (failed : Bool)
    (slots calls dictionaryCalls : Nat) : Prop :=
  SourceGraphSuccDictionaryKeys state vertices ∧ ∃ born,
    SourceGraphSetRun elementBytes hash hashWord objectValue (sourceGraphPredBirthEvents vertices receivers) (sourceGraphPredDictionaryInit state) born false ∧
    SourceGraphPredNestedRun elementBytes hash hashWord objectValue identity malloc vertices born events result failed slots calls dictionaryCalls

theorem sourceGraphSuccToPredIteratorRun_exists (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (word : ∀ cached, hashWord cached < 2 ^ 64) (objectValue : Nat → V)
    (vertices : List V) (receivers identity : V → Nat) (objects : ∀ node, objectValue (identity node) = node) (malloc : V → V → Nat → Option Nat)
    (state : SourceGraphSetState V) (dictionary : SourceGraphSuccDictionaryKeys state vertices)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (ready : SourceGraphSetStateReady state)
    (distinct : ∀ a b, a ∈ vertices → b ∈ vertices → receivers a = receivers b → a = b)
    (fresh : ∀ node, node ∈ vertices → state.store (receivers node) = none)
    (closed : ∀ source target, source ∈ vertices → target ∈ sourceGraphSetKeys state true source → target ∈ vertices) :
    ∃ events result failed slots calls dictionaryCalls,
      SourceGraphSuccToPredIteratorRun elementBytes hash hashWord objectValue vertices receivers identity malloc state events result failed slots calls dictionaryCalls := by
  have birth := sourceGraphPredBirthRun_exists elementBytes hash hashWord objectValue vertices receivers dictionary.1 distinct (sourceGraphPredDictionaryInit state) fresh
  have bornValid := sourceGraphSetRun_valid _ pointerBytes _ _ _ birth (sourceGraphPredDictionaryInit_valid _ _ _ _ state valid)
  have bornReady := sourceGraphSetRun_ready _ _ _ _ birth rfl (sourceGraphPredDictionaryInit_ready state ready)
  have frames := sourceGraphPredBirthRun_outgoing_records _ pointerBytes _ _ _ vertices receivers birth valid
  have registered : ∀ source target, source ∈ vertices → target ∈ sourceGraphSetKeys (sourceGraphPredBirthState receivers vertices (sourceGraphPredDictionaryInit state)) true source →
      ∃ id, (sourceGraphPredBirthState receivers vertices (sourceGraphPredDictionaryInit state)).refs false target = some id := by
    intro source target sourceIn targetIn
    rw [← sourceGraphSetObservedRecord_keys _ true source, frames source, sourceGraphSetObservedRecord_keys state true source] at targetIn
    have targetRegistered := closed source target sourceIn targetIn
    exact ⟨receivers target, by simp [sourceGraphPredBirthState_refs, targetRegistered]⟩
  obtain ⟨events, result, failed, slots, calls, dictionaryCalls, nested⟩ := sourceGraphPredNestedRun_exists elementBytes pointerBytes hash hashWord word objectValue identity objects malloc vertices _ bornValid bornReady registered
  exact ⟨events, result, failed, slots, calls, dictionaryCalls, dictionary, _, birth, nested⟩

theorem sourceGraphSuccToPredIteratorRun_project (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (vertices : List V) (receivers identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {slots calls dictionaryCalls : Nat}
    (run : SourceGraphSuccToPredIteratorRun elementBytes hash hashWord objectValue vertices receivers identity malloc state events result failed slots calls dictionaryCalls)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) :
    SourceGraphSuccToPredRun elementBytes hash hashWord objectValue vertices receivers identity malloc state result failed := by
  obtain ⟨dictionary, born, birth, nested⟩ := run
  have bornValid := sourceGraphSetRun_valid _ pointerBytes _ _ _ birth (sourceGraphPredDictionaryInit_valid _ _ _ _ state valid)
  have projected := sourceGraphPredNestedRun_project _ pointerBytes _ _ _ _ _ nested bornValid
  rw [sourceGraphSuccEdges_frame vertices state born (sourceGraphPredBirthRun_outgoing_records _ pointerBytes _ _ _ vertices receivers birth valid)] at projected
  exact ⟨dictionary, born, birth, projected⟩

theorem sourceGraphSuccToPredIteratorRun_prefix (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (vertices : List V) (receivers identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {slots calls dictionaryCalls : Nat}
    (run : SourceGraphSuccToPredIteratorRun elementBytes hash hashWord objectValue vertices receivers identity malloc state events result failed slots calls dictionaryCalls)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) :
    ∃ unused, events ++ unused = sourceGraphPredAddEvents (sourceGraphSuccEdges vertices state) identity malloc := by
  obtain ⟨dictionary, born, birth, nested⟩ := run
  have bornValid := sourceGraphSetRun_valid _ pointerBytes _ _ _ birth (sourceGraphPredDictionaryInit_valid _ _ _ _ state valid)
  have resultPrefix := sourceGraphPredNestedRun_prefix _ pointerBytes _ _ _ _ _ nested bornValid
  rw [sourceGraphSuccEdges_frame vertices state born (sourceGraphPredBirthRun_outgoing_records _ pointerBytes _ _ _ vertices receivers birth valid)] at resultPrefix
  exact resultPrefix

theorem sourceGraphSuccToPredIteratorRun_bounds (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (vertices : List V) (receivers identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {slots calls dictionaryCalls : Nat}
    (run : SourceGraphSuccToPredIteratorRun elementBytes hash hashWord objectValue vertices receivers identity malloc state events result failed slots calls dictionaryCalls)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) :
    events.length ≤ (sourceGraphSuccEdges vertices state).length ∧ slots ≤ sourceGraphOutgoingCapacitySum vertices state ∧
      calls ≤ (sourceGraphSuccEdges vertices state).length + vertices.length ∧ dictionaryCalls ≤ vertices.length + 1 := by
  obtain ⟨dictionary, born, birth, nested⟩ := run
  have bornValid := sourceGraphSetRun_valid _ pointerBytes _ _ _ birth (sourceGraphPredDictionaryInit_valid _ _ _ _ state valid)
  have frames := sourceGraphPredBirthRun_outgoing_records _ pointerBytes _ _ _ vertices receivers birth valid
  have eventsBound := sourceGraphPredNestedRun_events_bound _ pointerBytes _ _ _ _ _ nested bornValid
  have slotsBound := sourceGraphPredNestedRun_slots_bound _ pointerBytes _ _ _ _ _ nested bornValid
  have callsBound := sourceGraphPredNestedRun_set_calls_bound _ pointerBytes _ _ _ _ _ nested bornValid
  rw [sourceGraphSuccEdges_frame vertices state born frames] at eventsBound callsBound
  rw [sourceGraphOutgoingCapacitySum_frame vertices state born frames] at slotsBound
  exact ⟨eventsBound, slotsBound, callsBound, sourceGraphPredNestedRun_dictionary_bound _ _ _ _ _ _ nested⟩

theorem sourceGraphSuccToPredIteratorRun_normal_totals (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (vertices : List V) (receivers identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {slots calls dictionaryCalls : Nat}
    (run : SourceGraphSuccToPredIteratorRun elementBytes hash hashWord objectValue vertices receivers identity malloc state events result false slots calls dictionaryCalls)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) :
    events = sourceGraphPredAddEvents (sourceGraphSuccEdges vertices state) identity malloc ∧ slots = sourceGraphOutgoingCapacitySum vertices state ∧
      calls = (sourceGraphSuccEdges vertices state).length + vertices.length ∧ dictionaryCalls = vertices.length + 1 := by
  obtain ⟨dictionary, born, birth, nested⟩ := run
  have bornValid := sourceGraphSetRun_valid _ pointerBytes _ _ _ birth (sourceGraphPredDictionaryInit_valid _ _ _ _ state valid)
  have frames := sourceGraphPredBirthRun_outgoing_records _ pointerBytes _ _ _ vertices receivers birth valid
  have completeEvents := sourceGraphPredNestedRun_normal_events _ pointerBytes _ _ _ _ _ nested bornValid rfl
  have totals := sourceGraphPredNestedRun_normal_totals _ pointerBytes _ _ _ _ _ nested bornValid rfl
  have callsTotal := sourceGraphPredNestedRun_normal_set_calls _ pointerBytes _ _ _ _ _ nested bornValid
  rw [sourceGraphSuccEdges_frame vertices state born frames] at completeEvents callsTotal
  rw [sourceGraphOutgoingCapacitySum_frame vertices state born frames] at totals
  exact ⟨completeEvents, totals.1, callsTotal, totals.2⟩

def sourceGraphOutgoingBranches (state : SourceGraphSetState V) (node : V) : List PythonSetMutationBranch :=
  (sourceGraphSetObservedRecord state true node).branches

theorem sourceGraphSetState_outgoing_history (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (state : SourceGraphSetState V)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (ready : SourceGraphSetStateReady state) :
    SourceSetHistoryRepresentation (sourceGraphOutgoingTables state) (sourceGraphOutgoingBranches state) := by
  intro node
  have recordValid := sourceGraphSetObservedRecord_valid _ _ _ _ state valid true node
  obtain ⟨stored, finished⟩ := sourceGraphSetObservedRecord_ready state ready true node
  have history := recordValid.1
  rw [finished] at history
  have matching := (recordValid.2 stored finished).1
  have computed := matching.symm.trans (sourceSetStoredCallsRun_birth_metadata _ pointerBytes _ _ history)
  change (sourceGraphOutgoingTables state node).length = _ ∧ (pythonSetKeys (sourceGraphOutgoingTables state node)).length = _ ∧
    pythonSetFilledSlots (sourceGraphOutgoingTables state node) = _
  simp only [sourceGraphOutgoingTables, sourceGraphOutgoingBranches, finished, sourceSetStoredReturned]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [List.length_map, sourceSetProbeMetadata] using congrArg PythonSetMetadata.capacity computed
  · exact congrArg PythonSetMetadata.used computed
  · exact congrArg PythonSetMetadata.filled computed

theorem sourceGraphSuccToPredIteratorRun_historical_slots (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (vertices : List V) (receivers identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {state result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {slots calls dictionaryCalls : Nat}
    (run : SourceGraphSuccToPredIteratorRun elementBytes hash hashWord objectValue vertices receivers identity malloc state events result failed slots calls dictionaryCalls)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (ready : SourceGraphSetStateReady state) :
    slots ≤ sourceSetHistoricalCapacityBound vertices (sourceGraphOutgoingBranches state) :=
  Nat.le_trans (sourceGraphSuccToPredIteratorRun_bounds _ pointerBytes _ _ _ _ _ _ _ run valid).2.1
    (sourceSetHistoryRepresentation_sum vertices _ _ (sourceGraphSetState_outgoing_history _ pointerBytes _ _ _ state valid ready))

theorem sourceGraphSuccToPredIterator_from_lifetime_bounded_exists (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (word : ∀ cached, hashWord cached < 2 ^ 64) (objectValue : Nat → V)
    {A : Type} (externalRefs : A → Option Nat) {previousEvents : List (SourceGraphLifetimeEvent V)} {state : SourceGraphSetState V}
    (previous : SourceGraphLifetimeRun elementBytes hash hashWord objectValue externalRefs previousEvents sourceGraphSetEmpty state false)
    (vertices : List V) (receivers identity : V → Nat) (objects : ∀ node, objectValue (identity node) = node) (malloc : V → V → Nat → Option Nat)
    (dictionary : SourceGraphSuccDictionaryKeys state vertices)
    (distinct : ∀ a b, a ∈ vertices → b ∈ vertices → receivers a = receivers b → a = b)
    (fresh : ∀ node, node ∈ vertices → state.store (receivers node) = none)
    (closed : ∀ source target, source ∈ vertices → target ∈ sourceGraphSetKeys state true source → target ∈ vertices) :
    ∃ events result failed slots calls dictionaryCalls,
      SourceGraphSuccToPredIteratorRun elementBytes hash hashWord objectValue vertices receivers identity malloc state events result failed slots calls dictionaryCalls ∧
      events.length ≤ (sourceGraphSuccEdges vertices state).length ∧ slots ≤ sourceSetHistoricalCapacityBound vertices (sourceGraphOutgoingBranches state) ∧
      calls ≤ (sourceGraphSuccEdges vertices state).length + vertices.length ∧ dictionaryCalls ≤ vertices.length + 1 := by
  have valid := sourceGraphLifetimeRun_from_empty _ pointerBytes _ _ _ _ previous
  have ready : SourceGraphSetStateReady state := by
    apply sourceGraphLifetimeRun_ready _ _ _ _ _ previous rfl
    intro receiver record impossible
    cases impossible
  obtain ⟨events, result, failed, slots, calls, dictionaryCalls, run⟩ := sourceGraphSuccToPredIteratorRun_exists _ pointerBytes _ _ word _ vertices receivers identity objects malloc state dictionary valid ready distinct fresh closed
  have bounds := sourceGraphSuccToPredIteratorRun_bounds _ pointerBytes _ _ _ _ _ _ _ run valid
  exact ⟨events, result, failed, slots, calls, dictionaryCalls, run, bounds.1,
    sourceGraphSuccToPredIteratorRun_historical_slots _ pointerBytes _ _ _ _ _ _ _ run valid ready, bounds.2.2⟩

theorem sourceGraphSuccToPredIterator_from_lifetime_tables (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {A : Type} (externalRefs : A → Option Nat) {previousEvents : List (SourceGraphLifetimeEvent V)} {state result : SourceGraphSetState V}
    (previous : SourceGraphLifetimeRun elementBytes hash hashWord objectValue externalRefs previousEvents sourceGraphSetEmpty state false)
    (vertices : List V) (receivers identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {events : List (SourceGraphSetEvent V)} {slots calls dictionaryCalls : Nat}
    (run : SourceGraphSuccToPredIteratorRun elementBytes hash hashWord objectValue vertices receivers identity malloc state events result false slots calls dictionaryCalls)
    (I : CollectInputs V) (graph : ∀ source target, I.edge source target = true ↔ source ∈ vertices ∧ target ∈ sourceGraphSetKeys state true source) :
    SourceIncomingSetTables I (sourceGraphIncomingTables result) ∧ SourceSetHistoryRepresentation (sourceGraphIncomingTables result) (sourceGraphIncomingBranches result) :=
  sourceGraphSuccToPred_from_lifetime_tables _ pointerBytes _ _ _ _ previous vertices receivers identity malloc
    (sourceGraphSuccToPredIteratorRun_project _ pointerBytes _ _ _ _ _ _ _ run (sourceGraphLifetimeRun_from_empty _ pointerBytes _ _ _ _ previous)) I graph

end LNF.Reducible
