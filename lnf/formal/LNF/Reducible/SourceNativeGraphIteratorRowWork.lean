module

public import LNF.Reducible.SourceNativeGraphIteratorRow
import LNF.Reducible.SourceGraphPredRowIterator
public import LNF.Reducible.SourceGraphSuccToPred
import LNF.Reducible.SourceNativeGraphNextFrame

public section

/-! Current graph references derive allocation and finite iterator rows.
Creation failure emits no set-call event. Actual field rows project to the
SAME source calls, with finite capacity and API counts. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeGraphCallStep_source (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    {request : NativeGraphCallRequest V} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {event : SourceGraphSetEvent V} {failed : Bool} {cost : SourceSetCallCost}
    (step : NativeGraphCallStep dummy objectValue scratch hash request registry graph after result event failed cost) :
    SourceGraphSetStep 16 hash nativeSetHashWord64 objectValue event graph result failed := by
  cases step with | call object table record before branch nativeResult cost reference found completed present call source => exact source

theorem nativeGraphIteratorRowRun_project (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iterator object table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {fields resultFields : NativeSetIteratorFields} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state entries fields registry graph events after result resultFields failed inspected reads costs) :
    SourceGraphSetRun 16 hash nativeSetHashWord64 objectValue events graph result failed := by
  induction run with
  | done => exact .done _
  | error found scan step => exact .error (nativeGraphCallStep_source dummy objectValue scratch hash step)
  | next found scan step tail ih => exact .next (nativeGraphCallStep_source dummy objectValue scratch hash step) ih

theorem nativeGraphIteratorRowRun_counts (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iterator object table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {fields resultFields : NativeSetIteratorFields} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state entries fields registry graph events after result resultFields failed inspected reads costs) :
    events.length = costs.length ∧ reads.length = events.length + (if failed then 0 else 1) := by
  induction run with
  | done | error => exact ⟨rfl, rfl⟩
  | next found scan step tail ih => simp only [List.length_cons]; exact ⟨by omega, by omega⟩

theorem nativeGraphIteratorRowRun_inspected (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iterator object table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {fields resultFields : NativeSetIteratorFields} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state entries fields registry graph events after result resultFields failed inspected reads costs) :
    inspected ≤ entries.length := by
  induction run with
  | done entries fields registry graph afterHeap resultFields reads found scan =>
    simpa only [List.length_map] using pythonSetNextScan_work (entries.map sourceSetProbeSlot)
  | @error entries fields nextFields target registry after graph result afterHeap event reads cost found scan step =>
    simpa only [List.length_map] using pythonSetNextScan_work (entries.map sourceSetProbeSlot)
  | @next entries fields nextFields resultFields target registry middle after graph nextGraph result afterHeap event events failed reads more inspected cost costs found scan step tail ih =>
    have partition := (pythonSetNextScan_partition (entries.map sourceSetProbeSlot)).1
    rw [nativeSetNextScan_remaining_drop] at partition
    simp only [List.length_map] at partition
    omega

theorem nativeGraphIteratorRowRun_calls_bound (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iterator object table : Nat) (state : SourceSetStoredState V)
    {entries : List (PythonSetProbeEntry V)} {fields resultFields : NativeSetIteratorFields} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost}
    (run : NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state entries fields registry graph events after result resultFields failed inspected reads costs) :
    reads.length ≤ (pythonSetKeys (entries.map sourceSetProbeSlot)).length + 1 := by
  induction run with
  | done => simp only [List.length_cons, List.length_nil]; omega
  | @error entries fields nextFields target registry after graph result afterHeap event reads cost found scan step =>
    rw [sourceGraphSetNext_keys (entries.map sourceSetProbeSlot) target found]
    simp only [List.length_cons, List.length_nil]; omega
  | @next entries fields nextFields resultFields target registry middle after graph nextGraph result afterHeap event events failed reads more inspected cost costs found scan step tail ih =>
    rw [sourceGraphSetNext_keys (entries.map sourceSetProbeSlot) target found, nativeSetNextScan_remaining_drop]
    simp only [List.length_cons]; omega

inductive NativeGraphIteratorRowStart (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat)
    (iteratorMalloc : NativeSetRegistry V → Option Nat) (object table : Nat) (state : SourceSetStoredState V) :
    NativeSetRegistry V → SourceGraphSetState V → Option Nat → List (SourceGraphSetEvent V) → NativeSetRegistry V → SourceGraphSetState V →
      Option NativeSetIteratorFields → Bool → Nat → List (List NativeOwnedMemoryEvent) → List SourceSetCallCost → Prop where
  | error (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) :
      NativeSetIteratorCreate iteratorMalloc object state.metadata.used registry none registry →
      NativeGraphIteratorRowStart dummy objectValue scratch hash source identity malloc iteratorMalloc object table state registry graph none [] registry graph none true 0 [] []
  | created {registry born after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {iterator : Nat} {events : List (SourceGraphSetEvent V)}
      {fields : NativeSetIteratorFields} {failed : Bool} {inspected : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} :
      NativeSetIteratorCreate iteratorMalloc object state.metadata.used registry (some iterator) born →
      NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state state.array.entries
        (nativeSetIteratorInitialFields object state.metadata.used) born graph events after result fields failed inspected reads costs →
      NativeGraphIteratorRowStart dummy objectValue scratch hash source identity malloc iteratorMalloc object table state registry graph (some iterator) events after result (some fields) failed inspected reads costs

theorem nativeGraphIteratorRowStart_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (scratch : Nat) (hash : V → Int) (source : V) (identity : Nat)
    (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (iteratorProvenance : NativeSetIteratorMallocProvenance iteratorMalloc)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (object : Nat) (reference : graph.refs true source = some object)
    (valid : ∀ target, target ∈ sourceGraphSetKeys graph true source → NativeSetReceiverRequestValid dummy objectValue hash ⟨true, source, identity, malloc target⟩)
    (registered : ∀ target, target ∈ sourceGraphSetKeys graph true source → ∃ receiver, graph.refs false target = some receiver) :
    ∃ table state answer events after result fields failed inspected reads costs,
      registry.records object = some (table, state) ∧ sourceGraphOutgoingTables graph source = state.array.entries.map sourceSetProbeSlot ∧
      NativeGraphIteratorRowStart dummy objectValue scratch hash source identity malloc iteratorMalloc object table state registry graph answer events after result fields failed inspected reads costs := by
  obtain ⟨record, found⟩ := ready.graphValid.2.1 true source object reference
  obtain ⟨state, completed⟩ := ready.graphReady object record found
  obtain ⟨table, represented⟩ := ready.binding object record found
  have present : registry.records object = some (table, state) := by simpa only [completed, sourceSetStoredReturned] using represented
  have keys : pythonSetKeys (state.array.entries.map sourceSetProbeSlot) = sourceGraphSetKeys graph true source := by
    rw [sourceGraphSetKeys_receiver graph true source object record reference found, completed]
    rfl
  have actual : sourceGraphOutgoingTables graph source = state.array.entries.map sourceSetProbeSlot := by
    simp only [sourceGraphOutgoingTables, sourceGraphSetObservedRecord, reference, Option.bind_some, found, Option.getD_some, completed, sourceSetStoredReturned]
  cases response : iteratorMalloc registry with
  | none => exact ⟨table, state, none, [], registry, graph, none, true, 0, [], [], present, actual, .error registry graph (.error registry response)⟩
  | some iterator =>
    have fresh := iteratorProvenance registry ready.allocations iterator response
    have bornReady := nativeSetIteratorBornRegistry_ready dummy objectValue scratch hash registry graph ready iterator object state.metadata.used fresh
    have protectedIterator := nativeSetIteratorBornRegistry_protected dummy objectValue scratch hash registry graph ready iterator object state.metadata.used fresh
    have cursor := nativeSetIteratorCursor_born dummy objectValue scratch hash registry graph ready object table state present iterator fresh
    obtain ⟨events, after, result, fields, failed, inspected, reads, costs, run⟩ := nativeGraphIteratorRowRun_exists dummy dummyPositive dummyBound objectValue scratch hash source identity malloc
      iterator object table state state.array.entries (nativeSetIteratorInitialFields object state.metadata.used) _ graph bornReady reference present
      (nativeWordOwns_fresh registry.allocations _) protectedIterator cursor
      (fun target member => valid target (by rw [← keys]; exact member))
      (fun target member => registered target (by rw [← keys]; exact member))
    exact ⟨table, state, some iterator, events, after, result, some fields, failed, inspected, reads, costs, present, actual,
      .created (.created registry iterator response fresh) run⟩

end LNF.Reducible
