module

public import LNF.Reducible.SourceNativeSetIteratorHeaderAcquire

public section

/-! Actual static header birth/count one and set INCREF start the SAME finite
field-row/pred-add heap. Every outcome retains iterator header words/owner.
This is the header/client body prefix before composed set/iterator DECREF,
type callback and GC teardown, not a complete native iterator return path. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive NativeGraphIteratorHeaderRowRun (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat)
    (iteratorMalloc : NativeSetRegistry V → Option Nat) (object table : Nat) (state : SourceSetStoredState V) (count type : Nat) :
    NativeSetRegistry V → SourceGraphSetState V → Option Nat → List (SourceGraphSetEvent V) → NativeSetRegistry V → SourceGraphSetState V →
      Option NativeSetIteratorFields → Bool → Nat → List (List NativeOwnedMemoryEvent) → List SourceSetCallCost → List NativeOwnedMemoryEvent → Prop where
  | allocationError (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) :
      NativeSetIteratorHeaderAcquireRun iteratorMalloc object state.metadata.used count type registry none registry [] →
      NativeGraphIteratorHeaderRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state count type
        registry graph none [] registry graph none true 0 [] [] []
  | created {registry acquired after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {iterator : Nat}
      {fields : NativeSetIteratorFields} {events : List (SourceGraphSetEvent V)} {failed : Bool} {slots : Nat}
      {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {acquireEvents : List NativeOwnedMemoryEvent} :
      NativeSetIteratorHeaderAcquireRun iteratorMalloc object state.metadata.used count type registry (some iterator) acquired acquireEvents →
      NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state state.array.entries
        (nativeSetIteratorInitialFields object state.metadata.used) acquired graph events after result fields failed slots reads costs →
      NativeGraphIteratorHeaderRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state count type
        registry graph (some iterator) events after result (some fields) failed slots reads costs acquireEvents

theorem nativeGraphIteratorHeaderRowRun_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (scratch : Nat) (hash : V → Int) (source : V) (identity : Nat)
    (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (provenance : NativeSetIteratorMallocProvenance iteratorMalloc) (object table : Nat) (state : SourceSetStoredState V) (count type flags : Nat)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (reference : graph.refs true source = some object) (present : registry.records object = some (table, state))
    (observed : registry.heap object = some count) (positive : 0 < count) (incrementBound : count + 1 < 2 ^ 63)
    (typeOwned : NativeWordOwns registry.allocations (nativeTypePrefixBuffer type)) (flagsWord : registry.heap (type + 168) = some flags)
    (staticType : flags &&& (2 ^ 9) = 0)
    (valid : ∀ target, target ∈ pythonSetKeys (state.array.entries.map sourceSetProbeSlot) → NativeSetReceiverRequestValid dummy objectValue hash ⟨true, source, identity, malloc target⟩)
    (registered : ∀ target, target ∈ pythonSetKeys (state.array.entries.map sourceSetProbeSlot) → ∃ receiver, graph.refs false target = some receiver) :
    ∃ answer events after result fields failed slots reads costs acquireEvents,
      NativeGraphIteratorHeaderRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state count type registry graph answer events after result fields failed slots reads costs acquireEvents := by
  obtain ⟨answer, acquired, acquireEvents, acquisition⟩ := nativeSetIteratorHeaderAcquireRun_exists dummy objectValue scratch hash registry graph ready
    object table state present count observed positive incrementBound type flags typeOwned flagsWord staticType iteratorMalloc provenance
  have acquiredPost := nativeSetIteratorHeaderAcquireRun_post dummy objectValue scratch hash registry graph ready object table count type state present iteratorMalloc acquisition
  cases answer with
  | none =>
    cases acquisition with
    | error response => exact ⟨none, [], registry, graph, none, true, 0, [], [], [], .allocationError registry graph (.error registry response)⟩
  | some iterator =>
    have initial := acquiredPost.2 iterator rfl
    have records := (nativeSetIteratorHeaderAcquireRun_prefix iteratorMalloc object state.metadata.used count type acquisition).1
    have acquiredPresent : acquired.records object = some (table, state) := by rw [records]; exact present
    have cursor := nativeSetIteratorInitialWords_cursor dummy objectValue scratch acquired.allocations acquired.heap iterator object table state
      (acquiredPost.1.receivers.fields object table state acquiredPresent) initial.2.1
    obtain ⟨events, after, result, fields, failed, slots, reads, costs, row⟩ := nativeGraphIteratorRowRun_exists dummy dummyPositive dummyBound objectValue scratch hash
      source identity malloc iterator object table state state.array.entries (nativeSetIteratorInitialFields object state.metadata.used) acquired graph acquiredPost.1 reference acquiredPresent
      initial.1 initial.2.2.2.1 cursor valid registered
    exact ⟨some iterator, events, after, result, some fields, failed, slots, reads, costs, acquireEvents, .created acquisition row⟩

theorem nativeGraphIteratorHeaderRowRun_post (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V) (count type : Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {answer : Option Nat} {fields : Option NativeSetIteratorFields}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {slots : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {acquireEvents : List NativeOwnedMemoryEvent}
    (run : NativeGraphIteratorHeaderRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state count type registry graph answer events after result fields failed slots reads costs acquireEvents)
    (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) (reference : graph.refs true source = some object)
    (present : registry.records object = some (table, state)) :
    NativeGraphSetBinding after result ∧ NativeSetRegistrySeparated scratch after ∧
      (failed = false → NativeGraphClientReady dummy objectValue scratch hash after result) ∧
      (∀ iterator, answer = some iterator → NativeWordOwns after.allocations (nativeSetIteratorBuffer iterator) ∧
        NativeSetIteratorProtected scratch after iterator ∧ NativeObjectHeaderWords after.heap iterator 1 type) := by
  cases run with
  | allocationError => exact ⟨ready.binding, ready.receivers.separated, (by intro impossible; cases impossible), (by intro iterator impossible; cases impossible)⟩
  | created acquisition row =>
    have acquiredPost := nativeSetIteratorHeaderAcquireRun_post dummy objectValue scratch hash registry graph ready object table count type state present iteratorMalloc acquisition
    have initial := acquiredPost.2 _ rfl
    have records := (nativeSetIteratorHeaderAcquireRun_prefix iteratorMalloc object state.metadata.used count type acquisition).1
    have acquiredPresent : _ := records ▸ present
    have cursor := nativeSetIteratorInitialWords_cursor dummy objectValue scratch _ _ _ object table state
      (acquiredPost.1.receivers.fields object table state acquiredPresent) initial.2.1
    have payload := nativeGraphIteratorRowRun_post dummy dummyPositive objectValue scratch hash source identity malloc _ object table state row
      acquiredPost.1 reference acquiredPresent initial.1 initial.2.2.2.1 cursor
    have header := nativeGraphIteratorRowRun_header dummy objectValue scratch hash source identity malloc _ object table 1 type state row
      initial.1 initial.2.2.2.1 initial.2.2.2.2
    exact ⟨payload.binding, payload.separated, fun ok => (payload.normal ok).1,
      by intro other same; cases same; exact ⟨payload.owned, payload.protectedIterator, header⟩⟩

theorem nativeGraphIteratorHeaderRowRun_project (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V) (count type : Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {answer : Option Nat} {fields : Option NativeSetIteratorFields}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {slots : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {acquireEvents : List NativeOwnedMemoryEvent}
    (run : NativeGraphIteratorHeaderRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state count type registry graph answer events after result fields failed slots reads costs acquireEvents) :
    ∃ methodFailed, (methodFailed = true → failed = true) ∧ SourceGraphSetRun 16 hash nativeSetHashWord64 objectValue events graph result methodFailed := by
  cases run with
  | allocationError => exact ⟨false, (by intro impossible; cases impossible), .done _⟩
  | created acquisition row => exact ⟨_, id, nativeGraphIteratorRowRun_project dummy objectValue scratch hash source identity malloc _ object table state row⟩

theorem nativeGraphIteratorHeaderRowRun_counts (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V) (count type : Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {answer : Option Nat} {fields : Option NativeSetIteratorFields}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {slots : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {acquireEvents : List NativeOwnedMemoryEvent}
    (run : NativeGraphIteratorHeaderRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state count type registry graph answer events after result fields failed slots reads costs acquireEvents) :
    acquireEvents.length = (if answer.isSome then 11 else 0) ∧ events.length = costs.length ∧ slots ≤ state.array.entries.length ∧
      reads.length ≤ (pythonSetKeys (state.array.entries.map sourceSetProbeSlot)).length + 1 ∧
      (reads.map List.length).sum ≤ 2 * slots + 10 * reads.length := by
  cases run with
  | allocationError => simp
  | created acquisition row =>
    exact ⟨(nativeSetIteratorHeaderAcquireRun_prefix iteratorMalloc object state.metadata.used count type acquisition).2,
      (nativeGraphIteratorRowRun_counts dummy objectValue scratch hash source identity malloc _ object table state row).1,
      nativeGraphIteratorRowRun_inspected dummy objectValue scratch hash source identity malloc _ object table state row,
      nativeGraphIteratorRowRun_calls_bound dummy objectValue scratch hash source identity malloc _ object table state row,
      nativeGraphIteratorRowRun_event_bound dummy objectValue scratch hash source identity malloc _ object table state row⟩

end LNF.Reducible
