module

public import LNF.Reducible.SourceNativeSetIteratorReferenceExit

public section

/-! Allocation/INCREF/fields, SAME finite scan/pred-add row, one set DECREF,
and client lease release share their actual heaps. Initial positive counter
and signed room are ordinary physical inputs; retained count and balanced
normal/early release are internally derived, not final certificates. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive NativeGraphIteratorReferenceRowRun (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat)
    (iteratorMalloc : NativeSetRegistry V → Option Nat) (object table : Nat) (state : SourceSetStoredState V) (count : Nat) :
    NativeSetRegistry V → SourceGraphSetState V → Option Nat → List (SourceGraphSetEvent V) → NativeSetRegistry V → SourceGraphSetState V →
      Bool → Nat → List (List NativeOwnedMemoryEvent) → List SourceSetCallCost → List NativeOwnedMemoryEvent → Prop where
  | allocationError (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) :
      NativeSetIteratorAcquireRun iteratorMalloc object state.metadata.used count registry none registry [] →
      NativeGraphIteratorReferenceRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state count
        registry graph none [] registry graph true 0 [] [] []
  | completed {registry acquired body after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {iterator : Nat}
      {fields : NativeSetIteratorFields} {events : List (SourceGraphSetEvent V)} {failed : Bool} {slots : Nat}
      {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {acquireEvents exitEvents : List NativeOwnedMemoryEvent} :
      NativeSetIteratorAcquireRun iteratorMalloc object state.metadata.used count registry (some iterator) acquired acquireEvents →
      NativeGraphIteratorRowRun dummy objectValue scratch hash source identity malloc iterator object table state state.array.entries
        (nativeSetIteratorInitialFields object state.metadata.used) acquired graph events body result fields failed slots reads costs →
      NativeSetIteratorReferenceExitRun body iterator object count fields failed after exitEvents →
      NativeGraphIteratorReferenceRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state count
        registry graph (some iterator) events after result failed slots reads costs (acquireEvents ++ exitEvents)

theorem nativeGraphIteratorReferenceRowRun_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (scratch : Nat) (hash : V → Int) (source : V) (identity : Nat)
    (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (provenance : NativeSetIteratorMallocProvenance iteratorMalloc) (object table : Nat) (state : SourceSetStoredState V) (count : Nat)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (reference : graph.refs true source = some object) (present : registry.records object = some (table, state))
    (observed : registry.heap object = some count) (positive : 0 < count) (incrementBound : count + 1 < 2 ^ 63)
    (valid : ∀ target, target ∈ pythonSetKeys (state.array.entries.map sourceSetProbeSlot) → NativeSetReceiverRequestValid dummy objectValue hash ⟨true, source, identity, malloc target⟩)
    (registered : ∀ target, target ∈ pythonSetKeys (state.array.entries.map sourceSetProbeSlot) → ∃ receiver, graph.refs false target = some receiver) :
    ∃ answer events after result failed slots reads costs referenceEvents,
      NativeGraphIteratorReferenceRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state count registry graph answer events after result failed slots reads costs referenceEvents := by
  obtain ⟨answer, acquired, acquireEvents, acquisition, acquiredReady, fields⟩ := nativeSetIteratorAcquireRun_exists dummy objectValue scratch hash registry graph ready
    object table state present count observed positive incrementBound iteratorMalloc provenance
  cases answer with
  | none =>
    cases acquisition with
    | error response => exact ⟨none, [], registry, graph, true, 0, [], [], [], .allocationError registry graph (.error registry response)⟩
  | some iterator =>
    have initial := fields iterator rfl
    have acquiredRecords := (nativeSetIteratorAcquireRun_prefix iteratorMalloc object state.metadata.used count acquisition).1
    have acquiredPresent : acquired.records object = some (table, state) := by rw [acquiredRecords]; exact present
    have live := nativeSetIteratorAcquireRun_owner iteratorMalloc object state.metadata.used count iterator acquisition
    have cursor := nativeSetIteratorInitialWords_cursor dummy objectValue scratch acquired.allocations acquired.heap iterator object table state
      (acquiredReady.receivers.fields object table state acquiredPresent) initial.2.1
    obtain ⟨events, body, result, fieldsAfter, failed, slots, reads, costs, row⟩ := nativeGraphIteratorRowRun_exists dummy dummyPositive dummyBound objectValue scratch hash
      source identity malloc iterator object table state state.array.entries (nativeSetIteratorInitialFields object state.metadata.used) acquired graph acquiredReady reference acquiredPresent
      initial.1 initial.2.2.2 cursor valid registered
    have post := nativeGraphIteratorRowRun_post dummy dummyPositive objectValue scratch hash source identity malloc iterator object table state row
      acquiredReady reference acquiredPresent initial.1 initial.2.2.2 cursor
    have bodyReady := nativeGraphIteratorRowRun_outgoing_ready dummy objectValue scratch hash source identity malloc iterator object table state row acquiredReady reference acquiredPresent live initial.2.2.2
    have retained := nativeGraphIteratorRowRun_owner dummy objectValue scratch hash source identity malloc iterator object table state row live initial.2.2.2
    have member : NativeWordMember (nativeSetObjectBuffer object) object := nativeWordAddress_member _ 0 (by change 0 < 25; decide)
    have currentCount : body.heap object = some (count + 1) :=
      (nativeGraphIteratorRowRun_outgoing_words dummy objectValue scratch hash source identity malloc iterator object table state row acquiredReady reference acquiredPresent live initial.2.2.2 object member).trans initial.2.2.1
    have pointer : fieldsAfter.setPointer = if failed then object else 0 := by
      cases failed with
      | false => exact (post.normal rfl).2.1
      | true =>
        exact nativeGraphIteratorRowRun_failed_pointer dummy dummyPositive objectValue scratch hash source identity malloc iterator object table state row rfl
          acquiredReady reference acquiredPresent initial.1 initial.2.2.2 cursor
    have referenceOwned := nativeWordOwns_subview body.allocations _ _ bodyReady.storage.1 (nativeReferenceCountBuffer_set_subview object)
    have objectPositive := (nativeWordOwns_valid body.allocations bodyReady.allocationsValid _ bodyReady.storage.1).1
    have separate := nativeWordSubview_disjoint _ _ _ _ (nativeReferenceCountBuffer_set_subview object) (nativeWordSubview_refl _)
      (retained.2 object table state post.present).1
    obtain ⟨after, exitEvents, exit⟩ := nativeSetIteratorReferenceExitRun_exists body iterator object count fieldsAfter failed pointer objectPositive retained.1 post.words
      referenceOwned currentCount positive incrementBound separate
    exact ⟨some iterator, events, after, result, failed, slots, reads, costs, _, .completed acquisition row exit⟩

theorem nativeGraphIteratorReferenceRowRun_counts (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : NativeSetRegistry V → Option Nat)
    (object table : Nat) (state : SourceSetStoredState V) (count : Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {answer : Option Nat} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {slots : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {referenceEvents : List NativeOwnedMemoryEvent}
    (run : NativeGraphIteratorReferenceRowRun dummy objectValue scratch hash source identity malloc iteratorMalloc object table state count registry graph answer events after result failed slots reads costs referenceEvents) :
    referenceEvents.length = (if answer.isSome then 11 else 0) ∧ events.length = costs.length ∧ slots ≤ state.array.entries.length ∧
      reads.length ≤ (pythonSetKeys (state.array.entries.map sourceSetProbeSlot)).length + 1 ∧
      (reads.map List.length).sum ≤ 2 * slots + 10 * reads.length := by
  cases run with
  | allocationError => simp
  | completed acquisition row exit =>
    have first := (nativeSetIteratorAcquireRun_prefix iteratorMalloc object state.metadata.used count acquisition).2.1
    have last := (nativeSetIteratorReferenceExitRun_project _ _ _ _ _ exit).choose_spec.2.2.2.2
    have rows := nativeGraphIteratorRowRun_counts dummy objectValue scratch hash source identity malloc _ object table state row
    refine ⟨?_, rows.1, nativeGraphIteratorRowRun_inspected dummy objectValue scratch hash source identity malloc _ object table state row,
      nativeGraphIteratorRowRun_calls_bound dummy objectValue scratch hash source identity malloc _ object table state row,
      nativeGraphIteratorRowRun_event_bound dummy objectValue scratch hash source identity malloc _ object table state row⟩
    simp only [Option.isSome_some, ite_true] at first ⊢
    simp only [List.length_append]
    omega

end LNF.Reducible
