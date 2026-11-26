module

public import LNF.Reducible.SourceNativeSetIteratorStableNext
import LNF.Reducible.SourceNativeGraphNextFrame

public section

/-! Actual iterator next writes update the SAME registry heap before pred add.
Actual pred call effects preserve the iterator words and remaining outgoing
table interval, including self-loops and failing calls. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeGraphIteratorNext_exists (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V)
    (scratch : Nat) (hash : V → Int) (registry : NativeSetRegistry V) (graph : SourceGraphSetState V)
    (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (iterator object table : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    (owned : NativeWordOwns registry.allocations (nativeSetIteratorBuffer iterator))
    (protectedIterator : NativeSetIteratorProtected scratch registry iterator)
    (fields : NativeSetIteratorFields) (entries : List (PythonSetProbeEntry V))
    (cursor : NativeSetIteratorCursor registry.heap dummy objectValue iterator object table state fields entries) :
    ∃ afterHeap result events,
      NativeSetIteratorNextRun registry.allocations registry.heap iterator fields dummy objectValue table state
        (pythonSetNextScan (entries.map sourceSetProbeSlot)).key false afterHeap result events
        (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected ∧
      NativeGraphClientReady dummy objectValue scratch hash (nativeSetIteratorAfterRegistry registry afterHeap) graph ∧
      NativeSetIteratorWords afterHeap iterator result ∧
      ((pythonSetNextScan (entries.map sourceSetProbeSlot)).key = none →
        result.setPointer = 0 ∧ result.position = state.array.entries.length + 1 ∧ result.lengthHint = 0 ∧ result.used = state.metadata.used) ∧
      (∀ target, (pythonSetNextScan (entries.map sourceSetProbeSlot)).key = some target →
        NativeSetIteratorCursor afterHeap dummy objectValue iterator object table state result
          (entries.drop (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected)) := by
  obtain ⟨afterHeap, result, events, run, words, exhausted, yielded⟩ := nativeSetIteratorCursor_next_exists dummy dummyPositive objectValue scratch iterator object table state
    registry.allocations registry.heap (ready.receivers.fields object table state present) owned (protectedIterator object table state present).2.1.symm fields entries cursor
  exact ⟨afterHeap, result, events, run,
    nativeSetIteratorNextRun_registry_ready dummy objectValue scratch hash registry graph ready iterator fields table state run protectedIterator, words, exhausted, yielded⟩

theorem nativeGraphPredCallStep_iterator_cursor (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source target : V) (identity : Nat) (malloc : NativeSetReceiverState V → Nat → Option Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {event : SourceGraphSetEvent V} {failed : Bool} {cost : SourceSetCallCost}
    (step : NativeGraphCallStep dummy objectValue scratch hash ⟨false, target, ⟨true, source, identity, malloc⟩⟩ registry graph after result event failed cost)
    (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (iterator object table : Nat) (state : SourceSetStoredState V)
    (reference : graph.refs true source = some object) (present : registry.records object = some (table, state))
    (owned : NativeWordOwns registry.allocations (nativeSetIteratorBuffer iterator))
    (protectedIterator : NativeSetIteratorProtected scratch registry iterator)
    (fields : NativeSetIteratorFields) (entries : List (PythonSetProbeEntry V))
    (cursor : NativeSetIteratorCursor registry.heap dummy objectValue iterator object table state fields entries) :
    after.records object = some (table, state) ∧
      NativeWordOwns after.allocations (nativeSetIteratorBuffer iterator) ∧
      NativeSetIteratorProtected scratch after iterator ∧
      NativeSetIteratorCursor after.heap dummy objectValue iterator object table state fields entries := by
  have outgoingFrame := nativeGraphPredCallStep_outgoing_client_frame dummy objectValue scratch hash source target identity malloc step ready object table state reference present
  cases step with
  | call receiver receiverTable record before branch nativeResult cost receiverRef found completed receiverPresent call sourceStep =>
    have iteratorFrame := nativeSetRegistryCall_iterator_frame dummy objectValue scratch hash registry receiver _ call iterator owned protectedIterator fields cursor.words
    have protectedAfter := nativeSetRegistryCall_iterator_protected dummy objectValue scratch hash registry receiver _ call iterator owned protectedIterator
    exact ⟨outgoingFrame.1, iteratorFrame.1, protectedAfter,
      nativeSetIteratorCursor_frame registry.heap nativeResult.heap dummy objectValue iterator object table state fields entries cursor iteratorFrame.2.2 outgoingFrame.2.2.2⟩

end LNF.Reducible
