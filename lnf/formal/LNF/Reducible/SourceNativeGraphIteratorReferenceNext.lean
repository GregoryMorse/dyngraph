module

public import LNF.Reducible.SourceNativeSetIteratorReferenceNext
import LNF.Reducible.SourceNativeGCIteratorClientReady
import LNF.Reducible.SourceNativeSetByteLifetime
import LNF.Reducible.SourceGraphPredRowIterator

public section

/-! Yielded-key INCREF is before the SAME current graph pred-add call.
Initial physical counter/client geometry derives graph readiness and suffix
cursor survival; actual method owner changes retain the yielded counter.
This adds the missing iterator reference suffix, not hash/equality/key-add/
dictionary/callback/error/collector or whole native runtime implementation. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

def NativeSetIteratorKeyRegistryProtection (scratch : Nat) (registry : NativeSetRegistry V) (dummy table slots : Nat) : Prop :=
  ∀ position pointer, NativeOwnedWordRead registry.allocations registry.heap (nativeSetTableBuffer table slots) (2 * position) pointer →
    0 < pointer → pointer ≠ dummy → NativeSetRegistryViewProtected scratch registry (nativeReferenceCountBuffer pointer)

theorem nativeSetIteratorReferenceNextRun_registry_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (iterator object table : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    (fields : NativeSetIteratorFields) (setPointer : fields.setPointer = object)
    {pointer counter : Option Nat} {failed deallocate : Bool} {after : NativeWordHeap} {result : NativeSetIteratorFields}
    {events : List NativeOwnedMemoryEvent} {inspected : Nat}
    (run : NativeSetIteratorReferenceNextRun registry.allocations registry.heap iterator fields dummy table state pointer failed after result events inspected counter deallocate)
    (protectedIterator : NativeSetIteratorProtected scratch registry iterator)
    (protectedKeys : NativeSetIteratorKeyRegistryProtection scratch registry dummy table state.array.entries.length) :
    NativeGraphClientReady dummy objectValue scratch hash (nativeSetIteratorAfterRegistry registry after) graph := by
  cases run with
  | detached guard => exact nativeSetIteratorNextRun_registry_ready dummy objectValue scratch hash registry graph ready iterator fields table state (.detached guard) protectedIterator
  | changed guard => exact nativeSetIteratorNextRun_registry_ready dummy objectValue scratch hash registry graph ready iterator fields table state (.changed guard) protectedIterator
  | exhausted guard loads advance reference separate =>
    have phaseReady := nativeSetIteratorNextRun_registry_ready dummy objectValue scratch hash registry graph ready iterator fields table state (.normal guard loads advance) protectedIterator
    rw [setPointer] at reference
    exact nativeReferenceCountRun_registry_ready dummy objectValue scratch hash _ graph phaseReady object table state present reference
  | yielded guard loads advance reference separate =>
    have phaseReady := nativeSetIteratorNextRun_registry_ready dummy objectValue scratch hash registry graph ready iterator fields table state (.normal guard loads advance) protectedIterator
    obtain ⟨terminal, positive, different, read⟩ := nativeSetIteratorAdvanceRun_return_active registry.allocations registry.heap iterator fields dummy table _ _ advance
    exact nativeReferenceCountRun_protected_registry_ready dummy objectValue scratch hash _ graph phaseReady _ reference (protectedKeys terminal _ read positive different)

omit [DecidableEq V] in
theorem nativeSetIteratorReferenceNextRun_yield_cursor (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V)
    (scratch : Nat) (registry : NativeSetRegistry V) (iterator object table : Nat) (state : SourceSetStoredState V)
    (present : registry.records object = some (table, state)) (fields : NativeSetIteratorFields) (entries : List (PythonSetProbeEntry V))
    (cursor : NativeSetIteratorCursor registry.heap dummy objectValue iterator object table state fields entries)
    (tableOwned : NativeWordOwns registry.allocations (nativeSetTableBuffer table state.array.entries.length))
    (separate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) (nativeSetTableBuffer table state.array.entries.length))
    (protectedKeys : NativeSetIteratorKeyRegistryProtection scratch registry dummy table state.array.entries.length)
    {pointer : Nat} {after : NativeWordHeap} {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent} {deallocate : Bool}
    (run : NativeSetIteratorReferenceNextRun registry.allocations registry.heap iterator fields dummy table state (some pointer) false after result events
      (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected (some pointer) deallocate)
    (value : (some pointer).map objectValue = (pythonSetNextScan (entries.map sourceSetProbeSlot)).key) :
    NativeSetIteratorCursor after dummy objectValue iterator object table state result (entries.drop (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected) := by
  cases run with
  | yielded guard loads advance reference iteratorSeparate =>
    have phaseCursor := nativeSetIteratorCursor_yield registry.allocations registry.heap iterator object fields dummy dummyPositive objectValue table state entries cursor tableOwned separate advance value
    obtain ⟨terminal, positive, different, read⟩ := nativeSetIteratorAdvanceRun_return_active registry.allocations registry.heap iterator fields dummy table _ pointer advance
    have tableSeparate := (protectedKeys terminal pointer read positive different object table state present).2.1.symm
    exact nativeSetIteratorCursor_frame _ after dummy objectValue iterator object table state result _ phaseCursor
      (nativeReferenceCountRun_frame registry.allocations _ pointer reference _ iteratorSeparate)
      (nativeReferenceCountRun_frame registry.allocations _ pointer reference _ tableSeparate)

theorem nativeGraphIteratorReferenceNext_exists (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (iterator object table : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    (owned : NativeWordOwns registry.allocations (nativeSetIteratorBuffer iterator)) (protectedIterator : NativeSetIteratorProtected scratch registry iterator)
    (fields : NativeSetIteratorFields) (entries : List (PythonSetProbeEntry V))
    (cursor : NativeSetIteratorCursor registry.heap dummy objectValue iterator object table state fields entries)
    (keyReferences : NativeSetIteratorKeyReferenceFields registry.allocations registry.heap iterator dummy table state.array.entries.length)
    (setReference : NativeSetIteratorSetReferenceFields registry.allocations registry.heap iterator fields.setPointer)
    (protectedKeys : NativeSetIteratorKeyRegistryProtection scratch registry dummy table state.array.entries.length) :
    ∃ pointer after result events counter deallocate,
      pointer.map objectValue = (pythonSetNextScan (entries.map sourceSetProbeSlot)).key ∧
      NativeSetIteratorReferenceNextRun registry.allocations registry.heap iterator fields dummy table state pointer false after result events
        (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected counter deallocate ∧
      NativeGraphClientReady dummy objectValue scratch hash (nativeSetIteratorAfterRegistry registry after) graph ∧ NativeSetIteratorWords after iterator result := by
  obtain ⟨pointer, after, result, events, counter, deallocate, value, run, words⟩ := nativeSetIteratorCursor_reference_next_exists dummy dummyPositive objectValue scratch iterator object table state
    registry.allocations registry.heap (ready.receivers.fields object table state present) owned (protectedIterator object table state present).2.1.symm fields entries cursor keyReferences setReference
  exact ⟨pointer, after, result, events, counter, deallocate, value, run,
    nativeSetIteratorReferenceNextRun_registry_ready dummy objectValue scratch hash registry graph ready iterator object table state present fields cursor.setPointer run protectedIterator protectedKeys, words⟩

theorem nativeGraphIteratorReferenceCall_byte_lifetime (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (source : V) (identity : Nat) (malloc : NativeSetReceiverState V → Nat → Option Nat)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (iterator table : Nat) (state : SourceSetStoredState V) (fields : NativeSetIteratorFields)
    {pointer : Nat} {counter : Option Nat} {phase : NativeWordHeap} {resultFields : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent} {inspected : Nat} {deallocate : Bool}
    (scan : NativeSetIteratorReferenceNextRun registry.allocations registry.heap iterator fields dummy table state (some pointer) false phase resultFields events inspected counter deallocate)
    {after : NativeSetRegistry V} {result : SourceGraphSetState V} {event : SourceGraphSetEvent V} {failed : Bool} {cost : SourceSetCallCost}
    (call : NativeGraphCallStep dummy objectValue scratch hash ⟨false, objectValue pointer, ⟨true, source, identity, malloc⟩⟩ (nativeSetIteratorAfterRegistry registry phase) graph after result event failed cost)
    (valid : NativeWordAllocationsValid registry.allocations) (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (matching : registry.heap = nativeAlignedByteWordHeap heap) :
    ∃ afterHeap byteEvents, nativeAlignedByteWordHeap afterHeap = after.heap ∧ NativeByteLibraryLifetimeRun registry.allocations heap byteEvents after.allocations afterHeap := by
  obtain ⟨phaseHeap, phaseMatching, actualScan⟩ := nativeSetIteratorReferenceNextRun_byte_lifetime registry.allocations valid registry.heap iterator fields dummy table state scan heap matching
  have phaseValid := (nativeByteLibraryLifetimeRun_valid actualScan valid heapValid).2
  obtain ⟨afterHeap, callEvents, afterMatching, actualCall⟩ := nativeGraphCallStep_byte_lifetime dummy objectValue scratch hash call valid phaseHeap phaseValid phaseMatching.symm
  exact ⟨afterHeap, _, afterMatching, nativeByteLibraryLifetimeRun_append actualScan actualCall⟩

theorem nativeGraphIteratorReferenceNext_call_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (scratch : Nat) (hash : V → Int) (source : V) (identity : Nat)
    (malloc : V → NativeSetReceiverState V → Nat → Option Nat)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (iterator object table : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    (owned : NativeWordOwns registry.allocations (nativeSetIteratorBuffer iterator)) (protectedIterator : NativeSetIteratorProtected scratch registry iterator)
    (fields : NativeSetIteratorFields) (entries : List (PythonSetProbeEntry V))
    (cursor : NativeSetIteratorCursor registry.heap dummy objectValue iterator object table state fields entries)
    (keyReferences : NativeSetIteratorKeyReferenceFields registry.allocations registry.heap iterator dummy table state.array.entries.length)
    (setReference : NativeSetIteratorSetReferenceFields registry.allocations registry.heap iterator fields.setPointer)
    (protectedKeys : NativeSetIteratorKeyRegistryProtection scratch registry dummy table state.array.entries.length)
    (valid : ∀ target, target ∈ pythonSetKeys (entries.map sourceSetProbeSlot) → NativeSetReceiverRequestValid dummy objectValue hash ⟨true, source, identity, malloc target⟩)
    (registered : ∀ target, target ∈ pythonSetKeys (entries.map sourceSetProbeSlot) → ∃ receiver, graph.refs false target = some receiver) :
    ∃ pointer phase resultFields events counter deallocate,
      pointer.map objectValue = (pythonSetNextScan (entries.map sourceSetProbeSlot)).key ∧
      NativeSetIteratorReferenceNextRun registry.allocations registry.heap iterator fields dummy table state pointer false phase resultFields events
        (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected counter deallocate ∧
      (∀ returned, pointer = some returned → ∃ after result event failed cost count,
        NativeGraphCallStep dummy objectValue scratch hash ⟨false, objectValue returned, ⟨true, source, identity, malloc (objectValue returned)⟩⟩
          (nativeSetIteratorAfterRegistry registry phase) graph after result event failed cost ∧
        NativeWordOwns after.allocations (nativeReferenceCountBuffer returned) ∧ after.heap returned = some (count + 1) ∧ count + 1 < 2 ^ 63) := by
  obtain ⟨pointer, phase, resultFields, events, counter, deallocate, value, scan, phaseReady, words⟩ := nativeGraphIteratorReferenceNext_exists dummy dummyPositive objectValue scratch hash registry graph ready
    iterator object table state present owned protectedIterator fields entries cursor keyReferences setReference protectedKeys
  refine ⟨pointer, phase, resultFields, events, counter, deallocate, value, scan, ?_⟩
  intro returned response
  rw [response] at value scan
  have found : (pythonSetNextScan (entries.map sourceSetProbeSlot)).key = some (objectValue returned) := value.symm
  have keys := sourceGraphSetNext_keys (entries.map sourceSetProbeSlot) (objectValue returned) found
  have included : objectValue returned ∈ pythonSetKeys (entries.map sourceSetProbeSlot) := by rw [keys]; exact List.mem_cons_self
  obtain ⟨after, result, event, failed, cost, call⟩ := nativeGraphCallStep_exists dummy dummyPositive dummyBound objectValue scratch hash
    ⟨false, objectValue returned, ⟨true, source, identity, malloc (objectValue returned)⟩⟩ (valid _ included)
    (nativeSetIteratorAfterRegistry registry phase) phaseReady.receivers graph phaseReady.graphValid.2.1 phaseReady.graphReady phaseReady.binding (registered _ included)
  cases scan with
  | yielded guard loads advance reference separate =>
    obtain ⟨terminal, positive, different, read⟩ := nativeSetIteratorAdvanceRun_return_active registry.allocations registry.heap iterator fields dummy table _ returned advance
    have protectedView := protectedKeys terminal returned read positive different
    have refOwned : NativeWordOwns registry.allocations (nativeReferenceCountBuffer returned) := by cases reference with | incref count read => exact read.owned
    have frame := nativeGraphCallStep_view_frame dummy objectValue scratch hash call _ refOwned (by change 0 < 1; decide) protectedView
    have countFacts := nativeReferenceCountRun_result registry.allocations _ returned reference
    have member : NativeWordMember (nativeReferenceCountBuffer returned) returned := by
      simpa [nativeReferenceCountBuffer, nativeWordAddress] using nativeWordAddress_member (nativeReferenceCountBuffer returned) 0 (by change 0 < 1; decide)
    exact ⟨after, result, event, failed, cost, _, call, frame.1,
      (frame.2.2 returned member).trans (by simpa [nativeReferenceCountResult, nativeSetIteratorAfterRegistry] using countFacts.1), by simpa [nativeReferenceCountResult] using countFacts.2.1⟩

theorem nativeGraphIteratorReferenceNext_byte_call_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (scratch : Nat) (hash : V → Int) (source : V) (identity : Nat)
    (malloc : V → NativeSetReceiverState V → Nat → Option Nat)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (iterator object table : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    (owned : NativeWordOwns registry.allocations (nativeSetIteratorBuffer iterator)) (protectedIterator : NativeSetIteratorProtected scratch registry iterator)
    (fields : NativeSetIteratorFields) (entries : List (PythonSetProbeEntry V))
    (cursor : NativeSetIteratorCursor registry.heap dummy objectValue iterator object table state fields entries)
    (keyReferences : NativeSetIteratorKeyReferenceFields registry.allocations registry.heap iterator dummy table state.array.entries.length)
    (setReference : NativeSetIteratorSetReferenceFields registry.allocations registry.heap iterator fields.setPointer)
    (protectedKeys : NativeSetIteratorKeyRegistryProtection scratch registry dummy table state.array.entries.length)
    (valid : ∀ target, target ∈ pythonSetKeys (entries.map sourceSetProbeSlot) → NativeSetReceiverRequestValid dummy objectValue hash ⟨true, source, identity, malloc target⟩)
    (registered : ∀ target, target ∈ pythonSetKeys (entries.map sourceSetProbeSlot) → ∃ receiver, graph.refs false target = some receiver)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (matching : registry.heap = nativeAlignedByteWordHeap heap) :
    ∃ pointer phase resultFields events counter deallocate,
      pointer.map objectValue = (pythonSetNextScan (entries.map sourceSetProbeSlot)).key ∧
      NativeSetIteratorReferenceNextRun registry.allocations registry.heap iterator fields dummy table state pointer false phase resultFields events
        (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected counter deallocate ∧
      (∀ returned, pointer = some returned → ∃ after result event failed cost count afterHeap byteEvents,
        NativeGraphCallStep dummy objectValue scratch hash ⟨false, objectValue returned, ⟨true, source, identity, malloc (objectValue returned)⟩⟩
          (nativeSetIteratorAfterRegistry registry phase) graph after result event failed cost ∧
        NativeWordOwns after.allocations (nativeReferenceCountBuffer returned) ∧ after.heap returned = some (count + 1) ∧ count + 1 < 2 ^ 63 ∧
        NativeByteLibraryLifetimeRun registry.allocations heap byteEvents after.allocations afterHeap ∧ nativeAlignedByteWordHeap afterHeap = after.heap) := by
  obtain ⟨pointer, phase, resultFields, events, counter, deallocate, value, scan, calls⟩ := nativeGraphIteratorReferenceNext_call_exists dummy dummyPositive dummyBound objectValue scratch hash source identity malloc
    registry graph ready iterator object table state present owned protectedIterator fields entries cursor keyReferences setReference protectedKeys valid registered
  refine ⟨pointer, phase, resultFields, events, counter, deallocate, value, scan, ?_⟩
  intro returned response
  obtain ⟨after, result, event, failed, cost, count, call, counterOwned, countResult, countBound⟩ := calls returned response
  rw [response] at scan
  obtain ⟨afterHeap, byteEvents, finalMatching, actual⟩ := nativeGraphIteratorReferenceCall_byte_lifetime dummy objectValue scratch hash source identity (malloc (objectValue returned))
    registry graph iterator table state fields scan call ready.allocations heap heapValid matching
  exact ⟨after, result, event, failed, cost, count, afterHeap, byteEvents, call, counterOwned, countResult, countBound, actual, finalMatching⟩

end LNF.Reducible
