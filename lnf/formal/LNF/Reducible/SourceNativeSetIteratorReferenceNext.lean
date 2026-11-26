module

public import LNF.Reducible.SourceNativeSetIteratorStableNext
public import LNF.NativeReferenceCount
public import LNF.NativeByteLibraryLifetime

public section

/-! Literal next reference suffixes on the SAME current scan/field paths.
The returned pointer comes from actual table tests/final key read. Initial
owned counter words and physical separation derive the suffix, not post-scan
counter certificates. Size-change is still a client error prefix; last set
DECREF exposes deallocator handoff, without supplying callback effects. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

theorem nativeSetIteratorKeyTests_return_active (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy table slots : Nat)
    {position pointer inspected : Nat} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorKeyTests allocations heap dummy table slots position (some pointer) events inspected) :
    ∃ terminal, 0 < pointer ∧ pointer ≠ dummy ∧ NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * terminal) pointer := by
  generalize answer : some pointer = result at run
  induction run with
  | exhausted => cases answer
  | active position observed positive different read => cases answer; exact ⟨position, positive, different, read⟩
  | null read tail ih | dummy positive read tail ih => exact ih answer

theorem nativeSetIteratorAdvanceRun_return_active (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy table slots pointer : Nat) {inspected : Nat} {after : NativeWordHeap}
    {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorAdvanceRun allocations heap iterator fields dummy table slots (some pointer) inspected after result events) :
    ∃ terminal, 0 < pointer ∧ pointer ≠ dummy ∧ NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * terminal) pointer := by
  cases run with
  | yielded tests terminal owned bounded positive lengthBound lengthRead keyRead =>
    exact nativeSetIteratorKeyTests_return_active allocations heap dummy table slots tests

@[expose] def NativeSetIteratorKeyReferenceFields (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator dummy table slots : Nat) : Prop :=
  ∀ position pointer, NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * position) pointer →
    0 < pointer → pointer ≠ dummy → ∃ count,
      NativeWordOwns allocations (nativeReferenceCountBuffer pointer) ∧ heap pointer = some count ∧
      0 < count ∧ count + 1 < 2 ^ 63 ∧ NativeWordBuffersDisjoint (nativeReferenceCountBuffer pointer) (nativeSetIteratorBuffer iterator)

@[expose] def NativeSetIteratorSetReferenceFields (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator object : Nat) : Prop :=
  object ≠ 0 → ∃ count, NativeWordOwns allocations (nativeReferenceCountBuffer object) ∧ heap object = some count ∧
    0 < count ∧ count < 2 ^ 63 ∧ NativeWordBuffersDisjoint (nativeReferenceCountBuffer object) (nativeSetIteratorBuffer iterator)

inductive NativeSetIteratorReferenceNextRun (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy table : Nat) (state : SourceSetStoredState V) :
    Option Nat → Bool → NativeWordHeap → NativeSetIteratorFields → List NativeOwnedMemoryEvent → Nat → Option Nat → Bool → Prop where
  | detached {events : List NativeOwnedMemoryEvent} :
      NativeSetIteratorGuardRun allocations heap iterator fields state.metadata.used .detached heap fields events →
      NativeSetIteratorReferenceNextRun allocations heap iterator fields dummy table state none false heap fields events 0 none false
  | changed {after : NativeWordHeap} {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent} :
      NativeSetIteratorGuardRun allocations heap iterator fields state.metadata.used .sizeChanged after result events →
      NativeSetIteratorReferenceNextRun allocations heap iterator fields dummy table state none true after result events 0 none false
  | exhausted {phase after : NativeWordHeap} {result : NativeSetIteratorFields} {guardEvents advanceEvents referenceEvents : List NativeOwnedMemoryEvent}
      {inspected count : Nat} {deallocate : Bool} :
      NativeSetIteratorGuardRun allocations heap iterator fields state.metadata.used .proceed heap fields guardEvents →
      NativeOwnedMemoryRun allocations (nativeSetIteratorScanLoadEvents iterator fields.setPointer table fields state) heap heap →
      NativeSetIteratorAdvanceRun allocations heap iterator fields dummy table state.array.entries.length none inspected phase result advanceEvents →
      NativeReferenceCountRun allocations phase fields.setPointer false count after deallocate referenceEvents →
      NativeWordBuffersDisjoint (nativeReferenceCountBuffer fields.setPointer) (nativeSetIteratorBuffer iterator) →
      NativeSetIteratorReferenceNextRun allocations heap iterator fields dummy table state none false after result
        ((guardEvents ++ nativeSetIteratorScanLoadEvents iterator fields.setPointer table fields state ++ advanceEvents) ++ referenceEvents)
        inspected (some fields.setPointer) deallocate
  | yielded {phase after : NativeWordHeap} {result : NativeSetIteratorFields} {guardEvents advanceEvents referenceEvents : List NativeOwnedMemoryEvent}
      {inspected count pointer : Nat} :
      NativeSetIteratorGuardRun allocations heap iterator fields state.metadata.used .proceed heap fields guardEvents →
      NativeOwnedMemoryRun allocations (nativeSetIteratorScanLoadEvents iterator fields.setPointer table fields state) heap heap →
      NativeSetIteratorAdvanceRun allocations heap iterator fields dummy table state.array.entries.length (some pointer) inspected phase result advanceEvents →
      NativeReferenceCountRun allocations phase pointer true count after false referenceEvents →
      NativeWordBuffersDisjoint (nativeReferenceCountBuffer pointer) (nativeSetIteratorBuffer iterator) →
      NativeSetIteratorReferenceNextRun allocations heap iterator fields dummy table state (some pointer) false after result
        ((guardEvents ++ nativeSetIteratorScanLoadEvents iterator fields.setPointer table fields state ++ advanceEvents) ++ referenceEvents)
        inspected (some pointer) false

theorem nativeSetIteratorReferenceNextRun_memory (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy table : Nat) (state : SourceSetStoredState V)
    {pointer counter : Option Nat} {failed deallocate : Bool} {after : NativeWordHeap} {result : NativeSetIteratorFields}
    {events : List NativeOwnedMemoryEvent} {inspected : Nat}
    (run : NativeSetIteratorReferenceNextRun allocations heap iterator fields dummy table state pointer failed after result events inspected counter deallocate) :
    NativeOwnedMemoryRun allocations events heap after := by
  cases run with
  | detached guard | changed guard => exact nativeSetIteratorGuardRun_memory allocations heap iterator fields _ guard
  | exhausted guard loads advance reference separate | yielded guard loads advance reference separate =>
    exact nativeOwnedMemoryRun_append allocations
      (nativeOwnedMemoryRun_append allocations (nativeOwnedMemoryRun_append allocations (nativeSetIteratorGuardRun_memory allocations heap iterator fields _ guard) loads)
        (nativeSetIteratorAdvanceRun_memory allocations heap iterator fields dummy table _ advance))
      (nativeReferenceCountRun_memory allocations _ _ reference)

theorem nativeSetIteratorReferenceNextRun_fields (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy table : Nat) (state : SourceSetStoredState V)
    {pointer counter : Option Nat} {failed deallocate : Bool} {after : NativeWordHeap} {result : NativeSetIteratorFields}
    {events : List NativeOwnedMemoryEvent} {inspected : Nat}
    (run : NativeSetIteratorReferenceNextRun allocations heap iterator fields dummy table state pointer failed after result events inspected counter deallocate)
    (words : NativeSetIteratorWords heap iterator fields) : NativeSetIteratorWords after iterator result := by
  cases run with
  | detached guard | changed guard => exact nativeSetIteratorGuardRun_fields allocations heap iterator fields _ guard words
  | exhausted guard loads advance reference separate | yielded guard loads advance reference separate =>
    exact nativeSetIteratorWords_frame _ after iterator result
      (nativeSetIteratorAdvanceRun_fields allocations heap iterator fields dummy table _ advance words)
      (nativeReferenceCountRun_frame allocations _ _ reference _ separate)

theorem nativeSetIteratorReferenceNextRun_body (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy : Nat) (objectValue : Nat → V) (table : Nat) (state : SourceSetStoredState V)
    {pointer counter : Option Nat} {failed deallocate : Bool} {after : NativeWordHeap} {result : NativeSetIteratorFields}
    {events : List NativeOwnedMemoryEvent} {inspected : Nat}
    (run : NativeSetIteratorReferenceNextRun allocations heap iterator fields dummy table state pointer failed after result events inspected counter deallocate) :
    ∃ phase bodyEvents, NativeSetIteratorNextRun allocations heap iterator fields dummy objectValue table state (pointer.map objectValue) failed phase result bodyEvents inspected ∧
      events.length = bodyEvents.length + if counter.isSome then 2 else 0 := by
  cases run with
  | detached guard => exact ⟨_, _, .detached guard, by simp⟩
  | changed guard => exact ⟨_, _, .changed guard, by simp⟩
  | exhausted guard loads advance reference separate | yielded guard loads advance reference separate =>
    have length := (nativeReferenceCountRun_result allocations _ _ reference).2.2.2
    exact ⟨_, _, .normal guard loads advance, by simp only [List.length_append, Option.isSome_some, ite_true]; omega⟩

theorem nativeSetIteratorReferenceNextRun_of_next (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy : Nat) (objectValue : Nat → V) (table : Nat) (state : SourceSetStoredState V)
    {key : Option V} {failed : Bool} {phase : NativeWordHeap} {result : NativeSetIteratorFields} {bodyEvents : List NativeOwnedMemoryEvent} {inspected : Nat}
    (run : NativeSetIteratorNextRun allocations heap iterator fields dummy objectValue table state key failed phase result bodyEvents inspected)
    (keyReferences : NativeSetIteratorKeyReferenceFields allocations heap iterator dummy table state.array.entries.length)
    (setReference : NativeSetIteratorSetReferenceFields allocations heap iterator fields.setPointer) :
    ∃ pointer after events counter deallocate, pointer.map objectValue = key ∧
      NativeSetIteratorReferenceNextRun allocations heap iterator fields dummy table state pointer failed after result events inspected counter deallocate := by
  cases run with
  | detached guard => exact ⟨none, _, _, none, false, rfl, .detached guard⟩
  | changed guard => exact ⟨none, _, _, none, false, rfl, .changed guard⟩
  | @normal pointer after result guardEvents advanceEvents inspected guard loads advance =>
    cases pointer with
    | none =>
      obtain ⟨count, owned, observed, positive, bounded, separate⟩ := setReference (nativeSetIteratorGuardRun_proceed allocations heap iterator fields _ guard).1
      have member : NativeWordMember (nativeReferenceCountBuffer fields.setPointer) fields.setPointer := by
        simpa [nativeReferenceCountBuffer, nativeWordAddress] using nativeWordAddress_member (nativeReferenceCountBuffer fields.setPointer) 0 (by change 0 < 1; decide)
      have current := (nativeSetIteratorAdvanceRun_frame allocations heap iterator fields dummy table _ advance _ separate.symm _ member).trans observed
      have reference := nativeReferenceCountRun_exists allocations _ fields.setPointer count owned current positive bounded false (by intro impossible; cases impossible)
      exact ⟨none, _, _, _, _, rfl, .exhausted guard loads advance reference separate⟩
    | some pointer =>
      obtain ⟨terminal, pointerPositive, different, read⟩ := nativeSetIteratorAdvanceRun_return_active allocations heap iterator fields dummy table _ pointer advance
      obtain ⟨count, owned, observed, positive, bounded, separate⟩ := keyReferences terminal pointer read pointerPositive different
      have member : NativeWordMember (nativeReferenceCountBuffer pointer) pointer := by
        simpa [nativeReferenceCountBuffer, nativeWordAddress] using nativeWordAddress_member (nativeReferenceCountBuffer pointer) 0 (by change 0 < 1; decide)
      have current := (nativeSetIteratorAdvanceRun_frame allocations heap iterator fields dummy table _ advance _ separate.symm _ member).trans observed
      have reference := nativeReferenceCountRun_exists allocations _ pointer count owned current positive (by omega) true (by intro same; exact bounded)
      exact ⟨some pointer, _, _, _, false, rfl, .yielded guard loads advance reference separate⟩

theorem nativeSetIteratorReferenceNextRun_yield_count (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy table : Nat) (state : SourceSetStoredState V) (pointer : Nat)
    {after : NativeWordHeap} {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent} {inspected : Nat} {deallocate : Bool}
    (run : NativeSetIteratorReferenceNextRun allocations heap iterator fields dummy table state (some pointer) false after result events inspected (some pointer) deallocate) :
    ∃ phase count referenceEvents, NativeReferenceCountRun allocations phase pointer true count after false referenceEvents ∧
      after pointer = some (count + 1) ∧ count + 1 < 2 ^ 63 ∧ deallocate = false ∧ referenceEvents.length = 2 := by
  cases run with
  | yielded guard loads advance reference separate =>
    have facts := nativeReferenceCountRun_result allocations _ pointer reference
    exact ⟨_, _, _, reference, by simpa [nativeReferenceCountResult] using facts.1,
      by simpa [nativeReferenceCountResult] using facts.2.1, rfl, facts.2.2.2⟩

theorem nativeSetIteratorReferenceNextRun_exhaustion_count (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy table : Nat) (state : SourceSetStoredState V)
    {after : NativeWordHeap} {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent} {inspected : Nat} {deallocate : Bool}
    (run : NativeSetIteratorReferenceNextRun allocations heap iterator fields dummy table state none false after result events inspected (some fields.setPointer) deallocate) :
    ∃ phase count referenceEvents, NativeReferenceCountRun allocations phase fields.setPointer false count after deallocate referenceEvents ∧
      after fields.setPointer = some (count - 1) ∧ (deallocate = true ↔ count = 1) ∧ referenceEvents.length = 2 := by
  cases run with
  | exhausted guard loads advance reference separate =>
    have facts := nativeReferenceCountRun_result allocations _ fields.setPointer reference
    exact ⟨_, _, _, reference, by simpa [nativeReferenceCountResult] using facts.1,
      by simpa using facts.2.2.1, facts.2.2.2⟩

theorem nativeSetIteratorReferenceNextRun_byte_lifetime (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (wordHeap : NativeWordHeap) (iterator : Nat) (fields : NativeSetIteratorFields) (dummy table : Nat) (state : SourceSetStoredState V)
    {pointer counter : Option Nat} {failed deallocate : Bool} {after : NativeWordHeap} {result : NativeSetIteratorFields}
    {events : List NativeOwnedMemoryEvent} {inspected : Nat}
    (run : NativeSetIteratorReferenceNextRun allocations wordHeap iterator fields dummy table state pointer failed after result events inspected counter deallocate)
    (heap : NativeByteHeap) (matching : wordHeap = nativeAlignedByteWordHeap heap) :
    ∃ afterHeap, nativeAlignedByteWordHeap afterHeap = after ∧
      NativeByteLibraryLifetimeRun allocations heap (events.map (fun event => NativeByteLibraryLifetimeEvent.memory (nativeWordMemoryEventBytes event))) allocations afterHeap :=
  nativeOwnedMemoryRun_library_lifetime allocations valid (nativeSetIteratorReferenceNextRun_memory allocations wordHeap iterator fields dummy table state run) heap matching

variable [DecidableEq V]

theorem nativeSetIteratorCursor_reference_next_exists (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V)
    (scratch iterator object table : Nat) (state : SourceSetStoredState V) (allocations : List NativeWordBuffer) (heap : NativeWordHeap)
    (ready : NativeSetReceiverReady dummy objectValue object scratch ⟨allocations, heap, table, state⟩)
    (owned : NativeWordOwns allocations (nativeSetIteratorBuffer iterator))
    (separate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) (nativeSetTableBuffer table state.array.entries.length))
    (fields : NativeSetIteratorFields) (entries : List (PythonSetProbeEntry V))
    (cursor : NativeSetIteratorCursor heap dummy objectValue iterator object table state fields entries)
    (keyReferences : NativeSetIteratorKeyReferenceFields allocations heap iterator dummy table state.array.entries.length)
    (setReference : NativeSetIteratorSetReferenceFields allocations heap iterator fields.setPointer) :
    ∃ pointer after result events counter deallocate,
      pointer.map objectValue = (pythonSetNextScan (entries.map sourceSetProbeSlot)).key ∧
      NativeSetIteratorReferenceNextRun allocations heap iterator fields dummy table state pointer false after result events
        (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected counter deallocate ∧ NativeSetIteratorWords after iterator result := by
  obtain ⟨phase, result, bodyEvents, body, words, exhausted, yielded⟩ := nativeSetIteratorCursor_next_exists dummy dummyPositive objectValue scratch iterator object table state allocations heap ready owned separate fields entries cursor
  obtain ⟨pointer, after, events, counter, deallocate, value, actual⟩ := nativeSetIteratorReferenceNextRun_of_next allocations heap iterator fields dummy objectValue table state body keyReferences setReference
  exact ⟨pointer, after, result, events, counter, deallocate, value, actual,
    nativeSetIteratorReferenceNextRun_fields allocations heap iterator fields dummy table state actual cursor.words⟩

end LNF.Reducible
