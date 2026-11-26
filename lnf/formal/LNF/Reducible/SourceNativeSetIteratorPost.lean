module

public import LNF.Reducible.SourceNativeGraphIteratorRowWork

public section

/-! Postconditions and primitive event bounds for the SAME actual next run.
Attached normal runs expose their actual advance; maintained physical cursor
facts derive yield/exhaustion fields without supplying a final certificate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

theorem nativeSetIteratorNextRun_attached_advance (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy : Nat) (objectValue : Nat → V) (table : Nat) (state : SourceSetStoredState V)
    {key : Option V} {failed : Bool} {after : NativeWordHeap} {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent} {inspected : Nat}
    (run : NativeSetIteratorNextRun allocations heap iterator fields dummy objectValue table state key failed after result events inspected)
    (ok : failed = false) (attached : fields.setPointer ≠ 0) :
    ∃ pointer advanceEvents, pointer.map objectValue = key ∧
      NativeSetIteratorAdvanceRun allocations heap iterator fields dummy table state.array.entries.length pointer inspected after result advanceEvents := by
  cases run with
  | detached guard => cases guard with | detached zero read => exact False.elim (attached zero)
  | changed guard => cases ok
  | normal guard loads advance => exact ⟨_, _, rfl, advance⟩

theorem nativeSetIteratorCursor_next_post (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator object : Nat)
    (fields : NativeSetIteratorFields) (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V) (table : Nat) (state : SourceSetStoredState V)
    (entries : List (PythonSetProbeEntry V)) (cursor : NativeSetIteratorCursor heap dummy objectValue iterator object table state fields entries)
    (objectPositive : 0 < object) (tableOwned : NativeWordOwns allocations (nativeSetTableBuffer table state.array.entries.length))
    (separate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) (nativeSetTableBuffer table state.array.entries.length))
    {key : Option V} {failed : Bool} {after : NativeWordHeap} {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent} {inspected : Nat}
    (run : NativeSetIteratorNextRun allocations heap iterator fields dummy objectValue table state key failed after result events inspected)
    (ok : failed = false) (keyMatch : key = (pythonSetNextScan (entries.map sourceSetProbeSlot)).key)
    (inspectedMatch : inspected = (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected) :
    (key = none → result.setPointer = 0 ∧ result.position = state.array.entries.length + 1 ∧ result.lengthHint = 0 ∧ result.used = state.metadata.used) ∧
      (∀ target, key = some target → NativeSetIteratorCursor after dummy objectValue iterator object table state result
        (entries.drop (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected)) := by
  have attached : fields.setPointer ≠ 0 := by rw [cursor.setPointer]; exact Nat.ne_of_gt objectPositive
  obtain ⟨pointer, advanceEvents, value, advance⟩ := nativeSetIteratorNextRun_attached_advance allocations heap iterator fields dummy objectValue table state run ok attached
  rw [inspectedMatch] at advance
  have scanned : pointer.map objectValue = (pythonSetNextScan (entries.map sourceSetProbeSlot)).key := value.trans keyMatch
  constructor
  · intro exhausted
    cases pointer with
    | some pointer => simp only [Option.map_some, exhausted] at value; cases value
    | none => exact (nativeSetIteratorCursor_exhaust allocations heap iterator object fields dummy objectValue table state entries cursor advance scanned).2
  · intro target yielded
    cases pointer with
    | none => simp only [Option.map_none, yielded] at value; cases value
    | some pointer => exact nativeSetIteratorCursor_yield allocations heap iterator object fields dummy dummyPositive objectValue table state entries cursor tableOwned separate advance scanned

theorem nativeSetIteratorAdvanceRun_event_bound (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy table slots : Nat) {pointer : Option Nat} {inspected : Nat} {after : NativeWordHeap}
    {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorAdvanceRun allocations heap iterator fields dummy table slots pointer inspected after result events) :
    events.length ≤ 2 * inspected + 4 := by
  cases run with
  | exhausted tests owned bounded =>
    have count := nativeSetIteratorKeyTests_read_count allocations heap dummy table slots tests
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  | yielded tests terminal owned bounded positive lengthBound lengthRead keyRead =>
    have count := nativeSetIteratorKeyTests_read_count allocations heap dummy table slots tests
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem nativeSetIteratorNextRun_event_bound (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy : Nat) (objectValue : Nat → V) (table : Nat) (state : SourceSetStoredState V)
    {key : Option V} {failed : Bool} {after : NativeWordHeap} {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent} {inspected : Nat}
    (run : NativeSetIteratorNextRun allocations heap iterator fields dummy objectValue table state key failed after result events inspected) :
    events.length ≤ 2 * inspected + 10 := by
  cases run with
  | detached guard => cases guard; simp
  | changed guard => cases guard; simp [nativeSetIteratorGuardEvents]
  | normal guard loads advance =>
    rename_i pointer guardEvents advanceEvents
    have guardCount : guardEvents.length = 3 := by cases guard; rfl
    have count := nativeSetIteratorAdvanceRun_event_bound allocations heap iterator fields dummy table _ advance
    simp only [List.length_append, nativeSetIteratorScanLoadEvents, List.length_cons, List.length_nil]
    omega

end LNF.Reducible
