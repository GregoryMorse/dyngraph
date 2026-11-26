module

public import LNF.Reducible.SourceNativeSetIteratorAdvance

public section

/-! Loaded iterator guards compose with current cursor/table/mask reads and
literal advance. Normal existence uses the ordinary stable cursor interval
invariant, not wanted next outputs. All detached and changed-size field paths
are explicit; type/refcount/GC/exception/library/byte/runtime stay open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

@[expose] def nativeSetIteratorScanLoadEvents (iterator object table : Nat) (fields : NativeSetIteratorFields) (state : SourceSetStoredState V) : List NativeOwnedMemoryEvent :=
  [.read (nativeSetIteratorBuffer iterator) 4 fields.position, .read (nativeSetHeaderBuffer object) 5 table,
    .read (nativeSetHeaderBuffer object) 4 (state.metadata.capacity - 1)]

inductive NativeSetIteratorNextRun (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy : Nat) (objectValue : Nat → V) (table : Nat) (state : SourceSetStoredState V) :
    Option V → Bool → NativeWordHeap → NativeSetIteratorFields → List NativeOwnedMemoryEvent → Nat → Prop where
  | detached {events : List NativeOwnedMemoryEvent} :
      NativeSetIteratorGuardRun allocations heap iterator fields state.metadata.used .detached heap fields events →
      NativeSetIteratorNextRun allocations heap iterator fields dummy objectValue table state none false heap fields events 0
  | changed {after : NativeWordHeap} {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent} :
      NativeSetIteratorGuardRun allocations heap iterator fields state.metadata.used .sizeChanged after result events →
      NativeSetIteratorNextRun allocations heap iterator fields dummy objectValue table state none true after result events 0
  | normal {pointer : Option Nat} {after : NativeWordHeap} {result : NativeSetIteratorFields}
      {guardEvents advanceEvents : List NativeOwnedMemoryEvent} {inspected : Nat} :
      NativeSetIteratorGuardRun allocations heap iterator fields state.metadata.used .proceed heap fields guardEvents →
      NativeOwnedMemoryRun allocations (nativeSetIteratorScanLoadEvents iterator fields.setPointer table fields state) heap heap →
      NativeSetIteratorAdvanceRun allocations heap iterator fields dummy table state.array.entries.length pointer inspected after result advanceEvents →
      NativeSetIteratorNextRun allocations heap iterator fields dummy objectValue table state (pointer.map objectValue) false after result
        (guardEvents ++ nativeSetIteratorScanLoadEvents iterator fields.setPointer table fields state ++ advanceEvents) inspected

theorem nativeSetIteratorNextRun_memory (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy : Nat) (objectValue : Nat → V) (table : Nat) (state : SourceSetStoredState V)
    {key : Option V} {failed : Bool} {after : NativeWordHeap} {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent} {inspected : Nat}
    (run : NativeSetIteratorNextRun allocations heap iterator fields dummy objectValue table state key failed after result events inspected) :
    NativeOwnedMemoryRun allocations events heap after := by
  cases run with
  | detached guard | changed guard => exact nativeSetIteratorGuardRun_memory allocations heap iterator fields _ guard
  | normal guard loads advance =>
    exact nativeOwnedMemoryRun_append allocations (nativeOwnedMemoryRun_append allocations (nativeSetIteratorGuardRun_memory allocations heap iterator fields _ guard) loads)
      (nativeSetIteratorAdvanceRun_memory allocations heap iterator fields dummy table _ advance)

theorem nativeSetIteratorNextRun_fields (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy : Nat) (objectValue : Nat → V) (table : Nat) (state : SourceSetStoredState V)
    {key : Option V} {failed : Bool} {after : NativeWordHeap} {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent} {inspected : Nat}
    (run : NativeSetIteratorNextRun allocations heap iterator fields dummy objectValue table state key failed after result events inspected)
    (represented : NativeSetIteratorWords heap iterator fields) : NativeSetIteratorWords after iterator result := by
  cases run with
  | detached guard | changed guard => exact nativeSetIteratorGuardRun_fields allocations heap iterator fields _ guard represented
  | normal guard loads advance => exact nativeSetIteratorAdvanceRun_fields allocations heap iterator fields dummy table _ advance represented

theorem nativeSetIteratorNextRun_frame (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy : Nat) (objectValue : Nat → V) (table : Nat) (state : SourceSetStoredState V)
    {key : Option V} {failed : Bool} {after : NativeWordHeap} {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent} {inspected : Nat}
    (run : NativeSetIteratorNextRun allocations heap iterator fields dummy objectValue table state key failed after result events inspected)
    (kept : NativeWordBuffer) (separate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) kept) (address : Nat) (member : NativeWordMember kept address) : after address = heap address := by
  cases run with
  | detached guard | changed guard => exact nativeSetIteratorGuardRun_frame allocations heap iterator fields _ guard kept separate address member
  | normal guard loads advance => exact nativeSetIteratorAdvanceRun_frame allocations heap iterator fields dummy table _ advance kept separate address member

theorem nativeSetIteratorNextRun_detached (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy : Nat) (objectValue : Nat → V) (table : Nat) (state : SourceSetStoredState V)
    (owned : NativeWordOwns allocations (nativeSetIteratorBuffer iterator)) (represented : NativeSetIteratorWords heap iterator fields) (detached : fields.setPointer = 0) :
    NativeSetIteratorNextRun allocations heap iterator fields dummy objectValue table state none false heap fields [.read (nativeSetIteratorBuffer iterator) 2 0] 0 :=
  .detached (.detached detached ⟨owned, by change 2 < 6; decide, by change heap (iterator + 16) = some 0; simpa only [detached] using represented.1⟩)

theorem nativeSetIteratorNextRun_attached_exists (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V) (scratch table : Nat) (state : SourceSetStoredState V)
    (ready : NativeSetReceiverReady dummy objectValue fields.setPointer scratch ⟨allocations, heap, table, state⟩)
    (owned : NativeWordOwns allocations (nativeSetIteratorBuffer iterator)) (represented : NativeSetIteratorWords heap iterator fields)
    (separate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) (nativeSetTableBuffer table state.array.entries.length))
    (protocol : fields.used = state.metadata.used → ∃ entries,
      fields.position + entries.length = state.array.entries.length ∧ NativeSetKeySuffix heap dummy objectValue table fields.position entries ∧
      fields.lengthHint = (pythonSetKeys (entries.map sourceSetProbeSlot)).length) :
    ∃ key failed after result events inspected, NativeSetIteratorNextRun allocations heap iterator fields dummy objectValue table state key failed after result events inspected ∧
      NativeSetIteratorWords after iterator result := by
  have reads := nativeSetIteratorWords_read allocations heap iterator fields owned represented
  have objectValid := nativeWordOwns_valid allocations ready.allocationsValid _ ready.storage.1
  have attached : fields.setPointer ≠ 0 := Nat.ne_of_gt objectValid.1
  have usedRead := nativeSetStoredWords_read_used allocations heap dummy objectValue fields.setPointer table state ready.represented ready.storage
  by_cases same : fields.used = state.metadata.used
  · have guard : NativeSetIteratorGuardRun allocations heap iterator fields state.metadata.used .proceed heap fields _ :=
      .proceed attached same reads.1 reads.2.1 usedRead
    obtain ⟨entries, ending, suffix, lengthMatch⟩ := protocol same
    obtain ⟨pointer, after, result, advanceEvents, advance, value, finalFields⟩ := nativeSetIteratorAdvanceRun_exists allocations ready.allocationsValid heap ready.heapValid iterator fields owned represented
      dummy dummyPositive objectValue table state.array.entries.length ready.storage.2.1 separate entries ending suffix lengthMatch
    have loads : NativeOwnedMemoryRun allocations (nativeSetIteratorScanLoadEvents iterator fields.setPointer table fields state) heap heap :=
      .next (.read reads.2.2.1) (.next (.read (nativeSetStoredWords_read_table allocations heap dummy objectValue fields.setPointer table state ready.represented ready.storage))
        (.next (.read (nativeSetStoredWords_read_mask allocations heap dummy objectValue fields.setPointer table state ready.represented ready.storage)) (.done _)))
    exact ⟨pointer.map objectValue, false, after, result, _, _, .normal guard loads advance, finalFields⟩
  · have guard : NativeSetIteratorGuardRun allocations heap iterator fields state.metadata.used .sizeChanged _ _ _ :=
      .changed attached same reads.1 reads.2.1 usedRead
    exact ⟨none, true, _, _, _, 0, .changed guard, nativeSetIteratorGuardRun_fields allocations heap iterator fields _ guard represented⟩

end LNF.Reducible
