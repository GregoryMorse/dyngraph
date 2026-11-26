module

public import LNF.Reducible.SourceNativeIntegerIteratorBankFrame

public section

/-! Actual iterator prefix writes stay inside its six-word object. The SAME
word execution produces a byte-library run and its complete current integer
bank from ordinary initial range separation, including all guard outcomes. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeMemoryWriteTargets_append (left right : List NativeOwnedMemoryEvent) :
    nativeMemoryWriteTargets (left ++ right) = nativeMemoryWriteTargets left ++ nativeMemoryWriteTargets right := List.filterMap_append

theorem nativeSetIteratorKeyTests_write_targets (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy table slots : Nat)
    {position : Nat} {pointer : Option Nat} {events : List NativeOwnedMemoryEvent} {inspected : Nat}
    (run : NativeSetIteratorKeyTests allocations heap dummy table slots position pointer events inspected) : nativeMemoryWriteTargets events = [] := by
  induction run with
  | exhausted | active => rfl
  | null read tail ih | dummy positive read tail ih => simpa only [nativeMemoryWriteTargets, List.filterMap_cons] using ih

theorem nativeSetIteratorGuardRun_write_targets (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (current : Nat) {outcome : NativeSetIteratorGuardOutcome} {after : NativeWordHeap}
    {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorGuardRun allocations heap iterator fields current outcome after result events) :
    ∀ target, target ∈ nativeMemoryWriteTargets events → target = nativeSetIteratorBuffer iterator := by
  cases run <;> simp [nativeMemoryWriteTargets, nativeSetIteratorGuardEvents, nativeWordPrimitiveWriteTarget]

theorem nativeSetIteratorAdvanceRun_write_targets (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy table slots : Nat) {pointer : Option Nat} {inspected : Nat} {after : NativeWordHeap}
    {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorAdvanceRun allocations heap iterator fields dummy table slots pointer inspected after result events) :
    ∀ target, target ∈ nativeMemoryWriteTargets events → target = nativeSetIteratorBuffer iterator := by
  cases run with
  | exhausted tests owned bounded | yielded tests terminal owned bounded positive lengthBound lengthRead keyRead =>
    have readonly := nativeSetIteratorKeyTests_write_targets allocations heap dummy table slots tests
    intro target member
    rw [nativeMemoryWriteTargets_append, readonly] at member
    simpa only [nativeMemoryWriteTargets, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, nativeWordPrimitiveWriteTarget,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false, or_self] using member

theorem nativeSetIteratorNextRun_write_footprint (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy : Nat) (objectValue : Nat → Int) (table : Nat) (state : SourceSetStoredState Int)
    {key : Option Int} {failed : Bool} {after : NativeWordHeap} {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent} {inspected : Nat}
    (run : NativeSetIteratorNextRun allocations heap iterator fields dummy objectValue table state key failed after result events inspected) :
    NativeMemoryWritesWithin events [nativeSetIteratorBuffer iterator] := by
  have targets : ∀ target, target ∈ nativeMemoryWriteTargets events → target = nativeSetIteratorBuffer iterator := by
    cases run with
    | detached guard | changed guard => exact nativeSetIteratorGuardRun_write_targets allocations heap iterator fields _ guard
    | normal guard loads advance =>
      have readonly : nativeMemoryWriteTargets (nativeSetIteratorScanLoadEvents iterator fields.setPointer table fields state) = [] := by
        simp [nativeMemoryWriteTargets, nativeSetIteratorScanLoadEvents]
      intro target member
      rw [nativeMemoryWriteTargets_append, nativeMemoryWriteTargets_append, readonly] at member
      simp only [List.nil_append, List.append_nil] at member
      rcases List.mem_append.mp member with first | last
      · exact nativeSetIteratorGuardRun_write_targets allocations heap iterator fields _ guard target first
      · exact nativeSetIteratorAdvanceRun_write_targets allocations heap iterator fields dummy table _ advance target last
  apply nativeMemoryWritesWithin_subviews (nativeOwnedMemoryRun_footprint allocations (nativeSetIteratorNextRun_memory allocations heap iterator fields dummy objectValue table state run))
  intro target member
  exact ⟨nativeSetIteratorBuffer iterator, List.mem_cons_self, by rw [targets target member]; exact nativeWordSubview_refl _⟩

theorem nativeSetIteratorNextRun_byte_bank (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (bank : NativeIntegerRegistryBank allocations heap p entries scratch longHashSymbol pool) (iterator : Nat)
    (geometry : NativeIntegerIteratorBankGeometry p pool iterator) (fields : NativeSetIteratorFields) (table : Nat) (state : SourceSetStoredState Int)
    {key : Option Int} {failed : Bool} {after : NativeWordHeap} {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent} {inspected : Nat}
    (run : NativeSetIteratorNextRun allocations (nativeAlignedByteWordHeap heap) iterator fields p.dummy (nativeLongDecodedValue heap) table state key failed after result events inspected) :
    ∃ afterHeap, nativeAlignedByteWordHeap afterHeap = after ∧
      NativeOwnedByteLibraryRun allocations (events.map nativeWordMemoryEventBytes) heap afterHeap ∧
      NativeByteHeapValid afterHeap ∧ NativeIntegerRegistryBank allocations afterHeap p entries scratch longHashSymbol pool ∧
      (∀ pointer, pool pointer → nativeLongDecodedValue afterHeap pointer = nativeLongDecodedValue heap pointer) ∧
      ∀ kept : NativeByteBuffer, NativeByteBuffersDisjoint ⟨iterator, 48⟩ kept →
        ∀ byte, kept.base ≤ byte → byte < kept.base + kept.bytes → afterHeap byte = heap byte := by
  have footprint := nativeSetIteratorNextRun_write_footprint allocations _ iterator fields p.dummy (nativeLongDecodedValue heap) table state run
  obtain ⟨afterHeap, matching, actual, frames⟩ := nativeOwnedMemoryRun_library_bytes_frames allocations valid
    (nativeSetIteratorNextRun_memory allocations _ iterator fields p.dummy (nativeLongDecodedValue heap) table state run) _ footprint heap rfl
  have frame (kept : NativeByteBuffer) (separate : NativeByteBuffersDisjoint ⟨iterator, 48⟩ kept) :
      ∀ byte, kept.base ≤ byte → byte < kept.base + kept.bytes → afterHeap byte = heap byte := by
    apply frames kept
    intro region member
    have same := List.eq_of_mem_singleton member; subst region
    exact separate
  have current := nativeIntegerRegistryBank_iterator_frame allocations heap afterHeap p entries scratch longHashSymbol pool bank iterator geometry frame
  exact ⟨afterHeap, matching, actual, nativeOwnedByteLibraryRun_valid allocations actual heapValid, current.1, current.2, frame⟩

end LNF.Reducible
