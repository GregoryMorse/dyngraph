module

public import LNF.NativeGCTrack
public import LNF.NativeScalarByteRefinement

public section

/-! Actual byte realization of the literal six-expression GC tracking body.
Every intermediate heap refines the existing word trace; no bulk library or
collector implementation is substituted. Context selection is separate. -/

set_option autoImplicit false
namespace LNF

theorem nativeGCTrackRun_scalar (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (gcBase head : Nat)
    {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent} (run : NativeGCTrackRun allocations heap gcBase head after events) :
    NativeScalarWordTrace events := by
  cases run
  simp [NativeScalarWordTrace, nativeGCTrackEvents, nativeScalarWordEventByte]

theorem nativeGCTrackRun_byte (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (gcBase head : Nat) {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (run : NativeGCTrackRun allocations (nativeAlignedByteWordHeap heap) gcBase head after events) :
    ∃ afterHeap, nativeAlignedByteWordHeap afterHeap = after ∧
      NativeOwnedByteRun allocations (nativeScalarWordTraceBytes events) heap afterHeap ∧ (nativeScalarWordTraceBytes events).length = 6 := by
  have memory := nativeGCTrackRun_memory allocations _ gcBase head run
  have scalar := nativeGCTrackRun_scalar allocations _ gcBase head run
  obtain ⟨afterHeap, matching, actual⟩ := nativeOwnedScalarMemoryRun_byte allocations valid memory.1 scalar heap rfl
  exact ⟨afterHeap, matching, actual, (nativeScalarWordTraceBytes_length events scalar).trans memory.2⟩

end LNF
