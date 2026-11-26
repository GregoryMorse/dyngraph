module

public import LNF.NativeGCUntrack
public import LNF.NativeScalarByteRefinement

public section

/-! Actual scalar bytes for public untrack, and the bounded aligned prev
pointer mask. No GC list invariant, callback or physical free is substituted. -/

set_option autoImplicit false
namespace LNF

theorem nativeGCPreviousAddress_aligned (previous : Nat) (bounded : previous < 2 ^ 64) (aligned : previous % 4 = 0) :
    nativeGCPreviousAddress previous = previous := by
  have low : (previous &&& (2 ^ 64 - 4)) % 4 = 0 := by
    change (previous &&& (2 ^ 64 - 4)) % 2 ^ 2 = 0
    rw [Nat.and_mod_two_pow]
    simp only [show previous % 2 ^ 2 = 0 from aligned, Nat.zero_and]
  have high : (previous &&& (2 ^ 64 - 4)) / 4 = previous / 4 := by
    change (previous &&& (2 ^ 64 - 4)) / 2 ^ 2 = previous / 2 ^ 2
    rw [Nat.and_div_two_pow]
    change previous / 4 &&& (2 ^ 62 - 1) = previous / 4
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)
  unfold nativeGCPreviousAddress
  omega

theorem nativeGCUntrackRun_scalar (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (gcBase : Nat)
    {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent} (run : NativeGCUntrackRun allocations heap gcBase after events) :
    NativeScalarWordTrace events := by
  cases run <;> simp [NativeScalarWordTrace, nativeGCUntrackEvents, nativeScalarWordEventByte]

theorem nativeGCUntrackRun_tracked_length (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (gcBase next : Nat)
    {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent} (run : NativeGCUntrackRun allocations heap gcBase after events)
    (observed : heap gcBase = some next) (positive : 0 < next) : events.length = 9 := by
  cases run with
  | untracked read => have same := Option.some.inj (read.observed.symm.trans observed); omega
  | tracked => rfl

theorem nativeGCUntrackRun_byte (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (gcBase : Nat) {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (run : NativeGCUntrackRun allocations (nativeAlignedByteWordHeap heap) gcBase after events) :
    ∃ afterHeap, nativeAlignedByteWordHeap afterHeap = after ∧ NativeOwnedByteRun allocations (nativeScalarWordTraceBytes events) heap afterHeap ∧
      ((nativeScalarWordTraceBytes events).length = 1 ∨ (nativeScalarWordTraceBytes events).length = 9) := by
  have memory := nativeGCUntrackRun_memory allocations _ gcBase run
  have scalar := nativeGCUntrackRun_scalar allocations _ gcBase run
  obtain ⟨afterHeap, matching, actual⟩ := nativeOwnedScalarMemoryRun_byte allocations valid memory.1 scalar heap rfl
  exact ⟨afterHeap, matching, actual, by rw [nativeScalarWordTraceBytes_length events scalar]; exact memory.2⟩

end LNF
