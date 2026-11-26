module

public import LNF.Reducible.SourceNativeGCIteratorExhaustion

public section

/-! Actual zero-DECREF/type/destructor LOAD prefix has scalar byte realization.
Four current expressions precede callback invocation. This prefix does not
replace that invocation, certify its effects or retire any allocation. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeObjectDeallocatorLoadRun_scalar (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object type destructor : Nat)
    {events : List NativeOwnedMemoryEvent} (run : NativeObjectDeallocatorLoadRun allocations heap object type destructor events) : NativeScalarWordTrace events := by
  cases run
  simp [NativeScalarWordTrace, nativeScalarWordEventByte]

theorem nativeReferenceDeallocatorHandoffRun_scalar (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object type destructor : Nat)
    {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent} (run : NativeReferenceDeallocatorHandoffRun allocations heap object type destructor after events) : NativeScalarWordTrace events := by
  cases run with
  | handoff reference loads => exact nativeScalarWordTrace_append _ _ (nativeReferenceCountRun_scalar allocations heap object reference) (nativeObjectDeallocatorLoadRun_scalar allocations _ object type destructor loads)

theorem nativeReferenceDeallocatorHandoffRun_outside (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object type destructor : Nat)
    {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent} (run : NativeReferenceDeallocatorHandoffRun allocations heap object type destructor after events)
    (address : Nat) (different : address ≠ object) : after address = heap address := by
  cases run with
  | handoff reference loads => exact nativeReferenceCountRun_outside allocations heap object reference address different

theorem nativeReferenceDeallocatorHandoffRun_byte (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (object type destructor : Nat) {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (run : NativeReferenceDeallocatorHandoffRun allocations (nativeAlignedByteWordHeap heap) object type destructor after events) :
    ∃ afterHeap, nativeAlignedByteWordHeap afterHeap = after ∧ NativeOwnedByteRun allocations (nativeScalarWordTraceBytes events) heap afterHeap ∧
      (nativeScalarWordTraceBytes events).length = 4 := by
  have result := nativeReferenceDeallocatorHandoffRun_result allocations _ object type destructor run
  have scalar := nativeReferenceDeallocatorHandoffRun_scalar allocations _ object type destructor run
  obtain ⟨afterHeap, matching, actual⟩ := nativeOwnedScalarMemoryRun_byte allocations valid result.2.1 scalar heap rfl
  exact ⟨afterHeap, matching, actual, (nativeScalarWordTraceBytes_length events scalar).trans result.2.2⟩

end LNF.Reducible
