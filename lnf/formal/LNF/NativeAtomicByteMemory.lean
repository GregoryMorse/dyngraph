module

public import LNF.NativeByteLibraryLifetime

public section

/-! Relaxed atomic address-load interface retained as its own event. An
initialized coherent eight-byte snapshot determines its value; it is never
implemented or erased as eight sequential scalar byte loads. This is a
primitive atomic boundary under stable borrowed ownership, not a compiler,
C atomic-backend, GIL, concurrency or machine implementation certificate. -/

set_option autoImplicit false
namespace LNF

inductive NativeAtomicByteEvent where
  | lifetime (event : NativeByteLibraryLifetimeEvent)
  | loadRelaxed (address value : Nat)

inductive NativeAtomicByteStep : List NativeWordBuffer → NativeByteHeap → NativeAtomicByteEvent → List NativeWordBuffer → NativeByteHeap → Prop where
  | lifetime {allocations afterAllocations : List NativeWordBuffer} {heap after : NativeByteHeap} {event : NativeByteLibraryLifetimeEvent} :
      NativeByteLibraryLifetimeStep allocations heap event afterAllocations after →
      NativeAtomicByteStep allocations heap (.lifetime event) afterAllocations after
  | loadRelaxed {allocations : List NativeWordBuffer} {heap : NativeByteHeap} {address value : Nat} :
      NativeOwnedByteRead allocations heap address 8 value → address % 8 = 0 →
      NativeAtomicByteStep allocations heap (.loadRelaxed address value) allocations heap

inductive NativeAtomicByteRun : List NativeWordBuffer → NativeByteHeap → List NativeAtomicByteEvent → List NativeWordBuffer → NativeByteHeap → Prop where
  | done (allocations : List NativeWordBuffer) (heap : NativeByteHeap) : NativeAtomicByteRun allocations heap [] allocations heap
  | next {allocations middleAllocations afterAllocations : List NativeWordBuffer} {heap middle after : NativeByteHeap}
      {event : NativeAtomicByteEvent} {events : List NativeAtomicByteEvent} :
      NativeAtomicByteStep allocations heap event middleAllocations middle →
      NativeAtomicByteRun middleAllocations middle events afterAllocations after →
      NativeAtomicByteRun allocations heap (event :: events) afterAllocations after

theorem nativeAtomicByteRun_append {allocations middleAllocations afterAllocations : List NativeWordBuffer}
    {heap middle after : NativeByteHeap} {first second : List NativeAtomicByteEvent}
    (left : NativeAtomicByteRun allocations heap first middleAllocations middle)
    (right : NativeAtomicByteRun middleAllocations middle second afterAllocations after) :
    NativeAtomicByteRun allocations heap (first ++ second) afterAllocations after := by
  induction left with
  | done => exact right
  | next step rest ih => exact .next step (ih right)

theorem nativeByteLibraryLifetimeRun_atomic {allocations afterAllocations : List NativeWordBuffer}
    {heap after : NativeByteHeap} {events : List NativeByteLibraryLifetimeEvent}
    (run : NativeByteLibraryLifetimeRun allocations heap events afterAllocations after) :
    NativeAtomicByteRun allocations heap (events.map NativeAtomicByteEvent.lifetime) afterAllocations after := by
  induction run with
  | done => exact .done _ _
  | next step rest ih => exact .next (.lifetime step) ih

@[expose] def nativeAtomicScalarEvent (event : NativeByteMemoryEvent) : NativeAtomicByteEvent := .lifetime (.memory (.scalar event))

theorem nativeOwnedByteRun_atomic (allocations : List NativeWordBuffer) {heap after : NativeByteHeap} {events : List NativeByteMemoryEvent}
    (run : NativeOwnedByteRun allocations events heap after) : NativeAtomicByteRun allocations heap (events.map nativeAtomicScalarEvent) allocations after := by
  induction run with
  | done => exact .done allocations _
  | next step rest ih => exact .next (.lifetime (.memory (.scalar step))) ih

theorem nativeAtomicByteStep_valid {allocations afterAllocations : List NativeWordBuffer} {heap after : NativeByteHeap} {event : NativeAtomicByteEvent}
    (step : NativeAtomicByteStep allocations heap event afterAllocations after)
    (valid : NativeWordAllocationsValid allocations) (heapValid : NativeByteHeapValid heap) :
    NativeWordAllocationsValid afterAllocations ∧ NativeByteHeapValid after := by
  cases step with
  | lifetime actual => exact nativeByteLibraryLifetimeStep_valid actual valid heapValid
  | loadRelaxed => exact ⟨valid, heapValid⟩

theorem nativeAtomicByteRun_valid {allocations afterAllocations : List NativeWordBuffer} {heap after : NativeByteHeap} {events : List NativeAtomicByteEvent}
    (run : NativeAtomicByteRun allocations heap events afterAllocations after)
    (valid : NativeWordAllocationsValid allocations) (heapValid : NativeByteHeapValid heap) :
    NativeWordAllocationsValid afterAllocations ∧ NativeByteHeapValid after := by
  induction run with
  | done => exact ⟨valid, heapValid⟩
  | next step rest ih =>
    have middle := nativeAtomicByteStep_valid step valid heapValid
    exact ih middle.1 middle.2

theorem nativeAtomicByteStep_relaxed_value (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (heapValid : NativeByteHeapValid heap) (address value : Nat) {afterAllocations : List NativeWordBuffer} {after : NativeByteHeap}
    (step : NativeAtomicByteStep allocations heap (.loadRelaxed address value) afterAllocations after) :
    afterAllocations = allocations ∧ after = heap ∧ nativeByteLoadLE heap address 8 = some value ∧ value < 2 ^ 64 := by
  cases step with
  | loadRelaxed read aligned => exact ⟨rfl, rfl, read.observed, nativeByteLoadLE_bound heap heapValid address 8 value read.observed⟩

end LNF
