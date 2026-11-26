module

public import LNF.NativeByteLibraryRefinement

public section

/-! Ordered byte-library payloads with CHANGING live allocation lists.
Allocation/release use whole owners; failed allocation is an explicit boundary
response before error construction. This preserves the existing primitive
allocator/library interface, without supplying native callback/error effects. -/

set_option autoImplicit false
namespace LNF

inductive NativeByteLibraryLifetimeEvent where
  | memory (event : NativeByteLibraryMemoryEvent)
  | allocate (owner : NativeWordBuffer)
  | release (owner : NativeWordBuffer)
  | allocationFailure (requestedBytes : Nat)

inductive NativeByteLibraryLifetimeStep : List NativeWordBuffer → NativeByteHeap → NativeByteLibraryLifetimeEvent → List NativeWordBuffer → NativeByteHeap → Prop where
  | memory {allocations : List NativeWordBuffer} {heap after : NativeByteHeap} {event : NativeByteLibraryMemoryEvent} :
      NativeOwnedByteLibraryStep allocations event heap after → NativeByteLibraryLifetimeStep allocations heap (.memory event) allocations after
  | allocate {allocations afterAllocations : List NativeWordBuffer} {heap after : NativeByteHeap} {owner : NativeWordBuffer} :
      NativeByteAllocateStep allocations heap owner afterAllocations after → NativeByteLibraryLifetimeStep allocations heap (.allocate owner) afterAllocations after
  | release {allocations afterAllocations : List NativeWordBuffer} {heap after : NativeByteHeap} {owner : NativeWordBuffer} :
      NativeByteReleaseStep allocations heap owner afterAllocations after → NativeByteLibraryLifetimeStep allocations heap (.release owner) afterAllocations after
  | allocationFailure (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (requestedBytes : Nat) :
      NativeByteLibraryLifetimeStep allocations heap (.allocationFailure requestedBytes) allocations heap

inductive NativeByteLibraryLifetimeRun : List NativeWordBuffer → NativeByteHeap → List NativeByteLibraryLifetimeEvent → List NativeWordBuffer → NativeByteHeap → Prop where
  | done (allocations : List NativeWordBuffer) (heap : NativeByteHeap) : NativeByteLibraryLifetimeRun allocations heap [] allocations heap
  | next {allocations middleAllocations afterAllocations : List NativeWordBuffer} {heap middle after : NativeByteHeap}
      {event : NativeByteLibraryLifetimeEvent} {events : List NativeByteLibraryLifetimeEvent} :
      NativeByteLibraryLifetimeStep allocations heap event middleAllocations middle →
      NativeByteLibraryLifetimeRun middleAllocations middle events afterAllocations after →
      NativeByteLibraryLifetimeRun allocations heap (event :: events) afterAllocations after

theorem nativeByteLibraryLifetimeRun_append
    {allocations middleAllocations afterAllocations : List NativeWordBuffer} {heap middle after : NativeByteHeap}
    {first second : List NativeByteLibraryLifetimeEvent}
    (left : NativeByteLibraryLifetimeRun allocations heap first middleAllocations middle)
    (right : NativeByteLibraryLifetimeRun middleAllocations middle second afterAllocations after) :
    NativeByteLibraryLifetimeRun allocations heap (first ++ second) afterAllocations after := by
  induction left with
  | done => exact right
  | next step rest ih => exact .next step (ih right)

theorem nativeByteLibraryLifetimeStep_valid
    {allocations afterAllocations : List NativeWordBuffer} {heap after : NativeByteHeap} {event : NativeByteLibraryLifetimeEvent}
    (step : NativeByteLibraryLifetimeStep allocations heap event afterAllocations after)
    (valid : NativeWordAllocationsValid allocations) (heapValid : NativeByteHeapValid heap) :
    NativeWordAllocationsValid afterAllocations ∧ NativeByteHeapValid after := by
  cases step with
  | memory actual => exact ⟨valid, nativeOwnedByteLibraryStep_valid allocations actual heapValid⟩
  | allocate actual => exact nativeByteAllocateStep_valid actual valid heapValid
  | release actual =>
    cases actual
    exact ⟨nativeWordRetireAllocations_valid allocations valid _, nativeByteInvalidateHeap_valid heap heapValid _⟩
  | allocationFailure => exact ⟨valid, heapValid⟩

theorem nativeByteLibraryLifetimeRun_valid
    {allocations afterAllocations : List NativeWordBuffer} {heap after : NativeByteHeap} {events : List NativeByteLibraryLifetimeEvent}
    (run : NativeByteLibraryLifetimeRun allocations heap events afterAllocations after)
    (valid : NativeWordAllocationsValid allocations) (heapValid : NativeByteHeapValid heap) :
    NativeWordAllocationsValid afterAllocations ∧ NativeByteHeapValid after := by
  induction run with
  | done => exact ⟨valid, heapValid⟩
  | next step rest ih =>
    have middle := nativeByteLibraryLifetimeStep_valid step valid heapValid
    exact ih middle.1 middle.2

theorem nativeOwnedByteLibraryRun_lifetime (allocations : List NativeWordBuffer)
    {events : List NativeByteLibraryMemoryEvent} {heap after : NativeByteHeap} (run : NativeOwnedByteLibraryRun allocations events heap after) :
    NativeByteLibraryLifetimeRun allocations heap (events.map NativeByteLibraryLifetimeEvent.memory) allocations after := by
  induction run with
  | done => exact .done allocations _
  | next step rest ih => exact .next (.memory step) ih

theorem nativeOwnedByteRun_library_lifetime (allocations : List NativeWordBuffer)
    {events : List NativeByteMemoryEvent} {heap after : NativeByteHeap} (run : NativeOwnedByteRun allocations events heap after) :
    NativeByteLibraryLifetimeRun allocations heap (events.map (fun event => NativeByteLibraryLifetimeEvent.memory (.scalar event))) allocations after := by
  induction run with
  | done => exact .done allocations _
  | next step rest ih => exact .next (.memory (.scalar step)) ih

theorem nativeOwnedMemoryRun_library_lifetime (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    {events : List NativeOwnedMemoryEvent} {wordHeap after : NativeWordHeap} (run : NativeOwnedMemoryRun allocations events wordHeap after)
    (heap : NativeByteHeap) (matching : wordHeap = nativeAlignedByteWordHeap heap) :
    ∃ afterHeap, nativeAlignedByteWordHeap afterHeap = after ∧
      NativeByteLibraryLifetimeRun allocations heap (events.map (fun event => NativeByteLibraryLifetimeEvent.memory (nativeWordMemoryEventBytes event))) allocations afterHeap := by
  obtain ⟨afterHeap, afterMatching, actual⟩ := nativeOwnedMemoryRun_library_bytes allocations valid run heap matching
  exact ⟨afterHeap, afterMatching, by simpa only [List.map_map, Function.comp_def] using nativeOwnedByteLibraryRun_lifetime allocations actual⟩

theorem nativeWordAllocateStep_byte
    {allocations afterAllocations : List NativeWordBuffer} {wordHeap after : NativeWordHeap} {owner : NativeWordBuffer}
    (step : NativeWordAllocateStep allocations wordHeap owner afterAllocations after)
    (heap : NativeByteHeap) (matching : wordHeap = nativeAlignedByteWordHeap heap) :
    ∃ afterHeap, nativeAlignedByteWordHeap afterHeap = after ∧ NativeByteAllocateStep allocations heap owner afterAllocations afterHeap := by
  cases step with
  | allocate valid separate =>
    exact ⟨nativeByteInvalidateHeap heap owner, by
      rw [nativeByteInvalidateHeap_projection heap owner valid.2.1, ← matching]
      rfl, .allocate allocations heap owner valid separate⟩

theorem nativeWordReleaseStep_byte
    {allocations afterAllocations : List NativeWordBuffer} {wordHeap after : NativeWordHeap} {owner : NativeWordBuffer}
    (valid : NativeWordAllocationsValid allocations)
    (step : NativeWordReleaseStep allocations wordHeap owner afterAllocations after)
    (heap : NativeByteHeap) (matching : wordHeap = nativeAlignedByteWordHeap heap) :
    ∃ afterHeap, nativeAlignedByteWordHeap afterHeap = after ∧ NativeByteReleaseStep allocations heap owner afterAllocations afterHeap := by
  cases step with
  | release live =>
    exact ⟨nativeByteInvalidateHeap heap owner, by rw [nativeByteInvalidateHeap_projection heap owner (valid.1 owner live).2.1, ← matching], .release allocations heap owner live⟩

end LNF
