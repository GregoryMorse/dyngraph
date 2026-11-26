module

public import LNF.Reducible.SourceNativeGCCountWordFrame
public import LNF.NativeGCDeleteByte

public section

/-! SAME selected iterator destructor reaches GC_Del with its internally
derived current four-byte count and zero tracking link. Whole eight-word
lifetime release invalidates the borrowed iterator. Full row byte/library,
callback/thread binding and physical allocator implementation remain open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]
variable {dummy : Nat} {objectValue : Nat → V} {scratch : Nat} {hash : V → Int}
variable {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {object table count type destructor tstate interpGCOffset base : Nat}
variable {state : SourceSetStoredState V} {source : V} {identity iterator slots : Nat} {fields : NativeSetIteratorFields} {failed : Bool}
variable {malloc : V → NativeSetReceiverState V → Nat → Option Nat} {gcMalloc : NativeSetRegistry V → Nat → Option Nat}
variable {addresses : NativeGCControlAddresses} {values : NativeGCControlValues} {events : List (SourceGraphSetEvent V)}
variable {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {creationEvents : List NativeByteMemoryEvent}

theorem nativeGraphGCIteratorRowRun_gc_delete_exists
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (descriptor : NativeGCIteratorDeallocatorFields scratch registry type destructor initial.head initial.last)
    (view : NativeGCCountWordView scratch registry initial.heap addresses base)
    (headSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.head) ⟨base, 1⟩)
    (lastSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.last) ⟨base, 1⟩)
    (dummyPositive : 0 < dummy) (reference : graph.refs true source = some object)
    (row : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some failed) slots reads costs creationEvents)
    {callerHeap finalHeap : NativeWordHeap} {callerEvents destructorEvents : List NativeOwnedMemoryEvent}
    (caller : NativeGCIteratorCallerHandoffRun after.allocations after.heap iterator object count type destructor failed callerHeap callerEvents)
    (body : NativeGCIteratorDestructorPrefixRun after.allocations callerHeap iterator object count failed finalHeap destructorEvents)
    (phaseHeap : NativeByteHeap) (valid : NativeByteHeapValid phaseHeap) (matching : finalHeap = nativeAlignedByteWordHeap phaseHeap) :
    ∃ gcBase finalAllocations finalByteHeap deleteEvents, iterator = nativeGCObjectAddress gcBase ∧
      NativeGCDeleteUntrackedRun after.allocations phaseHeap gcBase 6 addresses.count (values.count + 1) finalAllocations finalByteHeap deleteEvents := by
  have countCover := nativeGraphGCIteratorRowRun_destructor_count_cover initial view headSeparate lastSeparate dummyPositive reference row caller body phaseHeap valid matching
  have bodyPost := nativeGraphGCIteratorRowRun_destructor_prefix_post initial descriptor dummyPositive reference row caller body
  obtain ⟨gcBase, sameIterator, live, zero⟩ := bodyPost.2.2.2
  have current := nativeGraphGCIteratorRowRun_completed_post initial dummyPositive reference row
  have prefixOwned := nativeWordOwns_subview after.allocations _ _ (show NativeWordOwns after.allocations (nativeGCAllocationBuffer gcBase 6) from ⟨_, live, nativeWordSubview_refl _⟩)
    (nativeGCPrefixBuffer_allocation_subview gcBase 6)
  have prefixRead : NativeOwnedWordRead after.allocations (nativeAlignedByteWordHeap phaseHeap) (nativeGCPrefixBuffer gcBase) 0 0 :=
    ⟨prefixOwned, by change 0 < 2; decide, by rw [← matching]; exact zero⟩
  have byteRead := nativeOwnedWordRead_byte after.allocations current.2.2.allocationsValid phaseHeap _ 0 0 prefixRead
  obtain ⟨finalAllocations, finalByteHeap, deleteEvents, actual⟩ := nativeGCDeleteUntrackedRun_exists after.allocations phaseHeap gcBase 6 addresses.count (values.count + 1)
    byteRead countCover.1 initial.generationBound live
  exact ⟨gcBase, finalAllocations, finalByteHeap, deleteEvents, sameIterator, actual⟩

theorem nativeGraphGCIteratorRowRun_gc_delete_post
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (descriptor : NativeGCIteratorDeallocatorFields scratch registry type destructor initial.head initial.last)
    (view : NativeGCCountWordView scratch registry initial.heap addresses base)
    (headSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.head) ⟨base, 1⟩)
    (lastSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.last) ⟨base, 1⟩)
    (dummyPositive : 0 < dummy) (reference : graph.refs true source = some object)
    (row : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some failed) slots reads costs creationEvents)
    {callerHeap finalHeap : NativeWordHeap} {callerEvents destructorEvents : List NativeOwnedMemoryEvent}
    (caller : NativeGCIteratorCallerHandoffRun after.allocations after.heap iterator object count type destructor failed callerHeap callerEvents)
    (body : NativeGCIteratorDestructorPrefixRun after.allocations callerHeap iterator object count failed finalHeap destructorEvents)
    (phaseHeap : NativeByteHeap) (valid : NativeByteHeapValid phaseHeap) (matching : finalHeap = nativeAlignedByteWordHeap phaseHeap)
    {gcBase : Nat} {finalAllocations : List NativeWordBuffer} {finalByteHeap : NativeByteHeap} {deleteEvents : List NativeByteMemoryEvent}
    (sameIterator : iterator = nativeGCObjectAddress gcBase)
    (delete : NativeGCDeleteUntrackedRun after.allocations phaseHeap gcBase 6 addresses.count (values.count + 1) finalAllocations finalByteHeap deleteEvents) :
    nativeByteLoadLE finalByteHeap addresses.count 4 = some values.count ∧ nativeAlignedByteWordHeap finalByteHeap object = some count ∧
      finalAllocations = nativeWordRetireAllocations after.allocations (nativeGCAllocationBuffer gcBase 6) ∧
      ¬ NativeWordOwns finalAllocations (nativeSetIteratorBuffer iterator) ∧ deleteEvents.length = 4 := by
  have countCover := nativeGraphGCIteratorRowRun_destructor_count_cover initial view headSeparate lastSeparate dummyPositive reference row caller body phaseHeap valid matching
  obtain ⟨otherBase, otherIterator, wholeSeparate⟩ := countCover.2
  have sameBase : otherBase = gcBase := by unfold nativeGCObjectAddress at sameIterator otherIterator; omega
  subst otherBase
  have wholeRange := wholeSeparate
  change gcBase + 64 ≤ base ∨ base + 8 ≤ gcBase at wholeRange
  have countSeparate : NativeByteBuffersDisjoint ⟨gcBase, 8 * (2 + 6)⟩ ⟨addresses.count, 4⟩ := by
    have lower := view.lower
    have upper := view.upper
    change gcBase + 64 ≤ addresses.count ∨ addresses.count + 4 ≤ gcBase
    omega
  have counter := nativeGCDeleteUntrackedRun_count after.allocations phaseHeap gcBase 6 addresses.count (values.count + 1) delete countSeparate
  have completed := nativeGraphGCIteratorRowRun_completed_post initial dummyPositive reference row
  have invalid := nativeGCDeleteUntrackedRun_invalid after.allocations phaseHeap gcBase 6 addresses.count (values.count + 1) delete completed.2.2.allocationsValid (by decide)
  have length := (nativeGCDeleteUntrackedRun_project after.allocations phaseHeap gcBase 6 addresses.count (values.count + 1) delete).choose_spec.2.2.2
  have bodyPost := nativeGraphGCIteratorRowRun_destructor_prefix_post initial descriptor dummyPositive reference row caller body
  obtain ⟨createdHeap, word, createdValid, oldCount, oldWord, coverRead, protectedCover, createdBase, createdIterator, createdSeparate⟩ :=
    nativeGraphGCIteratorRowRun_count_cover initial view headSeparate lastSeparate row
  have coverObject := (protectedCover object table state completed.1.present).1
  change object + 200 ≤ base ∨ base + 8 ≤ object at coverObject
  have countObjectSeparate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨object, 8 * 25⟩ := by
    have lower := view.lower
    have upper := view.upper
    change addresses.count + 4 ≤ object ∨ object + 200 ≤ addresses.count
    omega
  have post := nativeGraphGCIteratorRowRun_post initial dummyPositive reference row
  obtain ⟨liveBase, liveIterator, live, owned, protectedGC, header, held, tracked, positive⟩ := post.2.2.2 iterator rfl
  have sameLive : liveBase = gcBase := by unfold nativeGCObjectAddress at sameIterator liveIterator; omega
  subst liveBase
  have gcValid := completed.2.2.allocationsValid.1 (nativeGCAllocationBuffer gcBase 6) live
  have aligned : gcBase % 8 = 0 := gcValid.2.1
  have objectFrame := nativeGCDeleteUntrackedRun_view_frame after.allocations phaseHeap gcBase 6 addresses.count (values.count + 1) delete
    (nativeSetObjectBuffer object) (protectedGC object table state completed.1.present).1.symm countObjectSeparate aligned object
    (nativeWordAddress_member _ 0 (by change 0 < 25; decide))
  refine ⟨by simpa using counter, objectFrame.trans (by rw [← matching]; exact bodyPost.1), invalid.1, ?_, ?_⟩
  · rw [sameIterator]
    exact invalid.2
  · simpa using length

theorem nativeGraphGCIteratorRowRun_scalar_teardown_exists
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (descriptor : NativeGCIteratorDeallocatorFields scratch registry type destructor initial.head initial.last)
    (view : NativeGCCountWordView scratch registry initial.heap addresses base)
    (headSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.head) ⟨base, 1⟩)
    (lastSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer initial.last) ⟨base, 1⟩)
    (dummyPositive : 0 < dummy) (reference : graph.refs true source = some object)
    (row : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some failed) slots reads costs creationEvents)
    {callerHeap finalHeap : NativeWordHeap} {callerEvents destructorEvents : List NativeOwnedMemoryEvent}
    (caller : NativeGCIteratorCallerHandoffRun after.allocations after.heap iterator object count type destructor failed callerHeap callerEvents)
    (body : NativeGCIteratorDestructorPrefixRun after.allocations callerHeap iterator object count failed finalHeap destructorEvents)
    (phaseHeap : NativeByteHeap) (valid : NativeByteHeapValid phaseHeap) (matching : after.heap = nativeAlignedByteWordHeap phaseHeap) :
    ∃ gcBase afterCount finalAllocations finalByteHeap scalarEvents,
      iterator = nativeGCObjectAddress gcBase ∧ NativeOwnedByteRun after.allocations scalarEvents phaseHeap afterCount ∧
      NativeByteReleaseStep after.allocations afterCount (nativeGCAllocationBuffer gcBase 6) finalAllocations finalByteHeap ∧
      scalarEvents.length = 20 ∧ nativeByteLoadLE finalByteHeap addresses.count 4 = some values.count ∧
      nativeAlignedByteWordHeap finalByteHeap object = some count ∧ ¬ NativeWordOwns finalAllocations (nativeSetIteratorBuffer iterator) := by
  obtain ⟨bodyHeap, bodyMatching, actualBody, length⟩ := nativeGraphGCIteratorRowRun_caller_destructor_scalar_prefix initial descriptor dummyPositive reference row caller body phaseHeap matching
  have bodyValid := nativeOwnedByteRun_valid after.allocations actualBody valid
  obtain ⟨gcBase, finalAllocations, finalByteHeap, deleteEvents, sameIterator, delete⟩ := nativeGraphGCIteratorRowRun_gc_delete_exists
    initial descriptor view headSeparate lastSeparate dummyPositive reference row caller body bodyHeap bodyValid bodyMatching.symm
  have result := nativeGraphGCIteratorRowRun_gc_delete_post initial descriptor view headSeparate lastSeparate dummyPositive reference row caller body bodyHeap bodyValid bodyMatching.symm sameIterator delete
  obtain ⟨afterCount, actualDelete, release, counter, deleteLength⟩ := nativeGCDeleteUntrackedRun_project after.allocations bodyHeap gcBase 6 addresses.count (values.count + 1) delete
  exact ⟨gcBase, afterCount, finalAllocations, finalByteHeap, nativeScalarWordTraceBytes (callerEvents ++ destructorEvents) ++ deleteEvents,
    sameIterator, nativeOwnedByteRun_append after.allocations actualBody actualDelete, release,
    by simp only [List.length_append]; omega, result.1, result.2.1, result.2.2.2.1⟩

end LNF.Reducible
