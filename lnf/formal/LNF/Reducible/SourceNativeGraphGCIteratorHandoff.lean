module

public import LNF.Reducible.SourceNativeGCIteratorViewFrame
import LNF.Reducible.SourceNativeDeallocatorBytePrefix

public section

/-! SAME GC-created row reaches caller zero-DECREF and actual ob_type /
tp_dealloc loads. Normal exhaustion releases the set first; an early method
failure leaves its held reference attached until the later destructor. Type
fields are ordinary INITIAL inputs and survive the actual creation/row.
This prefix ends before invocation, untrack, XDECREF, GC_Del or free. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

structure NativeGCIteratorDeallocatorFields (scratch : Nat) (registry : NativeSetRegistry V) (type destructor head last : Nat) : Prop where
  observed : registry.heap (type + 48) = some destructor
  protectedView : NativeSetRegistryViewProtected scratch registry (nativeTypePrefixBuffer type)
  headSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer head) (nativeTypePrefixBuffer type)
  lastSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer last) (nativeTypePrefixBuffer type)

inductive NativeGCIteratorCallerHandoffRun (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator object count type destructor : Nat) :
    Bool → NativeWordHeap → List NativeOwnedMemoryEvent → Prop where
  | normal {middle after : NativeWordHeap} {exitEvents handoffEvents : List NativeOwnedMemoryEvent} :
      NativeGCIteratorNormalExhaustionRun allocations heap iterator object count middle exitEvents →
      NativeReferenceDeallocatorHandoffRun allocations middle iterator type destructor after handoffEvents →
      NativeGCIteratorCallerHandoffRun allocations heap iterator object count type destructor false after (exitEvents ++ handoffEvents)
  | early {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent} :
      NativeReferenceDeallocatorHandoffRun allocations heap iterator type destructor after events →
      NativeGCIteratorCallerHandoffRun allocations heap iterator object count type destructor true after events

variable {dummy : Nat} {objectValue : Nat → V} {scratch : Nat} {hash : V → Int}
variable {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {object table count type destructor tstate interpGCOffset : Nat}
variable {state : SourceSetStoredState V} {source : V} {identity iterator slots : Nat} {fields : NativeSetIteratorFields} {failed : Bool}
variable {malloc : V → NativeSetReceiverState V → Nat → Option Nat} {gcMalloc : NativeSetRegistry V → Nat → Option Nat}
variable {addresses : NativeGCControlAddresses} {values : NativeGCControlValues} {events : List (SourceGraphSetEvent V)}
variable {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {creationEvents : List NativeByteMemoryEvent}

theorem nativeGraphGCIteratorRowRun_deallocator_fields
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (descriptor : NativeGCIteratorDeallocatorFields scratch registry type destructor initial.head initial.last)
    (row : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some failed) slots reads costs creationEvents) :
    NativeWordOwns after.allocations (nativeTypePrefixBuffer type) ∧ after.heap (type + 48) = some destructor ∧
      NativeWordBuffersDisjoint (nativeObjectHeaderBuffer iterator) (nativeTypePrefixBuffer type) ∧
      NativeSetRegistryViewProtected scratch after (nativeTypePrefixBuffer type) := by
  have frame := nativeGraphGCIteratorRowRun_view_frame initial (nativeTypePrefixBuffer type) initial.typeOwned (by change 0 < 22; decide)
    descriptor.protectedView initial.countTypeSeparate descriptor.headSeparate descriptor.lastSeparate row
  have headerSubview : NativeWordSubview (nativeObjectHeaderBuffer iterator) (nativeSetIteratorBuffer iterator) := ⟨0, rfl, by change 0 + 2 ≤ 6; decide⟩
  exact ⟨frame.1, (frame.2.2.2 _ (nativeWordAddress_member _ 6 (by change 6 < 22; decide))).trans descriptor.observed,
    nativeWordSubview_disjoint _ _ _ _ headerSubview (nativeWordSubview_refl _) frame.2.2.1, frame.2.1⟩

theorem nativeGraphGCIteratorRowRun_caller_handoff_exists
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (descriptor : NativeGCIteratorDeallocatorFields scratch registry type destructor initial.head initial.last)
    (dummyPositive : 0 < dummy) (reference : graph.refs true source = some object)
    (row : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some failed) slots reads costs creationEvents) :
    ∃ finalHeap callerEvents, NativeGCIteratorCallerHandoffRun after.allocations after.heap iterator object count type destructor failed finalHeap callerEvents := by
  have descriptorNow := nativeGraphGCIteratorRowRun_deallocator_fields initial descriptor row
  have post := nativeGraphGCIteratorRowRun_post initial dummyPositive reference row
  obtain ⟨gcBase, sameIterator, live, owned, protectedGC, header, held, tracked, headPositive⟩ := post.2.2.2 iterator rfl
  have headerSubview : NativeWordSubview (nativeObjectHeaderBuffer iterator) (nativeSetIteratorBuffer iterator) := ⟨0, rfl, by change 0 + 2 ≤ 6; decide⟩
  have headerOwned := nativeWordOwns_subview after.allocations _ _ owned headerSubview
  cases failed with
  | true =>
    obtain ⟨finalHeap, callerEvents, actual⟩ := nativeReferenceDeallocatorHandoffRun_exists after.allocations after.heap iterator type destructor
      headerOwned header descriptorNow.1 descriptorNow.2.1 descriptorNow.2.2.1
    exact ⟨finalHeap, callerEvents, .early actual⟩
  | false =>
    obtain ⟨middle, exitEvents, actualExit⟩ := nativeGraphGCIteratorRowRun_normal_exhaustion_exists initial dummyPositive reference row
    have middlePost := nativeGraphGCIteratorRowRun_normal_exhaustion_post initial dummyPositive reference row actualExit
    have present := (nativeGraphGCIteratorRowRun_completed_post initial dummyPositive reference row).1.present
    have referenceSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeReferenceCountBuffer_set_subview object) (nativeWordSubview_refl _)
      (descriptorNow.2.2.2 object table state present).1
    have observed : middle (type + 48) = some destructor := by
      cases actualExit with
      | finish detached referenceRun => exact (nativeReferenceCountRun_frame _ _ object referenceRun _ referenceSeparate _
          (nativeWordAddress_member _ 6 (by change 6 < 22; decide))).trans descriptorNow.2.1
    obtain ⟨finalHeap, callerEvents, actual⟩ := nativeReferenceDeallocatorHandoffRun_exists after.allocations middle iterator type destructor
      headerOwned middlePost.2.2.1 descriptorNow.1 observed descriptorNow.2.2.1
    exact ⟨finalHeap, exitEvents ++ callerEvents, .normal actualExit actual⟩

theorem nativeGCIteratorCallerHandoffRun_memory (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator object count type destructor : Nat)
    {failed : Bool} {afterHeap : NativeWordHeap} {callerEvents : List NativeOwnedMemoryEvent}
    (run : NativeGCIteratorCallerHandoffRun allocations heap iterator object count type destructor failed afterHeap callerEvents) :
    afterHeap iterator = some 0 ∧ NativeOwnedMemoryRun allocations callerEvents heap afterHeap ∧
      callerEvents.length = (if failed then 4 else 6) ∧ NativeScalarWordTrace callerEvents := by
  cases run with
  | early handoff =>
    have result := nativeReferenceDeallocatorHandoffRun_result allocations heap iterator type destructor handoff
    exact ⟨result.1, result.2.1, result.2.2, nativeReferenceDeallocatorHandoffRun_scalar allocations heap iterator type destructor handoff⟩
  | normal exit handoff =>
    have first := nativeGCIteratorNormalExhaustionRun_memory allocations heap iterator object count exit
    have last := nativeReferenceDeallocatorHandoffRun_result allocations _ iterator type destructor handoff
    exact ⟨last.1, nativeOwnedMemoryRun_append allocations first.1 last.2.1,
      by simp only [List.length_append, Bool.false_eq_true, ite_false]; omega,
      nativeScalarWordTrace_append _ _ first.2.2.2 (nativeReferenceDeallocatorHandoffRun_scalar allocations _ iterator type destructor handoff)⟩

theorem nativeGCIteratorCallerHandoffRun_outside (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator object count type destructor : Nat)
    {failed : Bool} {afterHeap : NativeWordHeap} {callerEvents : List NativeOwnedMemoryEvent}
    (run : NativeGCIteratorCallerHandoffRun allocations heap iterator object count type destructor failed afterHeap callerEvents)
    (address : Nat) (iteratorDifferent : address ≠ iterator) (objectDifferent : address ≠ object) : afterHeap address = heap address := by
  cases run with
  | early handoff => exact nativeReferenceDeallocatorHandoffRun_outside allocations heap iterator type destructor handoff address iteratorDifferent
  | normal exit handoff =>
    cases exit with
    | finish detached referenceRun =>
      exact (nativeReferenceDeallocatorHandoffRun_outside allocations _ iterator type destructor handoff address iteratorDifferent).trans
        (nativeReferenceCountRun_outside allocations heap object referenceRun address objectDifferent)

theorem nativeGCIteratorCallerHandoffRun_byte (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (iterator object count type destructor : Nat) {failed : Bool} {afterHeap : NativeWordHeap} {callerEvents : List NativeOwnedMemoryEvent}
    (run : NativeGCIteratorCallerHandoffRun allocations (nativeAlignedByteWordHeap heap) iterator object count type destructor failed afterHeap callerEvents) :
    ∃ finalHeap, nativeAlignedByteWordHeap finalHeap = afterHeap ∧ NativeOwnedByteRun allocations (nativeScalarWordTraceBytes callerEvents) heap finalHeap ∧
      (nativeScalarWordTraceBytes callerEvents).length = (if failed then 4 else 6) := by
  have result := nativeGCIteratorCallerHandoffRun_memory allocations _ iterator object count type destructor run
  obtain ⟨finalHeap, matching, actual⟩ := nativeOwnedScalarMemoryRun_byte allocations valid result.2.1 result.2.2.2 heap rfl
  exact ⟨finalHeap, matching, actual, (nativeScalarWordTraceBytes_length callerEvents result.2.2.2).trans result.2.2.1⟩

theorem nativeGCIteratorCallerHandoffRun_set_count (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator object count type destructor : Nat)
    {failed : Bool} {afterHeap : NativeWordHeap} {callerEvents : List NativeOwnedMemoryEvent}
    (run : NativeGCIteratorCallerHandoffRun allocations heap iterator object count type destructor failed afterHeap callerEvents)
    (different : object ≠ iterator) (held : heap object = some (count + 1)) : afterHeap object = some (if failed then count + 1 else count) := by
  cases run with
  | early handoff => exact (nativeReferenceDeallocatorHandoffRun_outside allocations heap iterator type destructor handoff object different).trans held
  | normal exit handoff =>
    exact (nativeReferenceDeallocatorHandoffRun_outside allocations _ iterator type destructor handoff object different).trans
      (nativeGCIteratorNormalExhaustionRun_memory allocations heap iterator object count exit).2.1

theorem nativeGraphGCIteratorRowRun_caller_handoff_post
    (initial : NativeGCIteratorInitial dummy objectValue scratch hash registry graph object table state count type gcMalloc addresses values tstate interpGCOffset)
    (descriptor : NativeGCIteratorDeallocatorFields scratch registry type destructor initial.head initial.last)
    (dummyPositive : 0 < dummy) (reference : graph.refs true source = some object)
    (row : NativeGraphGCIteratorRowRun dummy objectValue scratch hash source identity malloc gcMalloc addresses values object table state count type tstate interpGCOffset
      registry initial.heap graph (.tracked iterator) events after result (some fields) (some failed) slots reads costs creationEvents)
    {finalHeap : NativeWordHeap} {callerEvents : List NativeOwnedMemoryEvent}
    (caller : NativeGCIteratorCallerHandoffRun after.allocations after.heap iterator object count type destructor failed finalHeap callerEvents) :
    NativeObjectHeaderWords finalHeap iterator 0 type ∧ finalHeap object = some (if failed then count + 1 else count) ∧
      finalHeap (iterator + 16) = some (if failed then object else 0) ∧ NativeWordOwns after.allocations (nativeTypePrefixBuffer type) ∧
      finalHeap (type + 48) = some destructor ∧ callerEvents.length = (if failed then 4 else 6) ∧
      ∃ gcBase, iterator = nativeGCObjectAddress gcBase ∧ nativeGCAllocationBuffer gcBase 6 ∈ after.allocations ∧
        NativeGCIteratorProtected scratch after gcBase ∧ finalHeap gcBase = some initial.head ∧ 0 < initial.head := by
  have completed := nativeGraphGCIteratorRowRun_completed_post initial dummyPositive reference row
  have post := nativeGraphGCIteratorRowRun_post initial dummyPositive reference row
  have descriptorNow := nativeGraphGCIteratorRowRun_deallocator_fields initial descriptor row
  obtain ⟨gcBase, sameIterator, live, owned, protectedGC, header, held, tracked, headPositive⟩ := post.2.2.2 iterator rfl
  have clientSeparate := (completed.1.protectedIterator object table state completed.1.present).1
  change object + 8 * 25 ≤ iterator ∨ iterator + 8 * 6 ≤ object at clientSeparate
  have wholeSeparate := (protectedGC object table state completed.1.present).1
  change object + 8 * 25 ≤ gcBase ∨ gcBase + 8 * (2 + 6) ≤ object at wholeSeparate
  have descriptorObjectSeparate := (descriptorNow.2.2.2 object table state completed.1.present).1
  change object + 8 * 25 ≤ type ∨ type + 8 * 22 ≤ object at descriptorObjectSeparate
  have descriptorHeaderSeparate := descriptorNow.2.2.1
  change iterator + 8 * 2 ≤ type ∨ type + 8 * 22 ≤ iterator at descriptorHeaderSeparate
  have gcAddress : iterator = gcBase + 16 := sameIterator
  have memory := nativeGCIteratorCallerHandoffRun_memory after.allocations after.heap iterator object count type destructor caller
  have pointer : after.heap (iterator + 16) = some (if failed then object else 0) := completed.1.words.1.trans (congrArg some completed.2.1)
  refine ⟨⟨memory.1, (nativeGCIteratorCallerHandoffRun_outside after.allocations after.heap iterator object count type destructor caller (iterator + 8) (by omega) (by omega)).trans header.2⟩,
    nativeGCIteratorCallerHandoffRun_set_count after.allocations after.heap iterator object count type destructor caller (by omega) held,
    (nativeGCIteratorCallerHandoffRun_outside after.allocations after.heap iterator object count type destructor caller (iterator + 16) (by omega) (by omega)).trans pointer,
    descriptorNow.1, (nativeGCIteratorCallerHandoffRun_outside after.allocations after.heap iterator object count type destructor caller (type + 48) (by omega) (by omega)).trans descriptorNow.2.1,
    memory.2.2.1, gcBase, sameIterator, live, protectedGC, ?_, headPositive⟩
  exact (nativeGCIteratorCallerHandoffRun_outside after.allocations after.heap iterator object count type destructor caller gcBase (by omega) (by omega)).trans tracked

end LNF.Reducible
