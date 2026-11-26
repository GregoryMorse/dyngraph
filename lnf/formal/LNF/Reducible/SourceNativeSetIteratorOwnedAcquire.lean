module

public import LNF.NativeScalarByteRefinement
public import LNF.Reducible.SourceNativeSetIteratorHeaderAcquire

public section

/-! Header, set INCREF and fields use an ALREADY owned iterator view.
No second payload allocation is performed. Ordinary current fields/ranges
derive the body and its actual byte realization, ready for GC-prefix coupling.
Tracking, tracing/debug hooks and global reference histories remain separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive NativeSetIteratorOwnedAcquireRun (allocations : List NativeWordBuffer) (heap : NativeWordHeap)
    (iterator object used count type : Nat) : NativeWordHeap → List NativeOwnedMemoryEvent → Prop where
  | acquire {headerHeap acquiredHeap : NativeWordHeap} {headerEvents referenceEvents : List NativeOwnedMemoryEvent} :
      NativeObjectHeaderInitRun allocations heap iterator type headerHeap headerEvents →
      NativeReferenceCountRun allocations headerHeap object true count acquiredHeap false referenceEvents →
      NativeOwnedMemoryRun allocations (nativeSetIteratorInit_events iterator object used)
        acquiredHeap (nativeSetIteratorInit acquiredHeap iterator object used) →
      NativeSetIteratorOwnedAcquireRun allocations heap iterator object used count type
        (nativeSetIteratorInit acquiredHeap iterator object used) (headerEvents ++ referenceEvents ++ nativeSetIteratorInit_events iterator object used)

theorem nativeSetIteratorOwnedAcquireRun_exists (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (iterator object table : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    (iteratorOwned : NativeWordOwns registry.allocations (nativeSetIteratorBuffer iterator))
    (protectedIterator : NativeSetIteratorProtected scratch registry iterator)
    (count : Nat) (observed : registry.heap object = some count) (positive : 0 < count) (incrementBound : count + 1 < 2 ^ 63)
    (type flags : Nat) (typeOwned : NativeWordOwns registry.allocations (nativeTypePrefixBuffer type))
    (flagsWord : registry.heap (type + 168) = some flags) (staticType : flags &&& (2 ^ 9) = 0)
    (typeSeparate : NativeWordBuffersDisjoint (nativeObjectHeaderBuffer iterator) (nativeTypePrefixBuffer type)) :
    ∃ after events, NativeSetIteratorOwnedAcquireRun registry.allocations registry.heap iterator object state.metadata.used count type after events := by
  have typeValid := nativeWordOwns_valid registry.allocations ready.allocations _ typeOwned
  have typeBound : type < 2 ^ 64 := by have bound := typeValid.2.2; change type + 176 < 2 ^ 64 at bound; omega
  have header := nativeObjectHeaderInitRun_exists registry.allocations registry.heap iterator type flags
    (nativeWordOwns_subview _ _ _ iteratorOwned (nativeObjectHeaderBuffer_iterator_subview iterator)) typeBound typeOwned flagsWord staticType typeSeparate
  have headerReady := nativeObjectHeaderInitRun_registry_ready dummy objectValue scratch hash registry graph ready iterator type header protectedIterator
  have current := ready.receivers.fields object table state present
  have regions := protectedIterator object table state present
  have headerSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeObjectHeaderBuffer_iterator_subview iterator) (nativeWordSubview_refl _) regions.1.symm
  have headerCount := (nativeObjectHeaderInitRun_frame _ _ iterator type header _ headerSeparate object
    (nativeWordAddress_member _ 0 (by change 0 < 25; decide))).trans observed
  have reference := nativeReferenceCountRun_exists registry.allocations _ object count
    (nativeWordOwns_subview _ _ _ current.storage.1 (nativeReferenceCountBuffer_set_subview object))
    headerCount positive (by omega) true (fun _ => incrementBound)
  have acquiredReady := nativeReferenceCountRun_registry_ready dummy objectValue scratch hash _ graph headerReady object table state present reference
  have usedRead := nativeSetStoredWords_read_used _ _ dummy objectValue object table state
    (acquiredReady.receivers.fields object table state present).represented (acquiredReady.receivers.fields object table state present).storage
  have separate := nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) (nativeSetHeader_subview object) regions.1.symm
  have init := nativeSetIteratorInit_owned registry.allocations _ iterator object state.metadata.used iteratorOwned usedRead separate
  exact ⟨_, _, .acquire header reference init⟩

theorem nativeSetIteratorOwnedAcquireRun_post (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (iterator object table count type : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    (protectedIterator : NativeSetIteratorProtected scratch registry iterator)
    {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorOwnedAcquireRun registry.allocations registry.heap iterator object state.metadata.used count type after events) :
    NativeGraphClientReady dummy objectValue scratch hash (nativeSetIteratorAfterRegistry registry after) graph ∧
      NativeSetIteratorWords after iterator (nativeSetIteratorInitialFields object state.metadata.used) ∧
      after object = some (count + 1) ∧ NativeObjectHeaderWords after iterator 1 type := by
  cases run with
  | acquire header reference init =>
    rename_i headerHeap acquiredHeap headerEvents referenceEvents
    have headerReady := nativeObjectHeaderInitRun_registry_ready dummy objectValue scratch hash registry graph ready iterator type header protectedIterator
    have acquiredReady := nativeReferenceCountRun_registry_ready dummy objectValue scratch hash _ graph headerReady object table state present reference
    have current := ready.receivers.fields object table state present
    have regions := protectedIterator object table state present
    have objectValid := nativeWordOwns_valid registry.allocations ready.allocations _ current.storage.1
    have objectBound : object < 2 ^ 64 := by have bound := objectValid.2.2; change object + 200 < 2 ^ 64 at bound; omega
    have usedBound := ready.heap _ _ current.represented.2.1
    have words := nativeSetIteratorInit_words acquiredHeap iterator object state.metadata.used objectBound usedBound
    have retained := (nativeSetIteratorInit_frame acquiredHeap iterator object state.metadata.used _ regions.1.symm object
      (nativeWordAddress_member _ 0 (by change 0 < 25; decide))).trans (nativeReferenceCountRun_result _ _ object reference).1
    have separate := nativeWordSubview_disjoint _ _ _ _ (nativeReferenceCountBuffer_set_subview object)
      (nativeObjectHeaderBuffer_iterator_subview iterator) regions.1
    have headerWords := (nativeObjectHeaderInitRun_result _ _ iterator type header).1
    have acquiredHeader : NativeObjectHeaderWords acquiredHeap iterator 1 type :=
      ⟨(nativeReferenceCountRun_frame _ _ object reference _ separate iterator
        (nativeWordAddress_member _ 0 (by change 0 < 2; decide))).trans headerWords.1,
        (nativeReferenceCountRun_frame _ _ object reference _ separate (iterator + 8)
          (nativeWordAddress_member _ 1 (by change 1 < 2; decide))).trans headerWords.2⟩
    exact ⟨nativeSetIteratorInitializedRegistry_ready dummy objectValue scratch hash _ graph acquiredReady iterator object state.metadata.used protectedIterator,
      words, retained, nativeSetIteratorInit_header _ iterator object state.metadata.used 1 type acquiredHeader⟩

theorem nativeSetIteratorOwnedAcquireRun_memory (allocations : List NativeWordBuffer) (heap : NativeWordHeap)
    (iterator object used count type : Nat) {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorOwnedAcquireRun allocations heap iterator object used count type after events) :
    NativeOwnedMemoryRun allocations events heap after ∧ NativeScalarWordTrace events ∧ events.length = 11 := by
  cases run with
  | acquire header reference init =>
    have first := nativeObjectHeaderInitRun_memory allocations heap iterator type header
    have middle := nativeReferenceCountRun_memory allocations _ object reference
    refine ⟨nativeOwnedMemoryRun_append allocations (nativeOwnedMemoryRun_append allocations first middle) init, ?_, ?_⟩
    · cases header
      cases reference
      simp [NativeScalarWordTrace, nativeSetIteratorInit_events, nativeScalarWordEventByte]
    · have firstLength := (nativeObjectHeaderInitRun_result allocations heap iterator type header).2
      have middleLength := (nativeReferenceCountRun_result allocations _ object reference).2.2.2
      simp only [List.length_append, nativeSetIteratorInit_events, List.length_cons, List.length_nil]
      omega

theorem nativeSetIteratorOwnedAcquireRun_byte (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (iterator object used count type : Nat) {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorOwnedAcquireRun allocations (nativeAlignedByteWordHeap heap) iterator object used count type after events) :
    ∃ afterHeap, nativeAlignedByteWordHeap afterHeap = after ∧
      NativeOwnedByteRun allocations (nativeScalarWordTraceBytes events) heap afterHeap ∧ (nativeScalarWordTraceBytes events).length = 11 := by
  have memory := nativeSetIteratorOwnedAcquireRun_memory allocations _ iterator object used count type run
  obtain ⟨afterHeap, matching, actual⟩ := nativeOwnedScalarMemoryRun_byte allocations valid memory.1 memory.2.1 heap rfl
  exact ⟨afterHeap, matching, actual, (nativeScalarWordTraceBytes_length events memory.2.1).trans memory.2.2⟩

theorem nativeSetIteratorOwnedAcquireRun_frame (allocations : List NativeWordBuffer) (heap : NativeWordHeap)
    (iterator object used count type : Nat) {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorOwnedAcquireRun allocations heap iterator object used count type after events)
    (view : NativeWordBuffer) (iteratorSeparate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) view)
    (referenceSeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer object) view)
    (address : Nat) (member : NativeWordMember view address) : after address = heap address := by
  cases run with
  | acquire header reference init =>
    have headerSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeObjectHeaderBuffer_iterator_subview iterator) (nativeWordSubview_refl _) iteratorSeparate
    exact (nativeSetIteratorInit_frame _ iterator object used view iteratorSeparate address member).trans
      ((nativeReferenceCountRun_frame _ _ object reference view referenceSeparate address member).trans
        (nativeObjectHeaderInitRun_frame allocations heap iterator type header view headerSeparate address member))

end LNF.Reducible
