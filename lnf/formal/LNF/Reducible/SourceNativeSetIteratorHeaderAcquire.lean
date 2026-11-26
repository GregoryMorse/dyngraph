module

public import LNF.Reducible.SourceNativeIteratorHeaderFrame

public section

/-! Static iterator type/header initialization precedes the actual set INCREF
and literal fields on the SAME allocation. Initial physical type flags and
owned type prefix select the static branch; GC allocation/collection/tracking
and tracing remain external to this client/header projection. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive NativeSetIteratorHeaderAcquireRun (malloc : NativeSetRegistry V → Option Nat) (object used count type : Nat) :
    NativeSetRegistry V → Option Nat → NativeSetRegistry V → List NativeOwnedMemoryEvent → Prop where
  | error (registry : NativeSetRegistry V) : malloc registry = none → NativeSetIteratorHeaderAcquireRun malloc object used count type registry none registry []
  | created (registry : NativeSetRegistry V) (iterator : Nat) (headerHeap acquiredHeap : NativeWordHeap)
      (headerEvents referenceEvents : List NativeOwnedMemoryEvent) :
      malloc registry = some iterator → NativeSetIteratorFresh registry.allocations iterator →
      NativeObjectHeaderInitRun (nativeSetIteratorAllocatedRegistry registry iterator).allocations
        (nativeSetIteratorAllocatedRegistry registry iterator).heap iterator type headerHeap headerEvents →
      NativeReferenceCountRun (nativeSetIteratorAllocatedRegistry registry iterator).allocations headerHeap object true count acquiredHeap false referenceEvents →
      NativeOwnedMemoryRun (nativeSetIteratorAllocatedRegistry registry iterator).allocations (nativeSetIteratorInit_events iterator object used)
        acquiredHeap (nativeSetIteratorInit acquiredHeap iterator object used) →
      NativeSetIteratorHeaderAcquireRun malloc object used count type registry (some iterator)
        (nativeSetIteratorInitializedRegistry (nativeSetIteratorAfterRegistry (nativeSetIteratorAllocatedRegistry registry iterator) acquiredHeap) iterator object used)
        (headerEvents ++ referenceEvents ++ nativeSetIteratorInit_events iterator object used)

theorem nativeSetIteratorHeaderAcquireRun_post (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (object table count type : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    (malloc : NativeSetRegistry V → Option Nat) {answer : Option Nat} {after : NativeSetRegistry V} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorHeaderAcquireRun malloc object state.metadata.used count type registry answer after events) :
    NativeGraphClientReady dummy objectValue scratch hash after graph ∧
      (∀ iterator, answer = some iterator → NativeWordOwns after.allocations (nativeSetIteratorBuffer iterator) ∧
        NativeSetIteratorWords after.heap iterator (nativeSetIteratorInitialFields object state.metadata.used) ∧
        after.heap object = some (count + 1) ∧ NativeSetIteratorProtected scratch after iterator ∧
        NativeObjectHeaderWords after.heap iterator 1 type) := by
  cases run with
  | error => exact ⟨ready, by intro iterator impossible; cases impossible⟩
  | created iterator headerHeap acquiredHeap headerEvents referenceEvents response fresh header reference init =>
    have allocatedReady := nativeSetIteratorAllocatedRegistry_ready dummy objectValue scratch hash registry graph ready iterator fresh
    have protectedIterator := nativeSetIteratorBornRegistry_protected dummy objectValue scratch hash registry graph ready iterator object state.metadata.used fresh
    have headerReady := nativeObjectHeaderInitRun_registry_ready dummy objectValue scratch hash _ graph allocatedReady iterator type header protectedIterator
    have acquiredReady := nativeReferenceCountRun_registry_ready dummy objectValue scratch hash _ graph headerReady object table state present reference
    have current := ready.receivers.fields object table state present
    have objectValid := nativeWordOwns_valid registry.allocations ready.allocations _ current.storage.1
    have objectBound : object < 2 ^ 64 := by have bound := objectValid.2.2; change object + 200 < 2 ^ 64 at bound; omega
    have usedBound := ready.heap _ _ current.represented.2.1
    have words := nativeSetIteratorInit_words acquiredHeap iterator object state.metadata.used objectBound usedBound
    have retained : (nativeSetIteratorInit acquiredHeap iterator object state.metadata.used) object = some (count + 1) := by
      have member : NativeWordMember (nativeSetObjectBuffer object) object := nativeWordAddress_member _ 0 (by change 0 < 25; decide)
      exact (nativeSetIteratorInit_frame acquiredHeap iterator object state.metadata.used _
        (nativeSetIteratorFresh_view registry.allocations iterator fresh _ current.storage.1) object member).trans
        (nativeReferenceCountRun_result _ _ object reference).1
    have separate := nativeWordSubview_disjoint _ _ _ _ (nativeReferenceCountBuffer_set_subview object)
      (nativeObjectHeaderBuffer_iterator_subview iterator) (protectedIterator object table state present).1
    have headerWords := (nativeObjectHeaderInitRun_result _ _ iterator type header).1
    have acquiredHeader : NativeObjectHeaderWords acquiredHeap iterator 1 type :=
      ⟨(nativeReferenceCountRun_frame _ _ object reference _ separate iterator
        (nativeWordAddress_member _ 0 (by change 0 < 2; decide))).trans headerWords.1,
        (nativeReferenceCountRun_frame _ _ object reference _ separate (iterator + 8)
          (nativeWordAddress_member _ 1 (by change 1 < 2; decide))).trans headerWords.2⟩
    exact ⟨nativeSetIteratorInitializedRegistry_ready dummy objectValue scratch hash _ graph acquiredReady iterator object state.metadata.used protectedIterator,
      by intro other same; cases same; exact ⟨nativeWordOwns_fresh registry.allocations _, words, retained, protectedIterator,
        nativeSetIteratorInit_header acquiredHeap iterator object state.metadata.used 1 type acquiredHeader⟩⟩

theorem nativeSetIteratorHeaderAcquireRun_exists (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (object table : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    (count : Nat) (observed : registry.heap object = some count) (positive : 0 < count) (incrementBound : count + 1 < 2 ^ 63)
    (type flags : Nat) (typeOwned : NativeWordOwns registry.allocations (nativeTypePrefixBuffer type))
    (flagsWord : registry.heap (type + 168) = some flags) (staticType : flags &&& (2 ^ 9) = 0)
    (malloc : NativeSetRegistry V → Option Nat) (provenance : NativeSetIteratorMallocProvenance malloc) :
    ∃ answer after events, NativeSetIteratorHeaderAcquireRun malloc object state.metadata.used count type registry answer after events := by
  cases response : malloc registry with
  | none => exact ⟨none, registry, [], .error registry response⟩
  | some iterator =>
    have fresh := provenance registry ready.allocations iterator response
    have allocatedReady := nativeSetIteratorAllocatedRegistry_ready dummy objectValue scratch hash registry graph ready iterator fresh
    have protectedIterator := nativeSetIteratorBornRegistry_protected dummy objectValue scratch hash registry graph ready iterator object state.metadata.used fresh
    have typeValid := nativeWordOwns_valid registry.allocations ready.allocations _ typeOwned
    have typeBound : type < 2 ^ 64 := by have bound := typeValid.2.2; change type + 176 < 2 ^ 64 at bound; omega
    have typeFrame := nativeWordAllocateHeap_owned_frame registry.allocations registry.heap _ _ fresh.2 typeOwned
    have header := nativeObjectHeaderInitRun_exists (nativeSetIteratorAllocatedRegistry registry iterator).allocations
      (nativeSetIteratorAllocatedRegistry registry iterator).heap iterator type flags
      (nativeWordOwns_subview _ _ _ (nativeWordOwns_fresh registry.allocations _) (nativeObjectHeaderBuffer_iterator_subview iterator)) typeBound
      (nativeWordOwns_cons registry.allocations _ _ typeOwned)
      ((typeFrame _ (nativeWordAddress_member _ 21 (by change 21 < 22; decide))).trans flagsWord) staticType
      (nativeWordSubview_disjoint _ _ _ _ (nativeObjectHeaderBuffer_iterator_subview iterator) (nativeWordSubview_refl _)
        (nativeSetIteratorFresh_view registry.allocations iterator fresh _ typeOwned))
    have headerReady := nativeObjectHeaderInitRun_registry_ready dummy objectValue scratch hash _ graph allocatedReady iterator type header protectedIterator
    have current := ready.receivers.fields object table state present
    have member : NativeWordMember (nativeSetObjectBuffer object) object := nativeWordAddress_member _ 0 (by change 0 < 25; decide)
    have headerCount := (nativeObjectHeaderInitRun_frame _ _ iterator type header _
      (nativeWordSubview_disjoint _ _ _ _ (nativeObjectHeaderBuffer_iterator_subview iterator) (nativeWordSubview_refl _)
        (nativeSetIteratorFresh_view registry.allocations iterator fresh _ current.storage.1)) object member).trans
      ((nativeWordAllocateHeap_owned_frame registry.allocations registry.heap _ _ fresh.2 current.storage.1 object member).trans observed)
    have reference := nativeReferenceCountRun_exists (nativeSetIteratorAllocatedRegistry registry iterator).allocations _ object count
      (nativeWordOwns_subview _ _ _ (headerReady.receivers.fields object table state present).storage.1 (nativeReferenceCountBuffer_set_subview object))
      headerCount positive (by omega) true (fun _ => incrementBound)
    have acquiredReady := nativeReferenceCountRun_registry_ready dummy objectValue scratch hash _ graph headerReady object table state present reference
    have usedRead := nativeSetStoredWords_read_used _ _ dummy objectValue object table state
      (acquiredReady.receivers.fields object table state present).represented (acquiredReady.receivers.fields object table state present).storage
    have headerOwned := nativeWordOwns_subview registry.allocations _ _ current.storage.1 (nativeSetHeader_subview object)
    have init := nativeSetIteratorInit_owned _ _ iterator object state.metadata.used (nativeWordOwns_fresh registry.allocations _) usedRead
      (nativeSetIteratorFresh_view registry.allocations iterator fresh _ headerOwned)
    exact ⟨some iterator, _, _, .created registry iterator _ _ _ _ response fresh header reference init⟩

omit [DecidableEq V] in
theorem nativeSetIteratorHeaderAcquireRun_prefix (malloc : NativeSetRegistry V → Option Nat) (object used count type : Nat)
    {registry after : NativeSetRegistry V} {answer : Option Nat} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorHeaderAcquireRun malloc object used count type registry answer after events) :
    after.records = registry.records ∧ events.length = (if answer.isSome then 11 else 0) := by
  cases run with
  | error => exact ⟨rfl, rfl⟩
  | created iterator headerHeap acquiredHeap headerEvents referenceEvents response fresh header reference init =>
    have first := (nativeObjectHeaderInitRun_result _ _ iterator type header).2
    have middle := (nativeReferenceCountRun_result _ _ object reference).2.2.2
    refine ⟨rfl, ?_⟩
    simp only [List.length_append, nativeSetIteratorInit_events, List.length_cons, List.length_nil, Option.isSome_some, ite_true]
    omega

omit [DecidableEq V] in
theorem nativeSetIteratorHeaderAcquireRun_memory (malloc : NativeSetRegistry V → Option Nat) (object used count type iterator : Nat)
    {registry after : NativeSetRegistry V} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorHeaderAcquireRun malloc object used count type registry (some iterator) after events) :
    ∃ allocatedHeap, NativeWordAllocateStep registry.allocations registry.heap (nativeSetIteratorBuffer iterator) after.allocations allocatedHeap ∧
      NativeOwnedMemoryRun after.allocations events allocatedHeap after.heap := by
  cases run with
  | created registry headerHeap acquiredHeap headerEvents referenceEvents response fresh header reference init =>
    exact ⟨_, .allocate registry.allocations registry.heap _ fresh.1 fresh.2,
      nativeOwnedMemoryRun_append _ (nativeOwnedMemoryRun_append _ (nativeObjectHeaderInitRun_memory _ _ iterator type header)
        (nativeReferenceCountRun_memory _ _ object reference)) init⟩

end LNF.Reducible
