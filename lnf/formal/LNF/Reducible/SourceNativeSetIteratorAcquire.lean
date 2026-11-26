module

public import LNF.Reducible.SourceNativeSetReferenceRegistry

public section

/-! Actual allocation response precedes set INCREF, then literal si_set/
si_used/si_pos/len fields. The set counter is loaded from that SAME allocated
heap. Allocation failure increments nothing. GC/type/iterator-header allocation
and tracking remain separate; no counter or alias output is an input. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive NativeSetIteratorAcquireRun (malloc : NativeSetRegistry V → Option Nat) (object used count : Nat) :
    NativeSetRegistry V → Option Nat → NativeSetRegistry V → List NativeOwnedMemoryEvent → Prop where
  | error (registry : NativeSetRegistry V) : malloc registry = none → NativeSetIteratorAcquireRun malloc object used count registry none registry []
  | created (registry : NativeSetRegistry V) (iterator : Nat) (acquiredHeap : NativeWordHeap) (referenceEvents : List NativeOwnedMemoryEvent) :
      malloc registry = some iterator → NativeSetIteratorFresh registry.allocations iterator →
      NativeReferenceCountRun (nativeSetIteratorAllocatedRegistry registry iterator).allocations
        (nativeSetIteratorAllocatedRegistry registry iterator).heap object true count acquiredHeap false referenceEvents →
      NativeOwnedMemoryRun (nativeSetIteratorAllocatedRegistry registry iterator).allocations (nativeSetIteratorInit_events iterator object used)
        acquiredHeap (nativeSetIteratorInit acquiredHeap iterator object used) →
      NativeSetIteratorAcquireRun malloc object used count registry (some iterator)
        (nativeSetIteratorInitializedRegistry (nativeSetIteratorAfterRegistry (nativeSetIteratorAllocatedRegistry registry iterator) acquiredHeap) iterator object used)
        (referenceEvents ++ nativeSetIteratorInit_events iterator object used)

theorem nativeSetIteratorAcquireRun_exists (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (object table : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    (count : Nat) (observed : registry.heap object = some count) (positive : 0 < count) (incrementBound : count + 1 < 2 ^ 63)
    (malloc : NativeSetRegistry V → Option Nat) (provenance : NativeSetIteratorMallocProvenance malloc) :
    ∃ answer after events, NativeSetIteratorAcquireRun malloc object state.metadata.used count registry answer after events ∧
      NativeGraphClientReady dummy objectValue scratch hash after graph ∧
      (∀ iterator, answer = some iterator → NativeWordOwns after.allocations (nativeSetIteratorBuffer iterator) ∧
        NativeSetIteratorWords after.heap iterator (nativeSetIteratorInitialFields object state.metadata.used) ∧
        after.heap object = some (count + 1) ∧ NativeSetIteratorProtected scratch after iterator) := by
  cases response : malloc registry with
  | none => exact ⟨none, registry, [], .error registry response, ready, by intro iterator impossible; cases impossible⟩
  | some iterator =>
    have fresh := provenance registry ready.allocations iterator response
    have allocatedReady := nativeSetIteratorAllocatedRegistry_ready dummy objectValue scratch hash registry graph ready iterator fresh
    have current := ready.receivers.fields object table state present
    have referenceOwned := nativeWordOwns_subview registry.allocations _ _ current.storage.1 (nativeReferenceCountBuffer_set_subview object)
    have allocatedOwned := nativeWordOwns_cons registry.allocations _ (nativeSetIteratorBuffer iterator) referenceOwned
    have allocatedObserved : (nativeSetIteratorAllocatedRegistry registry iterator).heap object = some count := by
      have member : NativeWordMember (nativeReferenceCountBuffer object) object := nativeWordAddress_member _ 0 (by change 0 < 1; decide)
      exact (nativeWordAllocateHeap_owned_frame registry.allocations registry.heap _ _ fresh.2 referenceOwned object member).trans observed
    have reference := nativeReferenceCountRun_exists (nativeSetIteratorAllocatedRegistry registry iterator).allocations
      (nativeSetIteratorAllocatedRegistry registry iterator).heap object count allocatedOwned allocatedObserved positive (by omega) true (fun _ => incrementBound)
    have acquiredReady := nativeReferenceCountRun_registry_ready dummy objectValue scratch hash _ graph allocatedReady object table state present reference
    have protectedIterator := nativeSetIteratorBornRegistry_protected dummy objectValue scratch hash registry graph ready iterator object state.metadata.used fresh
    have usedRead := nativeSetStoredWords_read_used _ _ dummy objectValue object table state
      (acquiredReady.receivers.fields object table state present).represented (acquiredReady.receivers.fields object table state present).storage
    have headerOwned := nativeWordOwns_subview registry.allocations _ _ current.storage.1 (nativeSetHeader_subview object)
    have headerSeparate := nativeSetIteratorFresh_view registry.allocations iterator fresh _ headerOwned
    have init := nativeSetIteratorInit_owned _ _ iterator object state.metadata.used (nativeWordOwns_fresh registry.allocations _) usedRead headerSeparate
    have objectValid := nativeWordOwns_valid registry.allocations ready.allocations _ current.storage.1
    have objectBound : object < 2 ^ 64 := by have bound := objectValid.2.2; change object + 200 < 2 ^ 64 at bound; omega
    have usedBound := ready.heap _ _ current.represented.2.1
    let acquiredHeap := nativeWordStore (nativeSetIteratorAllocatedRegistry registry iterator).heap object (count + 1)
    have words := nativeSetIteratorInit_words acquiredHeap iterator object state.metadata.used objectBound usedBound
    have retained : (nativeSetIteratorInit acquiredHeap iterator object state.metadata.used) object = some (count + 1) := by
      have member : NativeWordMember (nativeSetObjectBuffer object) object := nativeWordAddress_member _ 0 (by change 0 < 25; decide)
      have counter := (nativeReferenceCountRun_result _ _ object reference).1
      exact (nativeSetIteratorInit_frame _ iterator object state.metadata.used _
        (nativeSetIteratorFresh_view registry.allocations iterator fresh _ current.storage.1) object member).trans counter
    refine ⟨some iterator, _, _, .created registry iterator _ _ response fresh reference init,
      nativeSetIteratorInitializedRegistry_ready dummy objectValue scratch hash _ graph acquiredReady iterator object state.metadata.used protectedIterator, ?_⟩
    intro other same
    cases same
    exact ⟨nativeWordOwns_fresh registry.allocations _, words, retained, protectedIterator⟩

omit [DecidableEq V] in
theorem nativeSetIteratorAcquireRun_prefix (malloc : NativeSetRegistry V → Option Nat) (object used count : Nat)
    {registry after : NativeSetRegistry V} {answer : Option Nat} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorAcquireRun malloc object used count registry answer after events) :
    after.records = registry.records ∧ events.length = (if answer.isSome then 8 else 0) ∧
      (∀ iterator, answer = some iterator → ∃ allocatedHeap,
        NativeWordAllocateStep registry.allocations registry.heap (nativeSetIteratorBuffer iterator) after.allocations allocatedHeap ∧
        NativeOwnedMemoryRun after.allocations events allocatedHeap after.heap) := by
  cases run with
  | error => exact ⟨rfl, rfl, by intro iterator impossible; cases impossible⟩
  | created iterator acquiredHeap referenceEvents response fresh reference init =>
    have count := (nativeReferenceCountRun_result _ _ object reference).2.2.2
    refine ⟨rfl, ?_, ?_⟩
    · simp only [List.length_append, nativeSetIteratorInit_events, List.length_cons, List.length_nil, Option.isSome_some, ite_true]
      omega
    · intro observed same
      cases same
      exact ⟨_, .allocate registry.allocations registry.heap _ fresh.1 fresh.2,
        nativeOwnedMemoryRun_append _ (nativeReferenceCountRun_memory _ _ object reference) init⟩

omit [DecidableEq V] in
theorem nativeSetIteratorAcquireRun_owner (malloc : NativeSetRegistry V → Option Nat) (object used count iterator : Nat)
    {registry after : NativeSetRegistry V} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorAcquireRun malloc object used count registry (some iterator) after events) :
    nativeSetIteratorBuffer iterator ∈ after.allocations := by
  cases run
  exact List.mem_cons_self

theorem nativeSetIteratorAcquireRun_post (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (object table count : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    (malloc : NativeSetRegistry V → Option Nat) {answer : Option Nat} {after : NativeSetRegistry V} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorAcquireRun malloc object state.metadata.used count registry answer after events) :
    NativeGraphClientReady dummy objectValue scratch hash after graph ∧
      (∀ iterator, answer = some iterator → NativeSetIteratorWords after.heap iterator (nativeSetIteratorInitialFields object state.metadata.used) ∧
        after.heap object = some (count + 1) ∧ NativeSetIteratorProtected scratch after iterator) := by
  cases run with
  | error => exact ⟨ready, by intro iterator impossible; cases impossible⟩
  | created iterator acquiredHeap referenceEvents response fresh reference init =>
    have allocatedReady := nativeSetIteratorAllocatedRegistry_ready dummy objectValue scratch hash registry graph ready iterator fresh
    have acquiredReady := nativeReferenceCountRun_registry_ready dummy objectValue scratch hash _ graph allocatedReady object table state present reference
    have protectedIterator := nativeSetIteratorBornRegistry_protected dummy objectValue scratch hash registry graph ready iterator object state.metadata.used fresh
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
    exact ⟨nativeSetIteratorInitializedRegistry_ready dummy objectValue scratch hash _ graph acquiredReady iterator object state.metadata.used protectedIterator,
      by intro other same; cases same; exact ⟨words, retained, protectedIterator⟩⟩

omit [DecidableEq V] in
theorem nativeSetIteratorAcquireRun_events (malloc : NativeSetRegistry V → Option Nat) (object used count iterator : Nat)
    {registry after : NativeSetRegistry V} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorAcquireRun malloc object used count registry (some iterator) after events) :
    events = [.read (nativeReferenceCountBuffer object) 0 count, .write (.store (nativeReferenceCountBuffer object) 0 (count + 1))] ++
      nativeSetIteratorInit_events iterator object used := by
  cases run with
  | created registry acquiredHeap referenceEvents response fresh reference init =>
    cases reference
    rfl

end LNF.Reducible
