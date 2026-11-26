module

public import LNF.Reducible.SourceNativeSetReferenceFields
public import LNF.Reducible.SourceNativeGraphIteratorReleasedConstructorWork

public section

/-! Actual reference-counter writes update the shared heap and retain current
set data/readiness before any type-callback handoff. Fresh iterator allocation
and literal field initialization are separate chronological prefixes. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeReferenceCountRun_registry_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (object table : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    {adding : Bool} {count : Nat} {after : NativeWordHeap} {deallocate : Bool} {events : List NativeOwnedMemoryEvent}
    (run : NativeReferenceCountRun registry.allocations registry.heap object adding count after deallocate events) :
    NativeGraphClientReady dummy objectValue scratch hash (nativeSetIteratorAfterRegistry registry after) graph := by
  have memory := nativeReferenceCountRun_memory registry.allocations registry.heap object run
  have heapValid := nativeOwnedMemoryRun_heap_valid registry.allocations ready.allocations memory ready.heap
  refine ⟨ready.allocations, heapValid, ready.scratchOwned, ⟨?_, ready.receivers.separated⟩, ready.graphValid, ready.graphReady, ready.binding⟩
  intro peer peerTable peerState peerPresent
  have current := ready.receivers.fields peer peerTable peerState peerPresent
  have represented : NativeSetStoredWords after dummy objectValue peer peerTable peerState := by
    by_cases same : peer = object
    · subst peer
      exact nativeReferenceCountRun_set_fields registry.allocations registry.heap object run dummy objectValue peerTable peerState current.represented current.storage
    · have regions := ready.receivers.separated object table state peer peerTable peerState present peerPresent (Ne.symm same)
      have objectSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeReferenceCountBuffer_set_subview object) (nativeWordSubview_refl _) regions.1.1
      have tableSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeReferenceCountBuffer_set_subview object) (nativeWordSubview_refl _) regions.2.1
      exact nativeSetStoredWords_client_frame registry.heap after dummy objectValue peer peerTable peerState current.represented
        (nativeReferenceCountRun_frame registry.allocations registry.heap object run _ objectSeparate)
        (nativeReferenceCountRun_frame registry.allocations registry.heap object run _ tableSeparate)
  exact ⟨ready.allocations, heapValid, represented, current.storage, current.countMatch, current.allocation, current.metadata, current.ranges⟩

@[expose] def nativeSetIteratorAllocatedRegistry (registry : NativeSetRegistry V) (iterator : Nat) : NativeSetRegistry V :=
  ⟨nativeSetIteratorBuffer iterator :: registry.allocations, nativeWordAllocateHeap registry.heap (nativeSetIteratorBuffer iterator), registry.records⟩

theorem nativeSetIteratorAllocatedRegistry_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (iterator : Nat) (fresh : NativeSetIteratorFresh registry.allocations iterator) :
    NativeGraphClientReady dummy objectValue scratch hash (nativeSetIteratorAllocatedRegistry registry iterator) graph := by
  have allocationsValid := nativeWordAllocationsValid_cons registry.allocations ready.allocations _ fresh.1 fresh.2
  have heapValid := nativeWordAllocateHeap_valid registry.heap ready.heap (nativeSetIteratorBuffer iterator)
  refine ⟨allocationsValid, heapValid, nativeWordOwns_cons registry.allocations _ _ ready.scratchOwned, ⟨?_, ready.receivers.separated⟩,
    ready.graphValid, ready.graphReady, ready.binding⟩
  intro object table state present
  have current := ready.receivers.fields object table state present
  have objectFrame := nativeWordAllocateHeap_owned_frame registry.allocations registry.heap _ _ fresh.2 current.storage.1
  have tableFrame := nativeWordAllocateHeap_owned_frame registry.allocations registry.heap _ _ fresh.2 current.storage.2.1
  exact ⟨allocationsValid, heapValid,
    nativeSetStoredWords_client_frame registry.heap _ dummy objectValue object table state current.represented objectFrame tableFrame,
    ⟨nativeWordOwns_cons registry.allocations _ _ current.storage.1, nativeWordOwns_cons registry.allocations _ _ current.storage.2.1, current.storage.2.2⟩,
    current.countMatch, current.allocation, current.metadata,
    ⟨(fun external => ⟨List.mem_cons_of_mem _ (current.ranges.1 external).1, (current.ranges.1 external).2⟩),
      nativeWordOwns_cons registry.allocations _ _ current.ranges.2.1, current.ranges.2.2.1, current.ranges.2.2.2⟩⟩

@[expose] def nativeSetIteratorInitializedRegistry (registry : NativeSetRegistry V) (iterator object used : Nat) : NativeSetRegistry V :=
  { registry with heap := nativeSetIteratorInit registry.heap iterator object used }

theorem nativeSetIteratorInitializedRegistry_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (iterator object used : Nat) (protectedIterator : NativeSetIteratorProtected scratch registry iterator) :
    NativeGraphClientReady dummy objectValue scratch hash (nativeSetIteratorInitializedRegistry registry iterator object used) graph := by
  have heapValid := nativeSetIteratorInit_heap_valid registry.heap ready.heap iterator object used
  refine ⟨ready.allocations, heapValid, ready.scratchOwned, ⟨?_, ready.receivers.separated⟩, ready.graphValid, ready.graphReady, ready.binding⟩
  intro peer table state present
  have current := ready.receivers.fields peer table state present
  have regions := protectedIterator peer table state present
  have represented := nativeSetStoredWords_client_frame registry.heap _ dummy objectValue peer table state current.represented
    (nativeSetIteratorInit_frame registry.heap iterator object used _ regions.1.symm)
    (nativeSetIteratorInit_frame registry.heap iterator object used _ regions.2.1.symm)
  exact ⟨ready.allocations, heapValid, represented, current.storage, current.countMatch, current.allocation, current.metadata, current.ranges⟩

end LNF.Reducible
