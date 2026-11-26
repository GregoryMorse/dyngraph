module

public import LNF.Reducible.SourceNativeSetIteratorFields
public import LNF.Reducible.SourceNativeGraphBirthHistory

public section

/-! Primitive fresh iterator payload allocation precedes literal set_iter
client fields. Current set used is read twice in source order. Old receiver
fields/readiness and scratch ownership survive on the SAME heap. Py_INCREF,
type/GC initialization/tracking and allocator metadata are outside this client
allocation/field projection, not inferred from initialized iterator fields. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def NativeSetIteratorFresh (allocations : List NativeWordBuffer) (iterator : Nat) : Prop :=
  NativeWordBufferValid (nativeSetIteratorBuffer iterator) ∧
    ∀ owner, owner ∈ allocations → NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) owner

theorem nativeSetIteratorFresh_view (allocations : List NativeWordBuffer) (iterator : Nat)
    (fresh : NativeSetIteratorFresh allocations iterator) (view : NativeWordBuffer) (owned : NativeWordOwns allocations view) :
    NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) view := by
  obtain ⟨owner, live, subview⟩ := owned
  exact nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) subview (fresh.2 owner live)

@[expose] def nativeSetIteratorBornRegistry (registry : NativeSetRegistry V) (iterator object used : Nat) : NativeSetRegistry V :=
  ⟨nativeSetIteratorBuffer iterator :: registry.allocations,
    nativeSetIteratorInit (nativeWordAllocateHeap registry.heap (nativeSetIteratorBuffer iterator)) iterator object used, registry.records⟩

omit [DecidableEq V] in
theorem nativeSetIteratorBornRegistry_frame (registry : NativeSetRegistry V) (iterator object used : Nat)
    (fresh : NativeSetIteratorFresh registry.allocations iterator) (view : NativeWordBuffer) (owned : NativeWordOwns registry.allocations view) :
    NativeWordOwns (nativeSetIteratorBornRegistry registry iterator object used).allocations view ∧
      ∀ address, NativeWordMember view address → (nativeSetIteratorBornRegistry registry iterator object used).heap address = registry.heap address :=
  ⟨nativeWordOwns_cons registry.allocations _ _ owned, fun address member =>
    (nativeSetIteratorInit_frame _ iterator object used view (nativeSetIteratorFresh_view registry.allocations iterator fresh view owned) address member).trans
      (nativeWordAllocateHeap_owned_frame registry.allocations registry.heap _ view fresh.2 owned address member)⟩

omit [DecidableEq V] in
theorem nativeSetIteratorBornRegistry_receiver_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (registry : NativeSetRegistry V)
    (allocationsValid : NativeWordAllocationsValid registry.allocations) (heapValid : NativeWordHeapValid registry.heap)
    (iterator object used : Nat) (fresh : NativeSetIteratorFresh registry.allocations iterator)
    (peer table : Nat) (state : SourceSetStoredState V)
    (ready : NativeSetReceiverReady dummy objectValue peer scratch (nativeSetRegistryReceiver registry table state)) :
    NativeSetReceiverReady dummy objectValue peer scratch (nativeSetRegistryReceiver (nativeSetIteratorBornRegistry registry iterator object used) table state) := by
  have objectFrame := nativeSetIteratorBornRegistry_frame registry iterator object used fresh _ ready.storage.1
  have tableFrame := nativeSetIteratorBornRegistry_frame registry iterator object used fresh _ ready.storage.2.1
  exact ⟨nativeWordAllocationsValid_cons registry.allocations allocationsValid _ fresh.1 fresh.2,
    nativeSetIteratorInit_heap_valid _ (nativeWordAllocateHeap_valid registry.heap heapValid _) iterator object used,
    nativeSetStoredWords_client_frame registry.heap _ dummy objectValue peer table state ready.represented objectFrame.2 tableFrame.2,
    ⟨objectFrame.1, tableFrame.1, ready.storage.2.2⟩, ready.countMatch, ready.allocation, ready.metadata,
    ⟨(fun external => ⟨List.mem_cons_of_mem _ (ready.ranges.1 external).1, (ready.ranges.1 external).2⟩),
      nativeWordOwns_cons registry.allocations _ _ ready.ranges.2.1, ready.ranges.2.2.1, ready.ranges.2.2.2⟩⟩

theorem nativeSetIteratorBornRegistry_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (iterator object used : Nat) (fresh : NativeSetIteratorFresh registry.allocations iterator) :
    NativeGraphClientReady dummy objectValue scratch hash (nativeSetIteratorBornRegistry registry iterator object used) graph := by
  refine ⟨nativeWordAllocationsValid_cons registry.allocations ready.allocations _ fresh.1 fresh.2,
    nativeSetIteratorInit_heap_valid _ (nativeWordAllocateHeap_valid registry.heap ready.heap _) iterator object used,
    nativeWordOwns_cons registry.allocations _ _ ready.scratchOwned, ⟨?_, ready.receivers.separated⟩,
    ready.graphValid, ready.graphReady, ready.binding⟩
  intro peer table state present
  exact nativeSetIteratorBornRegistry_receiver_ready dummy objectValue scratch registry ready.allocations ready.heap iterator object used fresh peer table state
    (ready.receivers.fields peer table state present)

omit [DecidableEq V] in
theorem nativeSetIteratorBornRegistry_fields (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (registry : NativeSetRegistry V)
    (ready : NativeSetRegistryReady dummy objectValue scratch registry) (heapValid : NativeWordHeapValid registry.heap)
    (object table : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    (iterator : Nat) (fresh : NativeSetIteratorFresh registry.allocations iterator) :
    NativeWordAllocateStep registry.allocations registry.heap (nativeSetIteratorBuffer iterator)
      (nativeSetIteratorBornRegistry registry iterator object state.metadata.used).allocations (nativeWordAllocateHeap registry.heap (nativeSetIteratorBuffer iterator)) ∧
    NativeOwnedMemoryRun (nativeSetIteratorBornRegistry registry iterator object state.metadata.used).allocations
      (nativeSetIteratorInit_events iterator object state.metadata.used) (nativeWordAllocateHeap registry.heap (nativeSetIteratorBuffer iterator))
      (nativeSetIteratorBornRegistry registry iterator object state.metadata.used).heap ∧
    NativeSetIteratorWords (nativeSetIteratorBornRegistry registry iterator object state.metadata.used).heap iterator (nativeSetIteratorInitialFields object state.metadata.used) := by
  have current := ready.fields object table state present
  have objectValid := nativeWordOwns_valid registry.allocations current.allocationsValid _ current.storage.1
  have objectBound : object < 2 ^ 64 := by have bound := objectValid.2.2; change object + 200 < 2 ^ 64 at bound; omega
  have usedBound : state.metadata.used < 2 ^ 64 := heapValid _ _ current.represented.2.1
  have headerOwned := nativeWordOwns_subview registry.allocations _ _ current.storage.1 (nativeSetHeader_subview object)
  have separate := nativeSetIteratorFresh_view registry.allocations iterator fresh (nativeSetHeaderBuffer object) headerOwned
  have initialRead : NativeOwnedWordRead (nativeSetIteratorBuffer iterator :: registry.allocations)
      (nativeWordAllocateHeap registry.heap (nativeSetIteratorBuffer iterator)) (nativeSetHeaderBuffer object) 3 state.metadata.used :=
    ⟨nativeWordOwns_cons registry.allocations _ _ headerOwned, by change 3 < 8; decide,
      (nativeWordAllocateHeap_owned_frame registry.allocations registry.heap _ _ fresh.2 headerOwned _
        (nativeWordAddress_member _ 3 (by change 3 < 8; decide))).trans current.represented.2.1⟩
  exact ⟨.allocate registry.allocations registry.heap _ fresh.1 fresh.2,
    nativeSetIteratorInit_owned _ _ iterator object state.metadata.used (nativeWordOwns_fresh registry.allocations _) initialRead separate,
    nativeSetIteratorInit_words _ iterator object state.metadata.used objectBound usedBound⟩

@[expose] def NativeSetIteratorMallocProvenance (malloc : NativeSetRegistry V → Option Nat) : Prop :=
  ∀ registry, NativeWordAllocationsValid registry.allocations → ∀ iterator, malloc registry = some iterator → NativeSetIteratorFresh registry.allocations iterator

inductive NativeSetIteratorCreate (malloc : NativeSetRegistry V → Option Nat) (object used : Nat) :
    NativeSetRegistry V → Option Nat → NativeSetRegistry V → Prop where
  | error (registry : NativeSetRegistry V) : malloc registry = none → NativeSetIteratorCreate malloc object used registry none registry
  | created (registry : NativeSetRegistry V) (iterator : Nat) : malloc registry = some iterator → NativeSetIteratorFresh registry.allocations iterator →
      NativeSetIteratorCreate malloc object used registry (some iterator) (nativeSetIteratorBornRegistry registry iterator object used)

theorem nativeSetIteratorCreate_exists (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (object table : Nat) (state : SourceSetStoredState V) (present : registry.records object = some (table, state))
    (malloc : NativeSetRegistry V → Option Nat) (valid : NativeSetIteratorMallocProvenance malloc) :
    ∃ answer after, NativeSetIteratorCreate malloc object state.metadata.used registry answer after ∧
      NativeGraphClientReady dummy objectValue scratch hash after graph ∧
      (∀ iterator, answer = some iterator → NativeWordOwns after.allocations (nativeSetIteratorBuffer iterator) ∧
        NativeSetIteratorWords after.heap iterator (nativeSetIteratorInitialFields object state.metadata.used)) := by
  cases response : malloc registry with
  | none => exact ⟨none, registry, .error registry response, ready, by intro iterator impossible; cases impossible⟩
  | some iterator =>
    have fresh := valid registry ready.allocations iterator response
    have fields := (nativeSetIteratorBornRegistry_fields dummy objectValue scratch registry ready.receivers ready.heap object table state present iterator fresh).2.2
    exact ⟨some iterator, _, .created registry iterator response fresh, nativeSetIteratorBornRegistry_ready dummy objectValue scratch hash registry graph ready iterator object state.metadata.used fresh,
      by intro observed same; cases same; exact ⟨nativeWordOwns_fresh registry.allocations _, fields⟩⟩

end LNF.Reducible
