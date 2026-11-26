module

public import LNF.NativeGCUntrack
public import LNF.Reducible.SourceNativeGraphIteratorHeaderRow

public section

/-! Actual iterator GC allocation prefix owns eight words at malloc's GC base;
six-word iterator and two-word header/prefix are borrowed views. Prefix writes
zero next/prev BEFORE the generation-count update and possible collection.
That pending byte/control/callback phase is not silently skipped or certified. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeGCIterator_allocation_subview (gcBase : Nat) :
    NativeWordSubview (nativeSetIteratorBuffer (nativeGCObjectAddress gcBase)) (nativeGCAllocationBuffer gcBase 6) :=
  nativeGCObject_allocation_subview gcBase 6

theorem nativeGCIterator_header_subview (gcBase : Nat) :
    NativeWordSubview (nativeObjectHeaderBuffer (nativeGCObjectAddress gcBase)) (nativeGCAllocationBuffer gcBase 6) :=
  nativeWordSubview_trans _ _ _ (nativeObjectHeaderBuffer_iterator_subview _) (nativeGCIterator_allocation_subview gcBase)

theorem nativeGCIterator_size_guard : (48 : Nat) ≤ 2 ^ 63 - 1 - 16 ∧ 16 + 48 = 64 := by decide

@[expose] def NativeGCIteratorFresh (allocations : List NativeWordBuffer) (gcBase : Nat) : Prop :=
  NativeWordBufferValid (nativeGCAllocationBuffer gcBase 6) ∧
    ∀ owner, owner ∈ allocations → NativeWordBuffersDisjoint (nativeGCAllocationBuffer gcBase 6) owner

theorem nativeGCIteratorFresh_view (allocations : List NativeWordBuffer) (gcBase : Nat)
    (fresh : NativeGCIteratorFresh allocations gcBase) (view : NativeWordBuffer) (owned : NativeWordOwns allocations view) :
    NativeWordBuffersDisjoint (nativeGCAllocationBuffer gcBase 6) view := by
  obtain ⟨owner, live, subview⟩ := owned
  exact nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) subview (fresh.2 owner live)

@[expose] def nativeGCIteratorPrefixRegistry (registry : NativeSetRegistry V) (gcBase : Nat) : NativeSetRegistry V :=
  ⟨nativeGCAllocationBuffer gcBase 6 :: registry.allocations,
    nativeGCPrefixInit (nativeWordAllocateHeap registry.heap (nativeGCAllocationBuffer gcBase 6)) gcBase, registry.records⟩

omit [DecidableEq V] in
theorem nativeGCIteratorPrefixRegistry_frame (registry : NativeSetRegistry V) (gcBase : Nat) (fresh : NativeGCIteratorFresh registry.allocations gcBase)
    (view : NativeWordBuffer) (owned : NativeWordOwns registry.allocations view) :
    NativeWordOwns (nativeGCIteratorPrefixRegistry registry gcBase).allocations view ∧
      ∀ address, NativeWordMember view address → (nativeGCIteratorPrefixRegistry registry gcBase).heap address = registry.heap address := by
  have separate := nativeWordSubview_disjoint _ _ _ _ (nativeGCPrefixBuffer_allocation_subview gcBase 6) (nativeWordSubview_refl _)
    (nativeGCIteratorFresh_view registry.allocations gcBase fresh view owned)
  exact ⟨nativeWordOwns_cons registry.allocations _ _ owned, fun address member =>
    (nativeGCPrefixInit_frame _ gcBase view separate address member).trans
      (nativeWordAllocateHeap_owned_frame registry.allocations registry.heap _ view fresh.2 owned address member)⟩

omit [DecidableEq V] in
theorem nativeGCIteratorPrefixRegistry_memory (registry : NativeSetRegistry V) (gcBase : Nat) (fresh : NativeGCIteratorFresh registry.allocations gcBase) :
    NativeWordAllocateStep registry.allocations registry.heap (nativeGCAllocationBuffer gcBase 6)
      (nativeGCIteratorPrefixRegistry registry gcBase).allocations (nativeWordAllocateHeap registry.heap (nativeGCAllocationBuffer gcBase 6)) ∧
    NativeOwnedMemoryRun (nativeGCIteratorPrefixRegistry registry gcBase).allocations
      [.write (.store (nativeGCPrefixBuffer gcBase) 0 0), .write (.store (nativeGCPrefixBuffer gcBase) 1 0)]
      (nativeWordAllocateHeap registry.heap (nativeGCAllocationBuffer gcBase 6)) (nativeGCIteratorPrefixRegistry registry gcBase).heap ∧
    NativeGCWords (nativeGCIteratorPrefixRegistry registry gcBase).heap gcBase 0 0 ∧
    NativeWordOwns (nativeGCIteratorPrefixRegistry registry gcBase).allocations (nativeSetIteratorBuffer (nativeGCObjectAddress gcBase)) :=
  ⟨.allocate registry.allocations registry.heap _ fresh.1 fresh.2,
    nativeGCPrefixInit_memory _ _ gcBase (nativeWordOwns_subview _ _ _ (nativeWordOwns_fresh registry.allocations _) (nativeGCPrefixBuffer_allocation_subview gcBase 6)),
    nativeGCPrefixInit_words _ gcBase,
    nativeWordOwns_subview _ _ _ (nativeWordOwns_fresh registry.allocations _) (nativeGCIterator_allocation_subview gcBase)⟩

theorem nativeGCIteratorPrefixRegistry_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (gcBase : Nat) (fresh : NativeGCIteratorFresh registry.allocations gcBase) :
    NativeGraphClientReady dummy objectValue scratch hash (nativeGCIteratorPrefixRegistry registry gcBase) graph := by
  have memory := nativeGCIteratorPrefixRegistry_memory registry gcBase fresh
  have allocatedValid := nativeWordAllocateStep_valid memory.1 ready.allocations ready.heap
  have heapValid := nativeOwnedMemoryRun_heap_valid _ allocatedValid.1 memory.2.1 allocatedValid.2
  refine ⟨allocatedValid.1, heapValid, nativeWordOwns_cons registry.allocations _ _ ready.scratchOwned,
    ⟨?_, ready.receivers.separated⟩, ready.graphValid, ready.graphReady, ready.binding⟩
  intro object table state present
  have current := ready.receivers.fields object table state present
  have objectFrame := nativeGCIteratorPrefixRegistry_frame registry gcBase fresh _ current.storage.1
  have tableFrame := nativeGCIteratorPrefixRegistry_frame registry gcBase fresh _ current.storage.2.1
  exact ⟨allocatedValid.1, heapValid,
    nativeSetStoredWords_client_frame registry.heap _ dummy objectValue object table state current.represented objectFrame.2 tableFrame.2,
    ⟨objectFrame.1, tableFrame.1, current.storage.2.2⟩, current.countMatch, current.allocation, current.metadata,
    ⟨(fun external => ⟨List.mem_cons_of_mem _ (current.ranges.1 external).1, (current.ranges.1 external).2⟩),
      nativeWordOwns_cons registry.allocations _ _ current.ranges.2.1, current.ranges.2.2.1, current.ranges.2.2.2⟩⟩

theorem nativeGCIteratorPrefixRegistry_protected (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (gcBase : Nat) (fresh : NativeGCIteratorFresh registry.allocations gcBase) :
    NativeSetIteratorProtected scratch (nativeGCIteratorPrefixRegistry registry gcBase) (nativeGCObjectAddress gcBase) := by
  intro object table state present
  have current := ready.receivers.fields object table state present
  have objectSeparate := nativeGCIteratorFresh_view registry.allocations gcBase fresh _ current.storage.1
  have tableSeparate := nativeGCIteratorFresh_view registry.allocations gcBase fresh _ current.storage.2.1
  have scratchSeparate := nativeGCIteratorFresh_view registry.allocations gcBase fresh _ ready.scratchOwned
  exact ⟨(nativeWordSubview_disjoint _ _ _ _ (nativeGCIterator_allocation_subview gcBase) (nativeWordSubview_refl _) objectSeparate).symm,
    (nativeWordSubview_disjoint _ _ _ _ (nativeGCIterator_allocation_subview gcBase) (nativeWordSubview_refl _) tableSeparate).symm,
    (nativeWordSubview_disjoint _ _ _ _ (nativeGCIterator_allocation_subview gcBase) (nativeWordSubview_refl _) scratchSeparate).symm⟩

@[expose] def NativeGCIteratorMallocProvenance (malloc : NativeSetRegistry V → Nat → Option Nat) : Prop :=
  ∀ registry, NativeWordAllocationsValid registry.allocations → ∀ gcBase, malloc registry 64 = some gcBase → NativeGCIteratorFresh registry.allocations gcBase

inductive NativeGCIteratorAllocationPrefixRun (malloc : NativeSetRegistry V → Nat → Option Nat) :
    NativeSetRegistry V → Option Nat → NativeSetRegistry V → List NativeOwnedMemoryEvent → Prop where
  | error (registry : NativeSetRegistry V) : malloc registry 64 = none → NativeGCIteratorAllocationPrefixRun malloc registry none registry []
  | allocated (registry : NativeSetRegistry V) (gcBase : Nat) : malloc registry 64 = some gcBase → NativeGCIteratorFresh registry.allocations gcBase →
      NativeGCIteratorAllocationPrefixRun malloc registry (some (nativeGCObjectAddress gcBase)) (nativeGCIteratorPrefixRegistry registry gcBase)
        [.write (.store (nativeGCPrefixBuffer gcBase) 0 0), .write (.store (nativeGCPrefixBuffer gcBase) 1 0)]

omit [DecidableEq V] in
theorem nativeGCIteratorAllocationPrefixRun_exists (malloc : NativeSetRegistry V → Nat → Option Nat) (provenance : NativeGCIteratorMallocProvenance malloc)
    (registry : NativeSetRegistry V) (valid : NativeWordAllocationsValid registry.allocations) :
    ∃ answer after events, NativeGCIteratorAllocationPrefixRun malloc registry answer after events := by
  cases response : malloc registry 64 with
  | none => exact ⟨none, registry, [], .error registry response⟩
  | some gcBase => exact ⟨_, _, _, .allocated registry gcBase response (provenance registry valid gcBase response)⟩

theorem nativeGCIteratorAllocationPrefixRun_post (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (malloc : NativeSetRegistry V → Nat → Option Nat) {answer : Option Nat} {after : NativeSetRegistry V} {events : List NativeOwnedMemoryEvent}
    (run : NativeGCIteratorAllocationPrefixRun malloc registry answer after events) :
    NativeGraphClientReady dummy objectValue scratch hash after graph ∧ after.records = registry.records ∧
      events.length = (if answer.isSome then 2 else 0) ∧
      (∀ iterator, answer = some iterator → ∃ gcBase, iterator = nativeGCObjectAddress gcBase ∧
        nativeGCAllocationBuffer gcBase 6 ∈ after.allocations ∧ NativeGCWords after.heap gcBase 0 0 ∧
        NativeWordOwns after.allocations (nativeSetIteratorBuffer iterator) ∧ NativeSetIteratorProtected scratch after iterator) := by
  cases run with
  | error => exact ⟨ready, rfl, rfl, by intro iterator impossible; cases impossible⟩
  | allocated gcBase response fresh =>
    have memory := nativeGCIteratorPrefixRegistry_memory registry gcBase fresh
    exact ⟨nativeGCIteratorPrefixRegistry_ready dummy objectValue scratch hash registry graph ready gcBase fresh, rfl, rfl,
      by intro iterator same; cases same; exact ⟨gcBase, rfl, List.mem_cons_self, memory.2.2.1, memory.2.2.2,
        nativeGCIteratorPrefixRegistry_protected dummy objectValue scratch hash registry graph ready gcBase fresh⟩⟩

end LNF.Reducible
