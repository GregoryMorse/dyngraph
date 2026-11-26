module

public import LNF.Reducible.SourceNativeGCByteControlFrame

public section

/-! SAME primitive malloc response, whole GC byte allocation, zero-prefix
stores, generation increment and lazy guard share their actual byte heaps.
NULL stops before error construction; successful TRUE stops before collector
effects. Neither pending handoff is a completed GC_New/native return. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive NativeGCIteratorBytePrologueRun (malloc : NativeSetRegistry V → Nat → Option Nat)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) :
    NativeSetRegistry V → NativeByteHeap → Option Nat → NativeSetRegistry V → NativeByteHeap → Option Bool → List NativeByteMemoryEvent → Prop where
  | error (registry : NativeSetRegistry V) (heap : NativeByteHeap) :
      NativeGCIteratorBytePrefixRun malloc registry heap none registry heap [] →
      NativeGCIteratorBytePrologueRun malloc addresses values registry heap none registry heap none []
  | allocated {registry prefixed : NativeSetRegistry V} {heap prefixedHeap afterHeap : NativeByteHeap} {iterator : Nat}
      {prefixEvents controlEvents : List NativeByteMemoryEvent} {collect : Bool} :
      NativeGCIteratorBytePrefixRun malloc registry heap (some iterator) prefixed prefixedHeap prefixEvents →
      NativeGCAllocationControlRun prefixed.allocations prefixedHeap addresses values collect afterHeap controlEvents →
      NativeGCIteratorBytePrologueRun malloc addresses values registry heap (some iterator)
        (nativeSetIteratorAfterRegistry prefixed (nativeAlignedByteWordHeap afterHeap)) afterHeap (some collect) (prefixEvents ++ controlEvents)

omit [DecidableEq V] in
theorem nativeGCIteratorBytePrologueRun_exists (malloc : NativeSetRegistry V → Nat → Option Nat) (provenance : NativeGCIteratorMallocProvenance malloc)
    (registry : NativeSetRegistry V) (heap : NativeByteHeap) (matching : registry.heap = nativeAlignedByteWordHeap heap)
    (valid : NativeWordAllocationsValid registry.allocations) (addresses : NativeGCControlAddresses) (values : NativeGCControlValues)
    (fields : NativeGCControlFields registry.allocations heap addresses values) (separate : NativeGCCountSeparated addresses)
    (bounded : values.count + 1 < 2 ^ 31) :
    ∃ answer after afterHeap collect events, NativeGCIteratorBytePrologueRun malloc addresses values registry heap answer after afterHeap collect events := by
  obtain ⟨answer, prefixed, prefixedHeap, prefixEvents, initial⟩ := nativeGCIteratorBytePrefixRun_exists malloc provenance registry heap matching valid
  cases initial with
  | error matching response => exact ⟨none, registry, heap, none, [], .error registry heap (.error registry heap matching response)⟩
  | allocated gcBase matching response fresh =>
    have updatedFields := nativeGCBytePrefixHeap_control_fields registry heap gcBase fresh addresses values fields
    obtain ⟨collect, afterHeap, controlEvents, control⟩ := nativeGCAllocationControlRun_exists _ _ addresses values updatedFields separate bounded
    exact ⟨_, _, afterHeap, some collect, _, .allocated (.allocated registry heap gcBase matching response fresh) control⟩

theorem nativeGCIteratorBytePrologueRun_post (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (heap : NativeByteHeap) (valid : NativeByteHeapValid heap) (malloc : NativeSetRegistry V → Nat → Option Nat)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues) (protectedCount : NativeGCCountClientProtected scratch registry addresses)
    {answer : Option Nat} {after : NativeSetRegistry V} {afterHeap : NativeByteHeap} {collect : Option Bool} {events : List NativeByteMemoryEvent}
    (run : NativeGCIteratorBytePrologueRun malloc addresses values registry heap answer after afterHeap collect events) :
    NativeGraphClientReady dummy objectValue scratch hash after graph ∧ after.heap = nativeAlignedByteWordHeap afterHeap ∧
      after.records = registry.records ∧ events.length ≤ 10 ∧
      (∀ requested, collect = some requested → (requested = true ↔ nativeGCCollectionRequested { values with count := values.count + 1 }) ∧
        nativeByteLoadLE afterHeap addresses.count 4 = some (values.count + 1)) := by
  cases run with
  | error registry initial =>
    have projected := nativeGCIteratorBytePrefixRun_project malloc initial
    exact ⟨ready, projected.2.1, rfl, by decide, by intro requested impossible; cases impossible⟩
  | allocated initial control =>
    rename_i prefixed prefixedHeap iterator prefixEvents controlEvents collect
    obtain ⟨wordEvents, wordRun⟩ := (nativeGCIteratorBytePrefixRun_project malloc initial).1
    have projected := nativeGCIteratorBytePrefixRun_project malloc initial
    have prefixPost := nativeGCIteratorAllocationPrefixRun_post dummy objectValue scratch hash registry graph ready malloc wordRun
    have byteValid : NativeByteHeapValid prefixedHeap := by
      cases initial with
      | allocated gcBase matching response fresh => exact nativeGCBytePrefixHeap_valid heap valid gcBase
    have protectedPrefix : NativeGCCountClientProtected scratch prefixed addresses := by
      unfold NativeGCCountClientProtected at protectedCount ⊢
      rw [prefixPost.2.1]
      exact protectedCount
    have continuing := nativeGCAllocationControlRun_registry_ready dummy objectValue scratch hash _ graph prefixPost.1 _ projected.2.1 byteValid addresses values control protectedPrefix
    have decision := nativeGCAllocationControlRun_decision _ _ addresses values control
    exact ⟨continuing, rfl, prefixPost.2.1,
      by simp only [List.length_append]; have length := projected.2.2; simp only [Option.isSome_some, ite_true] at length; omega,
      by intro requested same; cases same; exact ⟨decision.1, decision.2.1⟩⟩

omit [DecidableEq V] in
theorem nativeGCIteratorBytePrologueRun_memory (malloc : NativeSetRegistry V → Nat → Option Nat)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues)
    {registry after : NativeSetRegistry V} {heap afterHeap : NativeByteHeap} {iterator : Nat} {collect : Option Bool} {events : List NativeByteMemoryEvent}
    (run : NativeGCIteratorBytePrologueRun malloc addresses values registry heap (some iterator) after afterHeap collect events) :
    ∃ owner allocatedHeap,
      NativeByteAllocateStep registry.allocations heap owner after.allocations allocatedHeap ∧
      NativeOwnedByteRun after.allocations events allocatedHeap afterHeap := by
  cases run with
  | allocated initial control =>
    cases initial with
    | allocated gcBase matching response fresh =>
      have memory := nativeGCBytePrefixHeap_memory registry heap gcBase fresh
      exact ⟨_, _, memory.1, nativeOwnedByteRun_append _ memory.2 (nativeGCAllocationControlRun_memory _ _ addresses values control)⟩

omit [DecidableEq V] in
theorem nativeGCIteratorBytePrologueRun_gc_owner_prefix (malloc : NativeSetRegistry V → Nat → Option Nat)
    (addresses : NativeGCControlAddresses) (values : NativeGCControlValues)
    {registry after : NativeSetRegistry V} {heap afterHeap : NativeByteHeap} {iterator : Nat} {collect : Option Bool} {events : List NativeByteMemoryEvent}
    (countOwned : NativeByteOwns registry.allocations ⟨addresses.count, 4⟩)
    (run : NativeGCIteratorBytePrologueRun malloc addresses values registry heap (some iterator) after afterHeap collect events) :
    ∃ gcBase, iterator = nativeGCObjectAddress gcBase ∧ nativeGCAllocationBuffer gcBase 6 ∈ after.allocations ∧
      NativeGCWords after.heap gcBase 0 0 ∧ NativeWordOwns after.allocations (nativeSetIteratorBuffer iterator) := by
  cases run with
  | allocated initial control =>
    cases initial with
    | allocated gcBase matching response fresh =>
      have disjoint := nativeByteOwns_fresh_disjoint registry.allocations (nativeGCAllocationBuffer gcBase 6) fresh.2 _ countOwned
      have separate : NativeByteBuffersDisjoint ⟨addresses.count, 4⟩ ⟨gcBase, 8 * (nativeGCAllocationBuffer gcBase 6).words⟩ := by
        change gcBase + 8 * (2 + 6) ≤ addresses.count ∨ addresses.count + 4 ≤ gcBase at disjoint
        change addresses.count + 4 ≤ gcBase ∨ gcBase + 8 * (2 + 6) ≤ addresses.count
        omega
      have words : NativeGCWords (nativeAlignedByteWordHeap (nativeGCBytePrefixHeap heap gcBase)) gcBase 0 0 := by
        rw [nativeGCBytePrefixHeap_projection heap gcBase fresh.1.2.1]
        exact nativeGCPrefixInit_words _ gcBase
      have first := nativeGCAllocationControlRun_aligned_frame _ _ addresses values control (nativeGCAllocationBuffer gcBase 6) separate gcBase
        (nativeWordAddress_member _ 0 (by change 0 < 2 + 6; decide))
      have second := nativeGCAllocationControlRun_aligned_frame _ _ addresses values control (nativeGCAllocationBuffer gcBase 6) separate (gcBase + 8)
        (nativeWordAddress_member _ 1 (by change 1 < 2 + 6; decide))
      exact ⟨gcBase, rfl, List.mem_cons_self, ⟨first.trans words.1, second.trans words.2⟩,
        nativeWordOwns_subview _ _ _ (nativeWordOwns_fresh registry.allocations _) (nativeGCIterator_allocation_subview gcBase)⟩

end LNF.Reducible
