module

public import LNF.Reducible.SourceNativeIntegerReferencePopulation

public section

/-! The ordinary initial count/owning-slot representation constructs the
SAME actual add and preserves the complete fixed ownership slice. Initial
and current signed increment room derive from initialized distinct live words,
not a scalar reserve premise. Full external interpreter enumeration remains
an entry representation obligation, not an asserted installed observation. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativePinnedIntegerPopulationAdd_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters)
    (state : SourceSetStoredState Int) (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (bank : NativeIntegerRegistryBank allocations heap p state.array.entries scratch longHashSymbol pool) (selected : pool p.queryPointer)
    (external : List (Nat × Nat)) (externalFields : NativeReferenceSlots allocations heap external)
    (externalGeometry : NativeIntegerExternalReferenceGeometry p state.array.entries scratch pool external)
    (referenceMatching : NativeIntegerReferenceMatches pool p.counts external state.array.entries)
    (represented : NativeSetStoredWords (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.object p.table state)
    (storage : NativeSetStorage allocations p.object p.table state.array.entries.length) (counts : SourceSetStoredMatches state)
    (arrayValid : SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue heap) state.array)
    (bits : p.tableBits = state.array.tableBits) (dummyPositive : 0 < p.dummy) (dummyBound : p.dummy < 2 ^ 64)
    (queryNotDummy : p.queryPointer ≠ p.dummy) (malloc : Nat → Option Nat) (provenance : NativeSetMallocProvenance allocations malloc)
    (ready : NativeSetCallReady allocations p.object p.table state.array.entries.length scratch) :
    ∃ outcome result after addEvents cost answer probeEvents hashEvents,
      NativeIntegerHashProviderRun allocations heap p longHashSymbol (nativeIntegerHashedParameters heap p).hash hashEvents ∧
      NativeOwnedByteRun allocations hashEvents heap heap ∧
      hashEvents.length = 4 + pythonLongHashReadCount (p.sizes p.queryPointer) (p.digits p.queryPointer) ∧
      hashEvents.length ≤ 7 + (p.sizes p.queryPointer).natAbs ∧
      NativeIntegerAddQueryProbeRun allocations heap (nativeIntegerHashedParameters heap p) state.array.entries (p.counts p.queryPointer)
        answer cost.lookupPositions cost.lookupRounds cost.equalityCalls probeEvents ∧
      SourceSetStoredCallRun 16 pythonLongHash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state outcome result.state cost ∧
      NativeAtomicByteRun allocations heap (hashEvents.map nativeAtomicScalarEvent ++ addEvents) result.allocations after ∧
      NativePinnedIntegerStoredAddCurrentPost heap after (nativeIntegerHashedParameters heap p) scratch (p.counts p.queryPointer) outcome result ∧
      NativeIntegerAddProtectedFrame allocations result.allocations heap after (nativeIntegerHashedParameters heap p) state.array.entries scratch ∧
      NativeIntegerPayloadOwners result.allocations (nativeIntegerHashedParameters heap p) state.array.entries ∧
      NativeIntegerRetainedOwners allocations result.allocations (nativeIntegerHashedParameters heap p) state.array.entries ∧
      NativeSetCurrentTableGeometry allocations p.object p.table state.array.entries.length result ∧
      NativeIntegerRegistryBank result.allocations after
        (nativeIntegerNextProbeParameters after (nativeIntegerHashedParameters heap p) (p.counts p.queryPointer) outcome result)
        result.state.array.entries scratch longHashSymbol pool ∧
      (∀ pointer, pool pointer → NativeIntegerCurrentHashClient result.allocations heap after (nativeIntegerHashedParameters heap p) pointer longHashSymbol) ∧
      NativeReferenceSlots result.allocations after external ∧
      NativeIntegerExternalReferenceGeometry
        (nativeIntegerNextProbeParameters after (nativeIntegerHashedParameters heap p) (p.counts p.queryPointer) outcome result)
        result.state.array.entries scratch pool external ∧
      NativeIntegerReferenceMatches pool
        (nativeIntegerNextProbeParameters after (nativeIntegerHashedParameters heap p) (p.counts p.queryPointer) outcome result).counts
        external result.state.array.entries ∧
      (∀ pointer, pool pointer →
        (nativeIntegerNextProbeParameters after (nativeIntegerHashedParameters heap p) (p.counts p.queryPointer) outcome result).counts pointer + 2 < 2 ^ 63) ∧
      (∀ key, key ∈ sourceSetProbeKeys result.state.array.entries ↔ key = nativeLongDecodedValue heap p.queryPointer ∨ key ∈ sourceSetProbeKeys state.array.entries) ∧
      (∀ branch, outcome = some branch → SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue after) result.state.array) ∧
      cost.lookupRounds ≤ 13 + state.array.entries.length ∧ cost.lookupPositions.length ≤ 10 * (13 + state.array.entries.length) ∧
      cost.equalityCalls ≤ cost.lookupPositions.length ∧ cost.resizeScans ≤ state.array.entries.length ∧
      cost.resizeRounds ≤ (state.metadata.used + 1) * (13 + (pythonSetAllocationSize (sourceSetStoredMinimum state)).1) ∧
      cost.resizeSlots ≤ (state.metadata.used + 1) * (10 * (13 + (pythonSetAllocationSize (sourceSetStoredMinimum state)).1)) := by
  have initialRoom := nativeIntegerReferenceMatches_room allocations valid heap heapValid p state.array.entries pool external externalFields
    represented.2.2.2.2.1 storage.2.1 externalGeometry.tableSeparate referenceMatching
  have room (pointer : Nat) (present : pool pointer) : p.counts pointer + 1 < 2 ^ 63 := by
    have bound := initialRoom pointer present; omega
  obtain ⟨outcome, result, after, addEvents, cost, answer, probeEvents, hashEvents, provider, hashMemory, hashExact, hashBound,
      probe, source, packet, post, frame, owners, retained, tableGeometry, afterBank, clients, membership, normal,
      rounds, positions, comparisons, scans, resizeRounds, slots⟩ :=
    nativePinnedIntegerRegistryAdd_exists allocations valid heap heapValid p state scratch longHashSymbol pool bank selected room represented storage counts arrayValid bits
      dummyPositive dummyBound queryNotDummy malloc provenance ready
  let hashed := nativeIntegerHashedParameters heap p
  let next := nativeIntegerNextProbeParameters after hashed (p.counts p.queryPointer) outcome result
  have hashedGeometry : NativeIntegerExternalReferenceGeometry hashed state.array.entries scratch pool external :=
    ⟨externalGeometry.objectSeparate, externalGeometry.tableSeparate, externalGeometry.scratchSeparate, externalGeometry.counters⟩
  have currentExternal := nativeIntegerStoredAdd_external_references allocations valid heap after hashed state.array.entries scratch longHashSymbol pool external
    selected externalFields hashedGeometry outcome result frame tableGeometry
  have currentMatching : NativeIntegerReferenceMatches pool next.counts external result.state.array.entries :=
    nativeIntegerReferenceMatches_source_add hashed pool external (nativeLongDecodedValue heap p.queryPointer) pythonLongHash nativeSetHashWord64 malloc
      source arrayValid.1 referenceMatching
  have currentWords : NativeSetTableWords (nativeAlignedByteWordHeap after) next.dummy (nativeLongDecodedValue after) next.table result.state.array.entries := by
    rw [post.matching]; exact post.represented.2.2.2.2.1
  have currentRoom := nativeIntegerReferenceMatches_room result.allocations post.allocationsValid after post.byteValid next result.state.array.entries pool external
    currentExternal.1 currentWords post.storage.2.1 currentExternal.2.tableSeparate currentMatching
  exact ⟨outcome, result, after, addEvents, cost, answer, probeEvents, hashEvents, provider, hashMemory, hashExact, hashBound, probe, source, packet,
    post, frame, owners, retained, tableGeometry, afterBank, clients, currentExternal.1, currentExternal.2, currentMatching, currentRoom,
    membership, normal, rounds, positions, comparisons, scans, resizeRounds, slots⟩

end LNF.Reducible
