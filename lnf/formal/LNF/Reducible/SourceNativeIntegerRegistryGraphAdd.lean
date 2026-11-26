module

public import LNF.Reducible.SourceNativeIntegerRegistryAdd

public section

/-! The SAME registry-preserving native add updates the ordinary graph
receiver record and exact membership; unique references frame other logical
receivers. Physical dictionary/method/interpreter control is not asserted. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativePinnedIntegerRegistryGraphAdd_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters)
    (state : SourceSetStoredState Int) (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (bank : NativeIntegerRegistryBank allocations heap p state.array.entries scratch longHashSymbol pool) (selected : pool p.queryPointer)
    (room : ∀ pointer, pool pointer → p.counts pointer + 1 < 2 ^ 63)
    (represented : NativeSetStoredWords (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.object p.table state)
    (storage : NativeSetStorage allocations p.object p.table state.array.entries.length) (bits : p.tableBits = state.array.tableBits)
    (dummyPositive : 0 < p.dummy) (dummyBound : p.dummy < 2 ^ 64) (queryNotDummy : p.queryPointer ≠ p.dummy)
    (malloc : Nat → Option Nat) (provenance : NativeSetMallocProvenance allocations malloc)
    (ready : NativeSetCallReady allocations p.object p.table state.array.entries.length scratch)
    (graph : SourceGraphSetState Int) (role : Bool) (node : Int) (record : SourceSetObjectRecord Int)
    (reference : graph.refs role node = some p.object) (found : graph.store p.object = some record)
    (recordReady : record.outcome = .finished state)
    (recordValid : SourceSetObjectRecordValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue heap) record)
    (unique : SourceGraphSetRefsUnique graph) :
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
      SourceGraphSetStep 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue heap)
        (.call role node ⟨true, nativeLongDecodedValue heap p.queryPointer, p.queryPointer, malloc⟩) graph
        (sourceGraphSetWrite graph p.object (sourceSetObjectCallRecord record ⟨true, nativeLongDecodedValue heap p.queryPointer, p.queryPointer, malloc⟩ state result.state outcome cost))
        (sourceSetMethodFailed true outcome) ∧
      SourceSetObjectRecordValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue after)
        (sourceSetObjectCallRecord record ⟨true, nativeLongDecodedValue heap p.queryPointer, p.queryPointer, malloc⟩ state result.state outcome cost) ∧
      (∀ key, key ∈ sourceGraphSetKeys (sourceGraphSetWrite graph p.object (sourceSetObjectCallRecord record ⟨true, nativeLongDecodedValue heap p.queryPointer, p.queryPointer, malloc⟩ state result.state outcome cost)) role node ↔
        key = nativeLongDecodedValue heap p.queryPointer ∨ key ∈ sourceGraphSetKeys graph role node) ∧
      (∀ otherRole otherNode, (otherRole, otherNode) ≠ (role, node) →
        sourceGraphSetKeys (sourceGraphSetWrite graph p.object (sourceSetObjectCallRecord record ⟨true, nativeLongDecodedValue heap p.queryPointer, p.queryPointer, malloc⟩ state result.state outcome cost)) otherRole otherNode =
          sourceGraphSetKeys graph otherRole otherNode) ∧
      (∀ branch, outcome = some branch → SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue after) result.state.array) ∧
      cost.lookupRounds ≤ 13 + state.array.entries.length ∧ cost.lookupPositions.length ≤ 10 * (13 + state.array.entries.length) ∧
      cost.equalityCalls ≤ cost.lookupPositions.length ∧ cost.resizeScans ≤ state.array.entries.length ∧
      cost.resizeRounds ≤ (state.metadata.used + 1) * (13 + (pythonSetAllocationSize (sourceSetStoredMinimum state)).1) ∧
      cost.resizeSlots ≤ (state.metadata.used + 1) * (10 * (13 + (pythonSetAllocationSize (sourceSetStoredMinimum state)).1)) := by
  have before := recordValid.2 state recordReady
  obtain ⟨outcome, result, after, addEvents, cost, answer, probeEvents, hashEvents, provider, hashMemory, hashExact, hashBound,
      probe, source, packet, post, frame, owners, retained, tableGeometry, afterBank, clients, membership, normal,
      rounds, positions, comparisons, scans, resizeRounds, slots⟩ :=
    nativePinnedIntegerRegistryAdd_exists allocations valid heap heapValid p state scratch longHashSymbol pool bank selected room represented storage before.1 before.2 bits
      dummyPositive dummyBound queryNotDummy malloc provenance ready
  have step := SourceGraphSetStep.call (elementBytes := 16) (hash := pythonLongHash) (hashWord := nativeSetHashWord64)
    (objectValue := nativeLongDecodedValue heap) graph role node p.object record
    ⟨true, nativeLongDecodedValue heap p.queryPointer, p.queryPointer, malloc⟩ state result.state outcome cost reference found recordReady rfl source
  have currentRecord := nativePinnedIntegerStoredAddCurrentPost_record_valid heap after (nativeIntegerHashedParameters heap p) scratch (p.counts p.queryPointer) outcome result
    post pythonLongHash malloc state cost source record recordValid recordReady
  have targetMembership (key : Int) :
      key ∈ sourceGraphSetKeys (sourceGraphSetWrite graph p.object (sourceSetObjectCallRecord record ⟨true, nativeLongDecodedValue heap p.queryPointer, p.queryPointer, malloc⟩ state result.state outcome cost)) role node ↔
        key = nativeLongDecodedValue heap p.queryPointer ∨ key ∈ sourceGraphSetKeys graph role node := by
    rw [sourceGraphSetKeys_write _ role node _ _ reference,
      nativePinnedIntegerStoredAdd_record_returned record heap p malloc state result.state outcome cost,
      sourceGraphSetKeys_receiver graph role node p.object record reference found, recordReady]
    exact membership key
  exact ⟨outcome, result, after, addEvents, cost, answer, probeEvents, hashEvents, provider, hashMemory, hashExact, hashBound, probe, source, packet,
    post, frame, owners, retained, tableGeometry, afterBank, clients, step, currentRecord, targetMembership,
    fun otherRole otherNode different => sourceGraphSetStep_call_frame 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue heap) step unique otherRole otherNode different,
    normal, rounds, positions, comparisons, scans, resizeRounds, slots⟩

end LNF.Reducible
