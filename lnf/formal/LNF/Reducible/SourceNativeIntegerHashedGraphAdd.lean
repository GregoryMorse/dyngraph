module

public import LNF.Reducible.SourceNativeIntegerHashProvider

public section

/-! Ordinary current fields construct the actual hash provider BEFORE the
same graph receiver add. Its derived signed hash sets the probe parameter;
no query-hash agreement or completed hash/probe/call certificate is a premise.
Hash memory payloads precede the same atomic add packet on the same heap. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativePinnedIntegerHashedGraphAdd_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int) (scratch : Nat)
    (fields : NativeIntegerProbeTableFields allocations heap (nativeIntegerHashedParameters heap p) state.array.entries) (queryGeometry : NativeIntegerAddQueryGeometry p state.array.entries)
    (geometry : NativeIntegerAddResizeGeometry allocations p state.array.entries scratch)
    (represented : NativeSetStoredWords (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.object p.table state)
    (storage : NativeSetStorage allocations p.object p.table state.array.entries.length)
    (signed : p.tableBits ≤ 63) (dummyPositive : 0 < p.dummy) (dummyBound : p.dummy < 2 ^ 64) (queryNotDummy : p.queryPointer ≠ p.dummy) (count : Nat)
    (queryRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeReferenceCountBuffer p.queryPointer) 0 count)
    (positive : 0 < count) (bounded : count + 1 < 2 ^ 63)
    (longHashSymbol : Nat) (dispatch : NativeLongHashDispatchFields allocations heap p.queryPointer p.intType longHashSymbol)
    (malloc : Nat → Option Nat) (provenance : NativeSetMallocProvenance allocations malloc)
    (ready : NativeSetCallReady allocations p.object p.table state.array.entries.length scratch)
    (graph : SourceGraphSetState Int) (role : Bool) (node : Int) (record : SourceSetObjectRecord Int)
    (reference : graph.refs role node = some p.object) (found : graph.store p.object = some record)
    (recordReady : record.outcome = .finished state) (recordValid : SourceSetObjectRecordValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue heap) record)
    (unique : SourceGraphSetRefsUnique graph) :
    ∃ outcome result after addEvents cost answer probeEvents hashEvents,
      NativeIntegerHashProviderRun allocations heap p longHashSymbol (nativeIntegerHashedParameters heap p).hash hashEvents ∧
      NativeOwnedByteRun allocations hashEvents heap heap ∧
      hashEvents.length = 4 + pythonLongHashReadCount (p.sizes p.queryPointer) (p.digits p.queryPointer) ∧
      hashEvents.length ≤ 7 + (p.sizes p.queryPointer).natAbs ∧
      NativeIntegerAddQueryProbeRun allocations heap (nativeIntegerHashedParameters heap p) state.array.entries count answer cost.lookupPositions cost.lookupRounds cost.equalityCalls probeEvents ∧
      SourceSetStoredCallRun 16 pythonLongHash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state outcome result.state cost ∧
      NativeAtomicByteRun allocations heap (hashEvents.map nativeAtomicScalarEvent ++ addEvents) result.allocations after ∧
      NativePinnedIntegerStoredAddCurrentPost heap after (nativeIntegerHashedParameters heap p) scratch count outcome result ∧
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
      cost.lookupRounds ≤ 13 + state.array.entries.length ∧ cost.lookupPositions.length ≤ 10 * (13 + state.array.entries.length) ∧ cost.equalityCalls ≤ cost.lookupPositions.length ∧
      cost.resizeScans ≤ state.array.entries.length ∧ cost.resizeRounds ≤ (state.metadata.used + 1) * (13 + (pythonSetAllocationSize (sourceSetStoredMinimum state)).1) ∧
      cost.resizeSlots ≤ (state.metadata.used + 1) * (10 * (13 + (pythonSetAllocationSize (sourceSetStoredMinimum state)).1)) := by
  have currentQueryGeometry : NativeIntegerAddQueryGeometry (nativeIntegerHashedParameters heap p) state.array.entries :=
    ⟨queryGeometry.header, queryGeometry.table, queryGeometry.common, queryGeometry.current, queryGeometry.interpreter, queryGeometry.keys⟩
  have currentResizeGeometry : NativeIntegerAddResizeGeometry allocations (nativeIntegerHashedParameters heap p) state.array.entries scratch :=
    ⟨geometry.query, geometry.keys⟩
  obtain ⟨hashEvents, hashRun, hashMemory, hashExact, hashBound, signedHash, notError⟩ :=
    nativeIntegerHashProviderRun_exists allocations heap p longHashSymbol dispatch fields.common.nonUnicode fields.common.queryFields
  obtain ⟨outcome, result, after, addEvents, cost, answer, probeEvents, probe, source, addPacket, post, step, currentRecord, membership, frames,
      rounds, positions, comparisons, scans, resizeRounds, slots⟩ :=
    nativePinnedIntegerGraphAdd_exists allocations valid heap heapValid (nativeIntegerHashedParameters heap p) state scratch pythonLongHash fields currentQueryGeometry currentResizeGeometry
      represented storage signed dummyPositive dummyBound queryNotDummy count queryRead positive bounded rfl malloc provenance ready graph role node record
      reference found recordReady recordValid unique
  exact ⟨outcome, result, after, addEvents, cost, answer, probeEvents, hashEvents, hashRun, hashMemory, hashExact, hashBound, probe, source,
    nativeAtomicByteRun_append (nativeOwnedByteRun_atomic allocations hashMemory) addPacket, post, step, currentRecord, membership, frames,
    rounds, positions, comparisons, scans, resizeRounds, slots⟩

end LNF.Reducible
