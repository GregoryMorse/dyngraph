module

public import LNF.Reducible.SourceNativeIntegerExistingRepeat
import LNF.Reducible.SourceNativeIntegerNextProbe

public section

/-! Ordinary initial data construct the SAME graph add and its actual next
query/payload/type/shared geometry. On a normal outcome, two increments of
ordinary initial numeric room conditionally construct a full SAME-query hash /
INCREF/probe/DECREF packet and any finite repeated existing-call source/native
history. No final geometry/profile/history or budget is an existence premise. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativePinnedIntegerNextGraphAdd_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int) (scratch : Nat)
    (fields : NativeIntegerProbeTableFields allocations heap (nativeIntegerHashedParameters heap p) state.array.entries) (queryGeometry : NativeIntegerAddQueryGeometry p state.array.entries)
    (geometry : NativeIntegerAddResizeGeometry allocations p state.array.entries scratch)
    (represented : NativeSetStoredWords (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.object p.table state)
    (storage : NativeSetStorage allocations p.object p.table state.array.entries.length)
    (signed : p.tableBits ≤ 63) (dummyPositive : 0 < p.dummy) (dummyBound : p.dummy < 2 ^ 64) (queryNotDummy : p.queryPointer ≠ p.dummy) (count : Nat)
    (queryRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeReferenceCountBuffer p.queryPointer) 0 count)
    (positive : 0 < count) (bounded : count + 1 < 2 ^ 63)
    (longHashSymbol : Nat) (dispatch : NativeLongHashDispatchFields allocations heap p.queryPointer p.intType longHashSymbol)
    (richDispatch : NativeLongDispatchFields allocations heap p.queryPointer p.queryPointer p.intType p.longRichCompareSymbol p.flags)
    (typeGeometry : NativeIntegerProtectedViewGeometry allocations p state.array.entries scratch (nativeLongHashTypeBuffer p.intType))
    (sharedGeometry : NativeIntegerSharedGeometry allocations p state.array.entries scratch)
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
      NativeIntegerAddProtectedFrame allocations result.allocations heap after p state.array.entries scratch ∧
      NativeIntegerPayloadOwners result.allocations (nativeIntegerHashedParameters heap p) state.array.entries ∧
      NativeIntegerRetainedOwners allocations result.allocations p state.array.entries ∧
      NativeIntegerCurrentReferenceFields result.allocations after p.queryPointer (nativeIntegerAddCurrentCounts p count outcome p.queryPointer) ∧
      (∀ slot, slot < result.state.array.entries.length → ∀ value pointer cached,
        sourceSetProbeArray result.state.array.entries slot = .active value pointer cached →
        NativeIntegerCurrentReferenceFields result.allocations after pointer (nativeIntegerAddCurrentCounts p count outcome pointer)) ∧
      (∀ pointer reserve, nativeIntegerBeforeCounts p count pointer + reserve + 1 < 2 ^ 63 →
        (if pointer = p.queryPointer then nativeIntegerAddReferenceSpent outcome else 0) ≤ reserve →
        nativeIntegerAddCurrentCounts p count outcome pointer +
          (reserve - (if pointer = p.queryPointer then nativeIntegerAddReferenceSpent outcome else 0)) + 1 < 2 ^ 63) ∧
      NativeIntegerCurrentHashClient result.allocations heap after (nativeIntegerHashedParameters heap p) p.queryPointer longHashSymbol ∧
      NativeLongDispatchFields result.allocations after p.queryPointer p.queryPointer p.intType p.longRichCompareSymbol p.flags ∧
      (∀ slot, slot < result.state.array.entries.length → ∀ value pointer cached,
        sourceSetProbeArray result.state.array.entries slot = .active value pointer cached →
        NativeIntegerCurrentHashClient result.allocations heap after (nativeIntegerHashedParameters heap p) pointer longHashSymbol ∧
          NativeLongDispatchFields result.allocations after pointer p.queryPointer p.intType p.longRichCompareSymbol p.flags) ∧
      NativeThreadRecursionFields result.allocations after p.layout p.tstate p.interpreter p.depth p.limit ∧
      NativeBooleanSingletonFields result.allocations after p.trueObject p.falseObject p.boolType p.notImplemented p.trueCount p.falseCount ∧
      NativeIntegerAddCurrentFields result.allocations after (nativeIntegerNextProbeParameters after (nativeIntegerHashedParameters heap p) count outcome result) result.state.array.entries ∧
      (∀ branch, outcome = some branch → ∃ nextAnswer positions rounds comparisons events,
        NativePinnedIntegerAddProbeRun result.allocations after (nativeIntegerNextProbeParameters after (nativeIntegerHashedParameters heap p) count outcome result) result.state.array.entries nextAnswer positions rounds comparisons events ∧
        NativeAtomicByteRun result.allocations after events result.allocations after ∧
        events.length ≤ 1 + rounds + nativeIntegerProbePositionsWeight (nativeIntegerNextProbeParameters after (nativeIntegerHashedParameters heap p) count outcome result) result.state.array.entries positions ∧
        rounds ≤ 13 + result.state.array.entries.length ∧ positions.length ≤ 10 * (13 + result.state.array.entries.length) ∧ comparisons ≤ positions.length ∧
        ∀ position, position ∈ positions → position < result.state.array.entries.length ∧ position + 9 < 2 ^ 64) ∧
      (∀ branch, outcome = some branch → count + 2 < 2 ^ 63 → ∃ nextIndex nextPositions nextRounds nextComparisons nextEvents nextSuffix nextHashEvents,
      NativeIntegerHashProviderRun result.allocations after (nativeIntegerNextProbeParameters after (nativeIntegerHashedParameters heap p) count outcome result) longHashSymbol
        (nativeIntegerNextProbeParameters after (nativeIntegerHashedParameters heap p) count outcome result).hash nextHashEvents ∧
      NativeOwnedByteRun result.allocations nextHashEvents after after ∧
      nextHashEvents.length = 4 + pythonLongHashReadCount ((nativeIntegerHashedParameters heap p).sizes (nativeIntegerHashedParameters heap p).queryPointer) ((nativeIntegerHashedParameters heap p).digits (nativeIntegerHashedParameters heap p).queryPointer) ∧
      nextHashEvents.length ≤ 7 + ((nativeIntegerHashedParameters heap p).sizes (nativeIntegerHashedParameters heap p).queryPointer).natAbs ∧
      NativeIntegerAddQueryProbeRun result.allocations after (nativeIntegerNextProbeParameters after (nativeIntegerHashedParameters heap p) count outcome result) result.state.array.entries
        (nativePinnedIntegerStoredAddQueryCount count outcome) (nextIndex, true) nextPositions nextRounds nextComparisons nextEvents ∧
      SourceSetStoredCallRun 16 pythonLongHash nativeSetHashWord64 malloc (nativeLongDecodedValue after (nativeIntegerHashedParameters heap p).queryPointer) (nativeIntegerHashedParameters heap p).queryPointer true
        result.state (some .addExisting) result.state ⟨nextPositions, nextRounds, nextComparisons, 0, 0, 0⟩ ∧
      NativeByteCountRun result.allocations
        (nativeIntegerAddHeldHeap after (nativeIntegerNextProbeParameters after (nativeIntegerHashedParameters heap p) count outcome result) (nativePinnedIntegerStoredAddQueryCount count outcome))
        (nativeIntegerHashedParameters heap p).queryPointer 8 false (nativePinnedIntegerStoredAddQueryCount count outcome + 1) after nextSuffix ∧
      NativeAtomicByteRun result.allocations after (nextHashEvents.map nativeAtomicScalarEvent ++ (nextEvents ++ nextSuffix.map nativeAtomicScalarEvent)) result.allocations after ∧
      (nextHashEvents.map nativeAtomicScalarEvent ++ (nextEvents ++ nextSuffix.map nativeAtomicScalarEvent)).length ≤ 12 + ((nativeIntegerHashedParameters heap p).sizes (nativeIntegerHashedParameters heap p).queryPointer).natAbs + nextRounds + nativeIntegerProbePositionsWeight (nativeIntegerNextProbeParameters after (nativeIntegerHashedParameters heap p) count outcome result) result.state.array.entries nextPositions ∧
      nextRounds ≤ 13 + result.state.array.entries.length ∧ nextPositions.length ≤ 10 * (13 + result.state.array.entries.length) ∧ nextComparisons ≤ nextPositions.length ∧
      (∀ n, NativeIntegerExistingRepeatRun result.allocations after (nativeIntegerNextProbeParameters after (nativeIntegerHashedParameters heap p) count outcome result) (nativePinnedIntegerStoredAddQueryCount count outcome) longHashSymbol malloc result.state n ((List.replicate n (nextHashEvents.map nativeAtomicScalarEvent ++ (nextEvents ++ nextSuffix.map nativeAtomicScalarEvent))).flatten) (List.replicate n ⟨nextPositions, nextRounds, nextComparisons, 0, 0, 0⟩) ∧
        NativeAtomicByteRun result.allocations after ((List.replicate n (nextHashEvents.map nativeAtomicScalarEvent ++ (nextEvents ++ nextSuffix.map nativeAtomicScalarEvent))).flatten) result.allocations after ∧
        NativeAtomicByteRun allocations heap ((hashEvents.map nativeAtomicScalarEvent ++ addEvents) ++ ((List.replicate n (nextHashEvents.map nativeAtomicScalarEvent ++ (nextEvents ++ nextSuffix.map nativeAtomicScalarEvent))).flatten)) result.allocations after ∧
        SourceSetStoredCallsRun 16 pythonLongHash nativeSetHashWord64 (List.replicate n ⟨true, nativeLongDecodedValue after (nativeIntegerHashedParameters heap p).queryPointer, (nativeIntegerHashedParameters heap p).queryPointer, malloc⟩) result.state (List.replicate n .addExisting) (.finished result.state) (List.replicate n ⟨nextPositions, nextRounds, nextComparisons, 0, 0, 0⟩) ∧
        SourceSetStoredCallsRun 16 pythonLongHash nativeSetHashWord64 (⟨true, nativeLongDecodedValue heap (nativeIntegerHashedParameters heap p).queryPointer, (nativeIntegerHashedParameters heap p).queryPointer, malloc⟩ :: List.replicate n ⟨true, nativeLongDecodedValue after (nativeIntegerHashedParameters heap p).queryPointer, (nativeIntegerHashedParameters heap p).queryPointer, malloc⟩) state (branch :: List.replicate n .addExisting) (.finished result.state) (cost :: (List.replicate n ⟨nextPositions, nextRounds, nextComparisons, 0, 0, 0⟩)) ∧
        ((List.replicate n (nextHashEvents.map nativeAtomicScalarEvent ++ (nextEvents ++ nextSuffix.map nativeAtomicScalarEvent))).flatten).length ≤ n * (12 + ((nativeIntegerHashedParameters heap p).sizes (nativeIntegerHashedParameters heap p).queryPointer).natAbs + nextRounds + nativeIntegerProbePositionsWeight (nativeIntegerNextProbeParameters after (nativeIntegerHashedParameters heap p) count outcome result) result.state.array.entries nextPositions))) ∧
      NativeSetCurrentTableGeometry allocations p.object p.table state.array.entries.length result ∧
      NativeIntegerAddResizeGeometry result.allocations (nativeIntegerNextProbeParameters after (nativeIntegerHashedParameters heap p) count outcome result) result.state.array.entries scratch ∧
      NativeIntegerAddQueryGeometry (nativeIntegerNextProbeParameters after (nativeIntegerHashedParameters heap p) count outcome result) result.state.array.entries ∧
      NativeIntegerProtectedViewGeometry result.allocations (nativeIntegerNextProbeParameters after (nativeIntegerHashedParameters heap p) count outcome result) result.state.array.entries scratch (nativeLongHashTypeBuffer p.intType) ∧
      NativeIntegerSharedGeometry result.allocations (nativeIntegerNextProbeParameters after (nativeIntegerHashedParameters heap p) count outcome result) result.state.array.entries scratch ∧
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
  let q := nativeIntegerHashedParameters heap p
  have currentQueryGeometry : NativeIntegerAddQueryGeometry q state.array.entries :=
    ⟨queryGeometry.header, queryGeometry.table, queryGeometry.common, queryGeometry.current, queryGeometry.interpreter, queryGeometry.keys⟩
  have currentResizeGeometry : NativeIntegerAddResizeGeometry allocations q state.array.entries scratch := ⟨geometry.query, geometry.keys⟩
  have currentTypeGeometry : NativeIntegerProtectedViewGeometry allocations q state.array.entries scratch (nativeLongHashTypeBuffer q.intType) :=
    ⟨typeGeometry.owned, typeGeometry.querySeparate, typeGeometry.objectSeparate, typeGeometry.tableSeparate, typeGeometry.scratchSeparate⟩
  have before := recordValid.2 state recordReady
  obtain ⟨hashEvents, hashRun, hashMemory, hashExact, hashBound, signedHash, notError⟩ :=
    nativeIntegerHashProviderRun_exists allocations heap p longHashSymbol dispatch fields.common.nonUnicode fields.common.queryFields
  obtain ⟨outcome, result, after, addEvents, cost, answer, probeEvents, probe, source, addPacket, post, protectedFrame, payloadOwners, retainedOwners, tableGeometry,
      rounds, positions, comparisons, scansMatch, slotsMatch, roundsMatch⟩ :=
    nativePinnedIntegerStoredAdd_table_exists allocations valid heap heapValid q state scratch fields currentQueryGeometry currentResizeGeometry represented storage
      before.1 before.2.1 before.2.2.1 signed dummyPositive dummyBound queryNotDummy count queryRead positive bounded pythonLongHash rfl malloc provenance ready
  have references := nativeIntegerStoredAdd_current_reference_bank allocations valid heap after q state scratch count outcome result post protectedFrame payloadOwners fields
    currentResizeGeometry positive bounded pythonLongHash malloc cost source before.2.1
  have bank := nativeIntegerAddProtectedFrame_current_type_bank allocations result.allocations valid heap after q state result.state scratch longHashSymbol
    protectedFrame fields currentQueryGeometry currentResizeGeometry currentTypeGeometry dispatch richDispatch pythonLongHash malloc outcome cost source before.2.1
  have shared := nativeIntegerAddProtectedFrame_shared_fields allocations result.allocations heap after p state.array.entries scratch protectedFrame sharedGeometry
    fields.common.threadFields fields.common.boolFields
  have nextFields := nativeIntegerStoredAdd_current_probe_fields allocations heap after q state scratch count outcome result post fields shared.1 shared.2 references.2
    (fun slot inside value pointer cached active => ⟨(bank.2.2 slot inside value pointer cached active).1.1, (bank.2.2 slot inside value pointer cached active).2⟩)
    pythonLongHash malloc cost source before.2.1
  have nextResize := nativeIntegerStoredAdd_current_resize_geometry allocations heap after q state scratch count outcome result tableGeometry payloadOwners currentResizeGeometry
    pythonLongHash malloc cost source before.2.1
  have nextQuery := nativeIntegerStoredAdd_current_query_geometry heap after q state scratch count outcome result currentQueryGeometry nextResize
    pythonLongHash malloc cost source before.2.1
  have nextType := nativeIntegerStoredAdd_current_view_geometry allocations heap after q state.array.entries scratch count outcome result protectedFrame tableGeometry
    (nativeLongHashTypeBuffer q.intType) (by change 0 < 26; decide) currentTypeGeometry
  have nextShared := nativeIntegerStoredAdd_current_shared_geometry allocations heap after p state.array.entries scratch count outcome result protectedFrame tableGeometry sharedGeometry
  have firstPacket := nativeAtomicByteRun_append (nativeOwnedByteRun_atomic allocations hashMemory) addPacket
  have again : ∀ branch, outcome = some branch → count + 2 < 2 ^ 63 → ∃ nextIndex nextPositions nextRounds nextComparisons nextEvents nextSuffix nextHashEvents,
      NativeIntegerHashProviderRun result.allocations after (nativeIntegerNextProbeParameters after q count outcome result) longHashSymbol
        (nativeIntegerNextProbeParameters after q count outcome result).hash nextHashEvents ∧
      NativeOwnedByteRun result.allocations nextHashEvents after after ∧
      nextHashEvents.length = 4 + pythonLongHashReadCount (q.sizes q.queryPointer) (q.digits q.queryPointer) ∧
      nextHashEvents.length ≤ 7 + (q.sizes q.queryPointer).natAbs ∧
      NativeIntegerAddQueryProbeRun result.allocations after (nativeIntegerNextProbeParameters after q count outcome result) result.state.array.entries
        (nativePinnedIntegerStoredAddQueryCount count outcome) (nextIndex, true) nextPositions nextRounds nextComparisons nextEvents ∧
      SourceSetStoredCallRun 16 pythonLongHash nativeSetHashWord64 malloc (nativeLongDecodedValue after q.queryPointer) q.queryPointer true
        result.state (some .addExisting) result.state ⟨nextPositions, nextRounds, nextComparisons, 0, 0, 0⟩ ∧
      NativeByteCountRun result.allocations
        (nativeIntegerAddHeldHeap after (nativeIntegerNextProbeParameters after q count outcome result) (nativePinnedIntegerStoredAddQueryCount count outcome))
        q.queryPointer 8 false (nativePinnedIntegerStoredAddQueryCount count outcome + 1) after nextSuffix ∧
      NativeAtomicByteRun result.allocations after (nextHashEvents.map nativeAtomicScalarEvent ++ (nextEvents ++ nextSuffix.map nativeAtomicScalarEvent)) result.allocations after ∧
      (nextHashEvents.map nativeAtomicScalarEvent ++ (nextEvents ++ nextSuffix.map nativeAtomicScalarEvent)).length ≤ 12 + (q.sizes q.queryPointer).natAbs + nextRounds + nativeIntegerProbePositionsWeight (nativeIntegerNextProbeParameters after q count outcome result) result.state.array.entries nextPositions ∧
      nextRounds ≤ 13 + result.state.array.entries.length ∧ nextPositions.length ≤ 10 * (13 + result.state.array.entries.length) ∧ nextComparisons ≤ nextPositions.length ∧
      (∀ n, NativeIntegerExistingRepeatRun result.allocations after (nativeIntegerNextProbeParameters after q count outcome result) (nativePinnedIntegerStoredAddQueryCount count outcome) longHashSymbol malloc result.state n ((List.replicate n (nextHashEvents.map nativeAtomicScalarEvent ++ (nextEvents ++ nextSuffix.map nativeAtomicScalarEvent))).flatten) (List.replicate n ⟨nextPositions, nextRounds, nextComparisons, 0, 0, 0⟩) ∧
        NativeAtomicByteRun result.allocations after ((List.replicate n (nextHashEvents.map nativeAtomicScalarEvent ++ (nextEvents ++ nextSuffix.map nativeAtomicScalarEvent))).flatten) result.allocations after ∧
        NativeAtomicByteRun allocations heap ((hashEvents.map nativeAtomicScalarEvent ++ addEvents) ++ ((List.replicate n (nextHashEvents.map nativeAtomicScalarEvent ++ (nextEvents ++ nextSuffix.map nativeAtomicScalarEvent))).flatten)) result.allocations after ∧
        SourceSetStoredCallsRun 16 pythonLongHash nativeSetHashWord64 (List.replicate n ⟨true, nativeLongDecodedValue after q.queryPointer, q.queryPointer, malloc⟩) result.state (List.replicate n .addExisting) (.finished result.state) (List.replicate n ⟨nextPositions, nextRounds, nextComparisons, 0, 0, 0⟩) ∧
        SourceSetStoredCallsRun 16 pythonLongHash nativeSetHashWord64 (⟨true, nativeLongDecodedValue heap q.queryPointer, q.queryPointer, malloc⟩ :: List.replicate n ⟨true, nativeLongDecodedValue after q.queryPointer, q.queryPointer, malloc⟩) state (branch :: List.replicate n .addExisting) (.finished result.state) (cost :: (List.replicate n ⟨nextPositions, nextRounds, nextComparisons, 0, 0, 0⟩)) ∧
        ((List.replicate n (nextHashEvents.map nativeAtomicScalarEvent ++ (nextEvents ++ nextSuffix.map nativeAtomicScalarEvent))).flatten).length ≤ n * (12 + (q.sizes q.queryPointer).natAbs + nextRounds + nativeIntegerProbePositionsWeight (nativeIntegerNextProbeParameters after q count outcome result) result.state.array.entries nextPositions)) := by
    intro branch normal room
    subst outcome
    obtain ⟨nextIndex, nextPositions, nextRounds, nextComparisons, nextEvents, nextSuffix, nextHashEvents,
        nextHash, nextHashMemory, nextHashExact, nextHashBound, nextProbeRun, nextSource, nextRelease, nextPacket, nextPacketBound, nextRoundBound, nextPositionBound, nextCompareBound⟩ :=
      nativeIntegerStoredAdd_next_hashed_existing_exists heap after q state scratch count branch result post nextFields.1 nextQuery
        (fun slot inside value pointer cached active => (bank.2.2 slot inside value pointer cached active).1.1)
        longHashSymbol bank.1.2.1 malloc cost source before.1 before.2 positive room
    have repeated (n : Nat) := nativeIntegerExistingRepeatRun_repeat result.allocations after
      (nativeIntegerNextProbeParameters after q count (some branch) result) (nativePinnedIntegerStoredAddQueryCount count (some branch)) longHashSymbol malloc result.state
      nextIndex nextRounds nextComparisons nextPositions nextHashEvents nextSuffix nextEvents nextHash nextHashMemory nextProbeRun nextRelease nextPacket nextSource n
    refine ⟨nextIndex, nextPositions, nextRounds, nextComparisons, nextEvents, nextSuffix, nextHashEvents,
      nextHash, nextHashMemory, nextHashExact, nextHashBound, nextProbeRun, nextSource, nextRelease, nextPacket, nextPacketBound,
      nextRoundBound, nextPositionBound, nextCompareBound, ?_⟩
    intro n
    have tailPacket := nativeIntegerExistingRepeatRun_atomic result.allocations after (nativeIntegerNextProbeParameters after q count (some branch) result)
      (nativePinnedIntegerStoredAddQueryCount count (some branch)) longHashSymbol malloc result.state (repeated n)
    have tailSource := nativeIntegerExistingRepeatRun_source result.allocations after (nativeIntegerNextProbeParameters after q count (some branch) result)
      (nativePinnedIntegerStoredAddQueryCount count (some branch)) longHashSymbol malloc result.state (repeated n)
    exact ⟨repeated n, tailPacket, nativeAtomicByteRun_append firstPacket tailPacket, tailSource,
      SourceSetStoredCallsRun.next source tailSource, by rw [nativeIntegerRepeatedPacket_length]; exact Nat.mul_le_mul_left n nextPacketBound⟩
  have nextProbe : ∀ branch, outcome = some branch → ∃ nextAnswer positions rounds comparisons events,
      NativePinnedIntegerAddProbeRun result.allocations after (nativeIntegerNextProbeParameters after q count outcome result) result.state.array.entries nextAnswer positions rounds comparisons events ∧
      NativeAtomicByteRun result.allocations after events result.allocations after ∧
      events.length ≤ 1 + rounds + nativeIntegerProbePositionsWeight (nativeIntegerNextProbeParameters after q count outcome result) result.state.array.entries positions ∧
      rounds ≤ 13 + result.state.array.entries.length ∧ positions.length ≤ 10 * (13 + result.state.array.entries.length) ∧ comparisons ≤ positions.length ∧
      ∀ position, position ∈ positions → position < result.state.array.entries.length ∧ position + 9 < 2 ^ 64 := by
    intro branch normal
    subst outcome
    exact nativeIntegerStoredAdd_normal_next_probe_exists heap after q state scratch count branch result post nextFields.1 malloc cost source before.1 before.2
  have membership := nativePinnedIntegerStoredAdd_source_membership heap q pythonLongHash malloc state result.state outcome cost source before.1 before.2.1 before.2.2.2
  have costBounds := nativeSetStoredCallClient_rehash_cost pythonLongHash malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer source before.1 before.2.1 before.2.2.1
  have step := SourceGraphSetStep.call (elementBytes := 16) (hash := pythonLongHash) (hashWord := nativeSetHashWord64)
    (objectValue := nativeLongDecodedValue heap) graph role node p.object record
    ⟨true, nativeLongDecodedValue heap p.queryPointer, p.queryPointer, malloc⟩ state result.state outcome cost reference found recordReady rfl source
  have currentRecord := nativePinnedIntegerStoredAddCurrentPost_record_valid heap after q scratch count outcome result post pythonLongHash malloc state cost source record recordValid recordReady
  have targetMembership (key : Int) :
      key ∈ sourceGraphSetKeys (sourceGraphSetWrite graph p.object (sourceSetObjectCallRecord record ⟨true, nativeLongDecodedValue heap p.queryPointer, p.queryPointer, malloc⟩ state result.state outcome cost)) role node ↔
        key = nativeLongDecodedValue heap p.queryPointer ∨ key ∈ sourceGraphSetKeys graph role node := by
    rw [sourceGraphSetKeys_write _ role node _ _ reference,
      nativePinnedIntegerStoredAdd_record_returned record heap p malloc state result.state outcome cost,
      sourceGraphSetKeys_receiver graph role node p.object record reference found, recordReady]
    exact membership key
  exact ⟨outcome, result, after, addEvents, cost, answer, probeEvents, hashEvents, hashRun, hashMemory, hashExact, hashBound, probe, source,
    firstPacket, post, protectedFrame, payloadOwners, retainedOwners, references.1, references.2,
    fun pointer reserve room available => nativeIntegerAddCurrentCounts_reserve p count outcome pointer reserve room available,
    bank.1, bank.2.1, bank.2.2,
    shared.1, shared.2, nextFields.1, nextProbe, again, tableGeometry, nextResize, nextQuery, nextType, nextShared, step, currentRecord, targetMembership,
    fun otherRole otherNode different => sourceGraphSetStep_call_frame 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue heap) step unique otherRole otherNode different,
    rounds, positions, comparisons, costBounds⟩

end LNF.Reducible
