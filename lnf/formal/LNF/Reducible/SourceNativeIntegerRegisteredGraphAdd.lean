module

public import LNF.Reducible.SourceNativeIntegerRegisteredCall
import LNF.Reducible.SourceNativeIntegerNextProbe

public section

/-! Ordinary initial registered integer reads/ranges construct their actual
current fields after the SAME first graph add. On normal return, two original
increments of room conditionally derive different-query profiles/geometry and
all supported second hash/add bodies, with one chronological native/source
pair. No desired current profile, completed second call or budget is supplied. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerRegisteredQuery_hash_parameters (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (scratch pointer longHashSymbol : Nat)
    (registered : NativeIntegerRegisteredQuery allocations heap p entries scratch pointer longHashSymbol) :
    NativeIntegerRegisteredQuery allocations heap (nativeIntegerHashedParameters heap p) entries scratch pointer longHashSymbol :=
  ⟨registered.different, registered.notDummy,
    ⟨registered.payload.owned, registered.payload.querySeparate, registered.payload.objectSeparate, registered.payload.tableSeparate, registered.payload.scratchSeparate⟩,
    registered.integerFields, registered.hashDispatch, registered.countRead, registered.positive, registered.bounded, registered.richGeometry,
    registered.protectedRanges, registered.currentSeparate, registered.interpreterSeparate, registered.previousSeparate, registered.keysSeparate⟩

theorem nativePinnedIntegerRegisteredGraphAdd_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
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
    (selfGeometry : NativeLongRichCompareGeometry p.queryPointer p.queryPointer p.intType p.trueObject p.falseObject
      (nativeThreadRecursionDepthAddress p.tstate) (nativeInterpreterRecursionLimitAddress p.layout p.interpreter) (p.sizes p.queryPointer) (p.sizes p.queryPointer))
    (registry : Nat → Prop) (registered : ∀ query, registry query → NativeIntegerRegisteredQuery allocations heap p state.array.entries scratch query longHashSymbol)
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
      NativeSetCurrentTableGeometry allocations p.object p.table state.array.entries.length result ∧
      (∀ query, registry query → NativeIntegerCurrentRegisteredQuery heap after (nativeIntegerHashedParameters heap p) scratch count outcome result query longHashSymbol) ∧
      (∀ query, registry query → count + 2 < 2 ^ 63 →
        NativeIntegerProbeTableFields result.allocations after (nativeIntegerRegisteredParameters after (nativeIntegerHashedParameters heap p) count outcome result query) result.state.array.entries ∧
        NativeIntegerAddQueryGeometry (nativeIntegerRegisteredParameters after (nativeIntegerHashedParameters heap p) count outcome result query) result.state.array.entries ∧
        NativeIntegerAddResizeGeometry result.allocations (nativeIntegerRegisteredParameters after (nativeIntegerHashedParameters heap p) count outcome result query) result.state.array.entries scratch) ∧
      (∀ branch, outcome = some branch → ∀ query, registry query → count + 2 < 2 ^ 63 → ∀ nextMalloc,
        NativeSetMallocProvenance result.allocations nextMalloc → ∃ nextOutcome nextResult final nextEvents nextCost answer probeEvents nextHashEvents,
      NativeIntegerHashProviderRun result.allocations after (nativeIntegerRegisteredParameters after (nativeIntegerHashedParameters heap p) count outcome result query) longHashSymbol
        (nativeIntegerRegisteredParameters after (nativeIntegerHashedParameters heap p) count outcome result query).hash nextHashEvents ∧
      NativeOwnedByteRun result.allocations nextHashEvents after after ∧
      nextHashEvents.length = 4 + pythonLongHashReadCount ((nativeIntegerHashedParameters heap p).sizes query) ((nativeIntegerHashedParameters heap p).digits query) ∧ nextHashEvents.length ≤ 7 + ((nativeIntegerHashedParameters heap p).sizes query).natAbs ∧
      NativeIntegerAddQueryProbeRun result.allocations after (nativeIntegerRegisteredParameters after (nativeIntegerHashedParameters heap p) count outcome result query) result.state.array.entries
        ((nativeIntegerHashedParameters heap p).counts query) answer nextCost.lookupPositions nextCost.lookupRounds nextCost.equalityCalls probeEvents ∧
      SourceSetStoredCallRun 16 pythonLongHash nativeSetHashWord64 nextMalloc (nativeLongDecodedValue after query) query true result.state nextOutcome nextResult.state nextCost ∧
      NativeAtomicByteRun result.allocations after (nextHashEvents.map nativeAtomicScalarEvent ++ nextEvents) nextResult.allocations final ∧
      NativePinnedIntegerStoredAddCurrentPost after final (nativeIntegerRegisteredParameters after (nativeIntegerHashedParameters heap p) count outcome result query) scratch ((nativeIntegerHashedParameters heap p).counts query) nextOutcome nextResult ∧
      NativeIntegerAddProtectedFrame result.allocations nextResult.allocations after final (nativeIntegerRegisteredParameters after (nativeIntegerHashedParameters heap p) count outcome result query) result.state.array.entries scratch ∧
      NativeIntegerPayloadOwners nextResult.allocations (nativeIntegerRegisteredParameters after (nativeIntegerHashedParameters heap p) count outcome result query) result.state.array.entries ∧
      NativeIntegerRetainedOwners result.allocations nextResult.allocations (nativeIntegerRegisteredParameters after (nativeIntegerHashedParameters heap p) count outcome result query) result.state.array.entries ∧
      NativeSetCurrentTableGeometry result.allocations (nativeIntegerHashedParameters heap p).object result.destination result.state.array.entries.length nextResult ∧
      SourceSetStoredCallsRun 16 pythonLongHash nativeSetHashWord64
        [⟨true, nativeLongDecodedValue heap (nativeIntegerHashedParameters heap p).queryPointer, (nativeIntegerHashedParameters heap p).queryPointer, malloc⟩, ⟨true, nativeLongDecodedValue after query, query, nextMalloc⟩]
        state (nativeIntegerTwoCallBranches branch nextOutcome) (nativeIntegerTwoCallOutcome result.state nextResult.state nextOutcome) [cost, nextCost] ∧
      nextCost.lookupRounds ≤ 13 + result.state.array.entries.length ∧ nextCost.lookupPositions.length ≤ 10 * (13 + result.state.array.entries.length) ∧ nextCost.equalityCalls ≤ nextCost.lookupPositions.length ∧
      nextCost.resizeScans ≤ result.state.array.entries.length ∧ nextCost.resizeRounds ≤ (result.state.metadata.used + 1) * (13 + (pythonSetAllocationSize (sourceSetStoredMinimum result.state)).1) ∧
      nextCost.resizeSlots ≤ (result.state.metadata.used + 1) * (10 * (13 + (pythonSetAllocationSize (sourceSetStoredMinimum result.state)).1)) ∧
        NativeAtomicByteRun allocations heap ((hashEvents.map nativeAtomicScalarEvent ++ addEvents) ++ (nextHashEvents.map nativeAtomicScalarEvent ++ nextEvents)) nextResult.allocations final) ∧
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
  have currentRegistry (query : Nat) (present : registry query) : NativeIntegerCurrentRegisteredQuery heap after q scratch count outcome result query longHashSymbol :=
    nativeIntegerStoredAdd_current_registered_query allocations valid heap after q state.array.entries scratch count outcome result query longHashSymbol
      (nativeIntegerRegisteredQuery_hash_parameters allocations heap p state.array.entries scratch query longHashSymbol (registered query present))
      currentTypeGeometry protectedFrame tableGeometry fields.common.nonUnicode
  have registeredProfiles (query : Nat) (present : registry query) (room : count + 2 < 2 ^ 63) :
      NativeIntegerProbeTableFields result.allocations after (nativeIntegerRegisteredParameters after q count outcome result query) result.state.array.entries ∧
      NativeIntegerAddQueryGeometry (nativeIntegerRegisteredParameters after q count outcome result query) result.state.array.entries ∧
      NativeIntegerAddResizeGeometry result.allocations (nativeIntegerRegisteredParameters after q count outcome result query) result.state.array.entries scratch := by
    have initial := nativeIntegerRegisteredQuery_hash_parameters allocations heap p state.array.entries scratch query longHashSymbol (registered query present)
    have common := nativeIntegerStoredAdd_current_common_fields allocations heap after q scratch count outcome result post fields.common shared.1 shared.2
    exact ⟨nativeIntegerRegisteredQuery_current_profile allocations heap after q state scratch count outcome result query longHashSymbol initial (currentRegistry query present) post common fields
        currentQueryGeometry selfGeometry references.2
        (fun slot inside value pointer cached active => ⟨(bank.2.2 slot inside value pointer cached active).1.1, (bank.2.2 slot inside value pointer cached active).2⟩)
        pythonLongHash malloc cost source before.2.1 room,
      nativeIntegerRegisteredQuery_query_geometry allocations heap after q state scratch count outcome result query longHashSymbol initial (currentRegistry query present)
        pythonLongHash malloc cost source before.2.1,
      nativeIntegerRegisteredQuery_resize_geometry heap after q scratch count outcome result query longHashSymbol (currentRegistry query present) nextResize⟩
  have firstPacket := nativeAtomicByteRun_append (nativeOwnedByteRun_atomic allocations hashMemory) addPacket
  have again : ∀ branch, outcome = some branch → ∀ query, registry query → count + 2 < 2 ^ 63 → ∀ nextMalloc,
      NativeSetMallocProvenance result.allocations nextMalloc → ∃ nextOutcome nextResult final nextEvents nextCost answer probeEvents nextHashEvents,
      NativeIntegerHashProviderRun result.allocations after (nativeIntegerRegisteredParameters after q count outcome result query) longHashSymbol
        (nativeIntegerRegisteredParameters after q count outcome result query).hash nextHashEvents ∧
      NativeOwnedByteRun result.allocations nextHashEvents after after ∧
      nextHashEvents.length = 4 + pythonLongHashReadCount (q.sizes query) (q.digits query) ∧ nextHashEvents.length ≤ 7 + (q.sizes query).natAbs ∧
      NativeIntegerAddQueryProbeRun result.allocations after (nativeIntegerRegisteredParameters after q count outcome result query) result.state.array.entries
        (q.counts query) answer nextCost.lookupPositions nextCost.lookupRounds nextCost.equalityCalls probeEvents ∧
      SourceSetStoredCallRun 16 pythonLongHash nativeSetHashWord64 nextMalloc (nativeLongDecodedValue after query) query true result.state nextOutcome nextResult.state nextCost ∧
      NativeAtomicByteRun result.allocations after (nextHashEvents.map nativeAtomicScalarEvent ++ nextEvents) nextResult.allocations final ∧
      NativePinnedIntegerStoredAddCurrentPost after final (nativeIntegerRegisteredParameters after q count outcome result query) scratch (q.counts query) nextOutcome nextResult ∧
      NativeIntegerAddProtectedFrame result.allocations nextResult.allocations after final (nativeIntegerRegisteredParameters after q count outcome result query) result.state.array.entries scratch ∧
      NativeIntegerPayloadOwners nextResult.allocations (nativeIntegerRegisteredParameters after q count outcome result query) result.state.array.entries ∧
      NativeIntegerRetainedOwners result.allocations nextResult.allocations (nativeIntegerRegisteredParameters after q count outcome result query) result.state.array.entries ∧
      NativeSetCurrentTableGeometry result.allocations q.object result.destination result.state.array.entries.length nextResult ∧
      SourceSetStoredCallsRun 16 pythonLongHash nativeSetHashWord64
        [⟨true, nativeLongDecodedValue heap q.queryPointer, q.queryPointer, malloc⟩, ⟨true, nativeLongDecodedValue after query, query, nextMalloc⟩]
        state (nativeIntegerTwoCallBranches branch nextOutcome) (nativeIntegerTwoCallOutcome result.state nextResult.state nextOutcome) [cost, nextCost] ∧
      nextCost.lookupRounds ≤ 13 + result.state.array.entries.length ∧ nextCost.lookupPositions.length ≤ 10 * (13 + result.state.array.entries.length) ∧ nextCost.equalityCalls ≤ nextCost.lookupPositions.length ∧
      nextCost.resizeScans ≤ result.state.array.entries.length ∧ nextCost.resizeRounds ≤ (result.state.metadata.used + 1) * (13 + (pythonSetAllocationSize (sourceSetStoredMinimum result.state)).1) ∧
      nextCost.resizeSlots ≤ (result.state.metadata.used + 1) * (10 * (13 + (pythonSetAllocationSize (sourceSetStoredMinimum result.state)).1)) ∧
        NativeAtomicByteRun allocations heap ((hashEvents.map nativeAtomicScalarEvent ++ addEvents) ++ (nextHashEvents.map nativeAtomicScalarEvent ++ nextEvents)) nextResult.allocations final := by
    intro branch normal query present room nextMalloc nextProvenance
    subst outcome
    have currentFields := registeredProfiles query present room
    obtain ⟨nextOutcome, nextResult, final, nextEvents, nextCost, answer, nextProbeEvents, nextHashEvents,
        hashRunAgain, hashPacketAgain, hashExactAgain, hashBoundAgain, nextProbeRun, nextSource, nextPacket, nextPost, nextFrames, nextOwners, nextRetained,
        nextTable, pairSource, rounds, positions, comparisons, scans, resizeRounds, resizeSlots⟩ :=
      nativeIntegerRegisteredQuery_call_exists allocations heap after q state scratch count branch result query longHashSymbol
        (nativeIntegerRegisteredQuery_hash_parameters allocations heap p state.array.entries scratch query longHashSymbol (registered query present))
        (currentRegistry query present) post currentFields.1 currentFields.2.1 currentFields.2.2 malloc cost source before.1 before.2 dummyPositive dummyBound nextMalloc nextProvenance
    exact ⟨nextOutcome, nextResult, final, nextEvents, nextCost, answer, nextProbeEvents, nextHashEvents,
      hashRunAgain, hashPacketAgain, hashExactAgain, hashBoundAgain, nextProbeRun, nextSource, nextPacket, nextPost, nextFrames, nextOwners, nextRetained, nextTable,
      pairSource, rounds, positions, comparisons, scans, resizeRounds, resizeSlots, nativeAtomicByteRun_append firstPacket nextPacket⟩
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
    shared.1, shared.2, nextFields.1, nextProbe, tableGeometry, currentRegistry, registeredProfiles, again, step, currentRecord, targetMembership,
    fun otherRole otherNode different => sourceGraphSetStep_call_frame 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue heap) step unique otherRole otherNode different,
    rounds, positions, comparisons, costBounds⟩

end LNF.Reducible
