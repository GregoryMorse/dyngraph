module

public import LNF.Reducible.SourceNativeIntegerAddResizeDestination
public import LNF.Reducible.SourceNativeIntegerPayloadOwners

public section

/-! Ordinary initial fields construct the SAME stored-add packet, protected
frames AND current whole query/old-key payload ownership. Ownership across
allocation/original-table retirement is constructed internally. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativePinnedIntegerStoredAdd_table_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int) (scratch : Nat)
    (fields : NativeIntegerProbeTableFields allocations heap p state.array.entries) (queryGeometry : NativeIntegerAddQueryGeometry p state.array.entries)
    (geometry : NativeIntegerAddResizeGeometry allocations p state.array.entries scratch)
    (represented : NativeSetStoredWords (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.object p.table state)
    (storage : NativeSetStorage allocations p.object p.table state.array.entries.length)
    (countMatch : SourceSetStoredMatches state) (allocation : SourceSetArrayAllocationValid 16 state.array)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.array.entries)) (signed : p.tableBits ≤ 63)
    (dummyPositive : 0 < p.dummy) (dummyBound : p.dummy < 2 ^ 64) (queryNotDummy : p.queryPointer ≠ p.dummy) (count : Nat)
    (queryRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeReferenceCountBuffer p.queryPointer) 0 count)
    (positive : 0 < count) (bounded : count + 1 < 2 ^ 63) (hash : Int → Int)
    (queryHash : p.hash = hash (nativeLongDecodedValue heap p.queryPointer))
    (malloc : Nat → Option Nat) (provenance : NativeSetMallocProvenance allocations malloc)
    (ready : NativeSetCallReady allocations p.object p.table state.array.entries.length scratch) :
    ∃ outcome result after events cost answer probeEvents,
      NativeIntegerAddQueryProbeRun allocations heap p state.array.entries count answer cost.lookupPositions cost.lookupRounds cost.equalityCalls probeEvents ∧
      SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state outcome result.state cost ∧
      NativeAtomicByteRun allocations heap events result.allocations after ∧
      NativePinnedIntegerStoredAddCurrentPost heap after p scratch count outcome result ∧
      NativeIntegerAddProtectedFrame allocations result.allocations heap after p state.array.entries scratch ∧
      NativeIntegerPayloadOwners result.allocations p state.array.entries ∧
      NativeIntegerRetainedOwners allocations result.allocations p state.array.entries ∧
      NativeSetCurrentTableGeometry allocations p.object p.table state.array.entries.length result ∧
      cost.lookupRounds ≤ 13 + state.array.entries.length ∧ cost.lookupPositions.length ≤ 10 * (13 + state.array.entries.length) ∧
      cost.equalityCalls ≤ cost.lookupPositions.length ∧
      cost.resizeScans = result.scans ∧ cost.resizeSlots = result.slots ∧ cost.resizeRounds = result.rounds := by
  have initialOwners := nativeIntegerAddResizeGeometry_payload_owners allocations p state.array.entries scratch geometry
  have mutationGeometry := nativeIntegerAddResizeGeometry_mutation allocations p state.array.entries scratch geometry
  obtain ⟨answer, positions, rounds, comparisons, probeEvents, probe, roundBound, positionBound, compareBound, existing, missing⟩ :=
    nativePinnedIntegerAddCurrentGuard_exists allocations valid heap heapValid p state fields queryGeometry mutationGeometry represented storage countMatch allocation metadata
      signed dummyPositive dummyBound queryNotDummy count queryRead positive bounded
  have lookup := nativeIntegerAddQueryProbeRun_stored_lookup allocations heap p state count hash fields allocation queryHash probe
  rcases answer with ⟨index, found⟩
  cases found with
  | true =>
    obtain ⟨suffix, release, packet, payloadBound⟩ := existing rfl
    let result := nativePinnedIntegerAddQuietResult allocations heap heap p state (index, true)
    have post : NativePinnedIntegerStoredAddCurrentPost heap heap p scratch count (some .addExisting) result :=
      ⟨valid, heapValid, rfl, represented, storage, countMatch, allocation, ready, fields.common.queryFields, rfl,
        by simpa only [nativeWordAddress, nativeReferenceCountBuffer, Nat.mul_zero, Nat.add_zero, nativePinnedIntegerStoredAddQueryCount] using queryRead.observed, queryRead.owned⟩
    exact ⟨some .addExisting, result, heap, _, ⟨positions, rounds, comparisons, 0, 0, 0⟩, (index, true), probeEvents,
      probe, .addExisting lookup, packet, post, (fun kept owned positive querySeparate objectSeparate tableSeparate scratchSeparate => ⟨owned, fun byte member => rfl⟩), initialOwners, (fun owner live positive separate => live), Or.inl ⟨rfl, rfl⟩, roundBound, positionBound, compareBound, rfl, rfl, rfl⟩
  | false =>
    obtain ⟨prefixHeap, minimum, guardEvents, prefixPost, guardRun, prefixPacket, prefixBound, classification, growing⟩ := missing rfl
    have actualLookup := nativeIntegerAddQueryProbeRun_spec allocations heap p state.array.entries count fields.common.queryFields probe
    have inside := sourceSetProbeRun_answer_inside state.array.entries p.tableBits fields.capacity _ p.queryPointer p.hash (nativeIntegerProbeHashWord p) actualLookup
    have prefixFrame := nativeIntegerAddVirginCurrentPost_protected_frame allocations heap prefixHeap p state count index scratch prefixPost inside
    cases minimum with
    | none =>
      have stay := classification.mp rfl
      let result := nativePinnedIntegerAddQuietResult allocations heap prefixHeap p state (index, false)
      have source : SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state (some .addUnused)
          result.state ⟨positions, rounds, comparisons, 0, 0, 0⟩ := by
        change SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc _ _ true state (some .addUnused) (sourceSetStoredAdded state _ p.queryPointer p.hash index) _
        rw [queryHash]
        exact .addStay lookup stay
      have length : result.state.array.entries.length = state.array.entries.length := sourceSetProbeWrite_length _ _ _
      have readyAfter : NativeSetCallReady allocations p.object p.table result.state.array.entries.length scratch := by rw [length]; exact ready
      have post : NativePinnedIntegerStoredAddCurrentPost heap prefixHeap p scratch count (some .addUnused) result :=
        ⟨valid, prefixPost.byteValid, rfl, prefixPost.represented, prefixPost.storage, prefixPost.counts, prefixPost.allocation, readyAfter,
          prefixPost.queryFields, prefixPost.queryValue, prefixPost.retained, queryRead.owned⟩
      exact ⟨some .addUnused, result, prefixHeap, _, ⟨positions, rounds, comparisons, 0, 0, 0⟩, (index, false), probeEvents,
        probe, source, prefixPacket, post, prefixFrame, initialOwners, (fun owner live positive separate => live), Or.inl ⟨rfl, length⟩, roundBound, positionBound, compareBound, rfl, rfl, rfl⟩
    | some selectedMinimum =>
      have sameMinimum := growing rfl
      obtain ⟨choice, result, after, resizeEvents, resizePost, resizeFrame, destination⟩ :=
        nativeIntegerAddVirginResize_destination_exists allocations valid heap prefixHeap p state count index scratch fields queryGeometry geometry prefixPost inside
          dummyPositive dummyBound sameMinimum.2 malloc provenance ready
      have packet := nativeAtomicByteRun_append prefixPacket (nativeByteLibraryLifetimeRun_atomic resizePost.bytePacket)
      have currentTable := nativeSetResizeDriver_table_geometry allocations (nativeAlignedByteWordHeap prefixHeap) p.dummy (nativeLongDecodedValue prefixHeap)
        p.object p.table (sourceSetStoredMinimum state) malloc (sourceSetStoredAdded state (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash index)
        prefixPost.represented prefixPost.allocation prefixPost.counts choice result resizePost.selected
        (by simpa only [sourceSetStoredAdded, sourceSetCallAdded, sourceSetArrayWriteState, sourceSetProbeWrite_length] using (nativeSetResizeFootprintPath_project p.object p.table state.array.entries.length scratch (sourceSetStoredMinimum state) malloc resizePost.path)) resizePost.wordPost destination
      have currentTableGeometry : NativeSetCurrentTableGeometry allocations p.object p.table state.array.entries.length result := by
        simpa only [sourceSetStoredAdded, sourceSetCallAdded, sourceSetArrayWriteState, sourceSetProbeWrite_length] using currentTable
      have retainedOwners : NativeIntegerRetainedOwners allocations result.allocations p state.array.entries := by
        intro owner live positive separate
        exact nativeSetResizeClientPath_keeps_owner p.object p.table state.array.entries.length (sourceSetStoredMinimum state) malloc
          (nativeSetResizeFootprintPath_project p.object p.table state.array.entries.length scratch (sourceSetStoredMinimum state) malloc resizePost.path)
          owner live positive separate
      have finalOwners := nativeIntegerResizeProtectedFrame_payload_owners allocations result.allocations prefixHeap after p state.array.entries scratch geometry resizeFrame
      have finalFrame := nativeIntegerAddProtectedFrame_resize allocations allocations result.allocations heap prefixHeap after p state.array.entries scratch prefixFrame resizeFrame
      have grow : ¬ SourceSetStoredGuard state := by
        intro stay
        have impossible := classification.mpr stay
        cases impossible
      have source := nativePinnedIntegerAddResizeCurrentPost_stored allocations heap prefixHeap after p state count index scratch hash malloc choice result resizeEvents
        resizePost fields allocation queryHash grow probe prefixPost
      have afterAllocation : SourceSetArrayAllocationValid 16 result.state.array := by
        by_cases error : choice = .memoryError
        · have failure := resizePost.wordPost.2.2.2.2.2.2.2.2.1 error
          rw [failure.2.2.2.2.2.1]
          exact prefixPost.allocation
        · have outcome : nativePinnedIntegerResizeOutcome choice = some .addUnused := by cases choice <;> simp_all [nativePinnedIntegerResizeOutcome]
          rw [outcome] at source
          exact sourceSetMutationCallRun_allocation 16 (by decide) hash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer
            (sourceSetStoredCallRun_project 16 hash nativeSetHashWord64 malloc _ _ source countMatch) allocation
      have countAfter : nativeAlignedByteWordHeap after p.queryPointer = some (nativePinnedIntegerStoredAddQueryCount count (nativePinnedIntegerResizeOutcome choice)) := by
        cases choice <;> simpa only [nativePinnedIntegerResizeOutcome, nativePinnedIntegerStoredAddQueryCount] using resizePost.queryCount
      have post : NativePinnedIntegerStoredAddCurrentPost heap after p scratch count (nativePinnedIntegerResizeOutcome choice) result :=
        ⟨resizePost.wordPost.1, resizePost.byteValid, resizePost.matching,
          by rw [← resizePost.matching]; exact resizePost.represented,
          resizePost.wordPost.2.2.2.1, resizePost.wordPost.2.2.2.2.1, afterAllocation, resizePost.ready,
          resizePost.queryFields, resizePost.queryValue, countAfter, resizePost.queryOwned⟩
      exact ⟨nativePinnedIntegerResizeOutcome choice, result, after, _, ⟨positions, rounds, comparisons, result.scans, result.slots, result.rounds⟩,
        (index, false), probeEvents, probe, source, packet, post, finalFrame, finalOwners, retainedOwners, currentTableGeometry, roundBound, positionBound, compareBound, rfl, rfl, rfl⟩

end LNF.Reducible
