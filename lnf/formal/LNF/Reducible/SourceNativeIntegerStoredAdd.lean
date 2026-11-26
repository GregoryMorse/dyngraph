module

public import LNF.Reducible.SourceNativeIntegerStoredAddProjection

public section

/-! Ordinary initial fields construct a uniform current stored-add result,
its SAME native query/probe, exact stored-call source/costs and whole represented
atomic byte packet. Supported error denotes retained allocation-failure payload
before NoMemory construction; it is not an executed interpreter error return. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

@[expose] def nativePinnedIntegerAddQuietResult (allocations : List NativeWordBuffer) (heap after : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int) (answer : Nat × Bool) : NativeSetResizeDriverResult Int :=
  ⟨p.table, if answer.2 then state else sourceSetStoredAdded state (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash answer.1,
    allocations, nativeAlignedByteWordHeap after, 0, 0, 0⟩

@[expose] def nativePinnedIntegerStoredAddQueryCount (count : Nat) : Option PythonSetMutationBranch → Nat
  | some .addExisting => count
  | _ => count + 1

structure NativePinnedIntegerStoredAddCurrentPost (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (scratch count : Nat) (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int) : Prop where
  allocationsValid : NativeWordAllocationsValid result.allocations
  byteValid : NativeByteHeapValid after
  matching : nativeAlignedByteWordHeap after = result.heap
  represented : NativeSetStoredWords result.heap p.dummy (nativeLongDecodedValue after) p.object result.destination result.state
  storage : NativeSetStorage result.allocations p.object result.destination result.state.array.entries.length
  counts : SourceSetStoredMatches result.state
  allocation : SourceSetArrayAllocationValid 16 result.state.array
  ready : NativeSetCallReady result.allocations p.object result.destination result.state.array.entries.length scratch
  queryFields : NativeLongFields result.allocations after p.queryPointer (p.sizes p.queryPointer) (p.digits p.queryPointer)
  queryValue : nativeLongDecodedValue after p.queryPointer = nativeLongDecodedValue heap p.queryPointer
  queryCount : nativeAlignedByteWordHeap after p.queryPointer = some (nativePinnedIntegerStoredAddQueryCount count outcome)
  queryOwned : NativeWordOwns result.allocations (nativeReferenceCountBuffer p.queryPointer)

theorem nativePinnedIntegerStoredAdd_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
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
      cost.lookupRounds ≤ 13 + state.array.entries.length ∧ cost.lookupPositions.length ≤ 10 * (13 + state.array.entries.length) ∧
      cost.equalityCalls ≤ cost.lookupPositions.length ∧
      cost.resizeScans = result.scans ∧ cost.resizeSlots = result.slots ∧ cost.resizeRounds = result.rounds := by
  obtain ⟨answer, positions, rounds, comparisons, probeEvents, probe, roundBound, positionBound, compareBound, existing, missing⟩ :=
    nativePinnedIntegerAddCurrentResize_exists allocations valid heap heapValid p state scratch fields queryGeometry geometry represented storage countMatch allocation metadata
      signed dummyPositive dummyBound queryNotDummy count queryRead positive bounded malloc provenance ready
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
      probe, .addExisting lookup, packet, post, roundBound, positionBound, compareBound, rfl, rfl, rfl⟩
  | false =>
    obtain ⟨prefixHeap, minimum, guardEvents, prefixPost, guardRun, prefixPacket, prefixBound, classification, growing⟩ := missing rfl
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
        probe, source, prefixPacket, post, roundBound, positionBound, compareBound, rfl, rfl, rfl⟩
    | some selectedMinimum =>
      obtain ⟨sameMinimum, choice, result, after, resizeEvents, resizePost, packet⟩ := growing rfl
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
        (index, false), probeEvents, probe, source, packet, post, roundBound, positionBound, compareBound, rfl, rfl, rfl⟩

end LNF.Reducible
