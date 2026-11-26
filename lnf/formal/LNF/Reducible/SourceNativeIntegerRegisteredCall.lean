module

public import LNF.Reducible.SourceNativeIntegerRegisteredGeometry

public section

/-! A normal first call and its derived registered-query fields construct
the actual different second hash/query/probe/mutation/resize body. Native
packets and stored source calls compose chronologically; second failure is a
retained partial state before NoMemory, rather than a completed error return. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

@[expose] def nativeIntegerTwoCallBranches (first : PythonSetMutationBranch) : Option PythonSetMutationBranch → List PythonSetMutationBranch
  | none => [first]
  | some second => [first, second]

@[expose] def nativeIntegerTwoCallOutcome (middle last : SourceSetStoredState Int) : Option PythonSetMutationBranch → SourceSetStoredOutcome Int
  | none => .memoryError middle last
  | some _ => .finished last

theorem nativeIntegerStoredCall_pair (firstMalloc secondMalloc : Nat → Option Nat) (firstValue secondValue : Int) (firstPointer secondPointer : Nat)
    (before middle last : SourceSetStoredState Int) (first : PythonSetMutationBranch) (second : Option PythonSetMutationBranch)
    (firstCost secondCost : SourceSetCallCost)
    (firstRun : SourceSetStoredCallRun 16 pythonLongHash nativeSetHashWord64 firstMalloc firstValue firstPointer true before (some first) middle firstCost)
    (secondRun : SourceSetStoredCallRun 16 pythonLongHash nativeSetHashWord64 secondMalloc secondValue secondPointer true middle second last secondCost) :
    SourceSetStoredCallsRun 16 pythonLongHash nativeSetHashWord64 [⟨true, firstValue, firstPointer, firstMalloc⟩, ⟨true, secondValue, secondPointer, secondMalloc⟩]
      before (nativeIntegerTwoCallBranches first second) (nativeIntegerTwoCallOutcome middle last second) [firstCost, secondCost] := by
  cases second with
  | none => exact .next firstRun (.memoryError secondRun)
  | some branch => exact .next firstRun (.next secondRun (.done last))

theorem nativeIntegerRegisteredQuery_call_exists (allocations : List NativeWordBuffer)
    (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int) (scratch count : Nat)
    (branch : PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int) (query longHashSymbol : Nat)
    (registered : NativeIntegerRegisteredQuery allocations heap p state.array.entries scratch query longHashSymbol)
    (current : NativeIntegerCurrentRegisteredQuery heap after p scratch count (some branch) result query longHashSymbol)
    (post : NativePinnedIntegerStoredAddCurrentPost heap after p scratch count (some branch) result)
    (fields : NativeIntegerProbeTableFields result.allocations after (nativeIntegerRegisteredParameters after p count (some branch) result query) result.state.array.entries)
    (queryGeometry : NativeIntegerAddQueryGeometry (nativeIntegerRegisteredParameters after p count (some branch) result query) result.state.array.entries)
    (resizeGeometry : NativeIntegerAddResizeGeometry result.allocations (nativeIntegerRegisteredParameters after p count (some branch) result query) result.state.array.entries scratch)
    (malloc : Nat → Option Nat) (cost : SourceSetCallCost)
    (source : SourceSetStoredCallRun 16 pythonLongHash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state (some branch) result.state cost)
    (countMatch : SourceSetStoredMatches state)
    (arrayValid : SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue heap) state.array)
    (dummyPositive : 0 < p.dummy) (dummyBound : p.dummy < 2 ^ 64)
    (nextMalloc : Nat → Option Nat) (provenance : NativeSetMallocProvenance result.allocations nextMalloc) :
    ∃ nextOutcome nextResult final nextEvents nextCost answer probeEvents hashEvents,
      NativeIntegerHashProviderRun result.allocations after (nativeIntegerRegisteredParameters after p count (some branch) result query) longHashSymbol
        (nativeIntegerRegisteredParameters after p count (some branch) result query).hash hashEvents ∧
      NativeOwnedByteRun result.allocations hashEvents after after ∧
      hashEvents.length = 4 + pythonLongHashReadCount (p.sizes query) (p.digits query) ∧ hashEvents.length ≤ 7 + (p.sizes query).natAbs ∧
      NativeIntegerAddQueryProbeRun result.allocations after (nativeIntegerRegisteredParameters after p count (some branch) result query) result.state.array.entries
        (p.counts query) answer nextCost.lookupPositions nextCost.lookupRounds nextCost.equalityCalls probeEvents ∧
      SourceSetStoredCallRun 16 pythonLongHash nativeSetHashWord64 nextMalloc (nativeLongDecodedValue after query) query true result.state nextOutcome nextResult.state nextCost ∧
      NativeAtomicByteRun result.allocations after (hashEvents.map nativeAtomicScalarEvent ++ nextEvents) nextResult.allocations final ∧
      NativePinnedIntegerStoredAddCurrentPost after final (nativeIntegerRegisteredParameters after p count (some branch) result query) scratch (p.counts query) nextOutcome nextResult ∧
      NativeIntegerAddProtectedFrame result.allocations nextResult.allocations after final (nativeIntegerRegisteredParameters after p count (some branch) result query) result.state.array.entries scratch ∧
      NativeIntegerPayloadOwners nextResult.allocations (nativeIntegerRegisteredParameters after p count (some branch) result query) result.state.array.entries ∧
      NativeIntegerRetainedOwners result.allocations nextResult.allocations (nativeIntegerRegisteredParameters after p count (some branch) result query) result.state.array.entries ∧
      NativeSetCurrentTableGeometry result.allocations p.object result.destination result.state.array.entries.length nextResult ∧
      SourceSetStoredCallsRun 16 pythonLongHash nativeSetHashWord64
        [⟨true, nativeLongDecodedValue heap p.queryPointer, p.queryPointer, malloc⟩, ⟨true, nativeLongDecodedValue after query, query, nextMalloc⟩]
        state (nativeIntegerTwoCallBranches branch nextOutcome) (nativeIntegerTwoCallOutcome result.state nextResult.state nextOutcome) [cost, nextCost] ∧
      nextCost.lookupRounds ≤ 13 + result.state.array.entries.length ∧ nextCost.lookupPositions.length ≤ 10 * (13 + result.state.array.entries.length) ∧ nextCost.equalityCalls ≤ nextCost.lookupPositions.length ∧
      nextCost.resizeScans ≤ result.state.array.entries.length ∧ nextCost.resizeRounds ≤ (result.state.metadata.used + 1) * (13 + (pythonSetAllocationSize (sourceSetStoredMinimum result.state)).1) ∧
      nextCost.resizeSlots ≤ (result.state.metadata.used + 1) * (10 * (13 + (pythonSetAllocationSize (sourceSetStoredMinimum result.state)).1)) := by
  let next := nativeIntegerRegisteredParameters after p count (some branch) result query
  have currentValid := nativePinnedIntegerStoredAddCurrentPost_normal_valid heap after p scratch count branch result post pythonLongHash malloc state cost source countMatch arrayValid
  have represented : NativeSetStoredWords (nativeAlignedByteWordHeap after) next.dummy (nativeLongDecodedValue after) next.object next.table result.state := by
    rw [post.matching]; exact post.represented
  have read : NativeOwnedWordRead result.allocations (nativeAlignedByteWordHeap after) (nativeReferenceCountBuffer query) 0 (p.counts query) :=
    ⟨nativeWordOwns_subview result.allocations _ _ current.2.2.owned (nativeLongPayload_reference_subview query (p.sizes query)),
      by change 0 < 1; decide,
      by simpa only [nativeWordAddress, nativeReferenceCountBuffer, Nat.mul_zero, Nat.add_zero] using current.2.1.countRead⟩
  obtain ⟨hashEvents, provider, hashPacket, hashExact, hashBound, signedHash, notError⟩ := nativeIntegerHashProviderRun_exists result.allocations after next
    longHashSymbol current.1.2.1 fields.common.nonUnicode fields.common.queryFields
  have bits := sourceSetArrayAllocationValid_bits 16 (by decide) result.state.array post.allocation
  obtain ⟨nextOutcome, nextResult, final, nextEvents, nextCost, answer, probeEvents, probe, secondSource, secondPacket, secondPost, secondFrames, secondOwners,
      secondRetained, secondTable, rounds, positions, comparisons, scansMatch, slotsMatch, roundsMatch⟩ :=
    nativePinnedIntegerStoredAdd_table_exists result.allocations post.allocationsValid after post.byteValid next result.state scratch fields queryGeometry resizeGeometry
      represented post.storage post.counts post.allocation currentValid.2.1 (by change result.state.array.tableBits ≤ 63; omega)
      dummyPositive dummyBound registered.notDummy (p.counts query) read registered.positive registered.bounded pythonLongHash rfl nextMalloc provenance post.ready
  have costs := nativeSetStoredCallClient_rehash_cost pythonLongHash nextMalloc (nativeLongDecodedValue after query) query secondSource post.counts post.allocation currentValid.2.1
  exact ⟨nextOutcome, nextResult, final, nextEvents, nextCost, answer, probeEvents, hashEvents, provider, hashPacket, hashExact, hashBound, probe, secondSource,
    nativeAtomicByteRun_append (nativeOwnedByteRun_atomic result.allocations hashPacket) secondPacket, secondPost, secondFrames, secondOwners, secondRetained, secondTable,
    nativeIntegerStoredCall_pair malloc nextMalloc _ _ p.queryPointer query state result.state nextResult.state branch nextOutcome cost nextCost source secondSource,
    rounds, positions, comparisons, costs⟩

end LNF.Reducible
