module

public import LNF.Reducible.SourceNativeIntegerIteratorCursorBank

public section

/-! Literal hash/probe/add construction with actual persistent and temporary
owners. Current initialized address capacity derives reference room. The
packet retains the SAME source call and produced complete bank for all outcomes. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

structure NativeIntegerTransientAddRun (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (before : NativeIntegerPopulationContext) (malloc : Nat → Option Nat) (outcome : Option PythonSetMutationBranch)
    (result : NativeSetResizeDriverResult Int) (after : NativeByteHeap) (hashEvents : List NativeByteMemoryEvent)
    (addEvents : List NativeAtomicByteEvent) (cost : SourceSetCallCost) (answer : Nat × Bool) (probeEvents : List NativeAtomicByteEvent) : Prop where
  provider : NativeIntegerHashProviderRun before.allocations before.heap before.parameters longHashSymbol
    (nativeIntegerHashedParameters before.heap before.parameters).hash hashEvents
  hashMemory : NativeOwnedByteRun before.allocations hashEvents before.heap before.heap
  hashExact : hashEvents.length = 4 + pythonLongHashReadCount (before.parameters.sizes before.parameters.queryPointer) (before.parameters.digits before.parameters.queryPointer)
  hashBound : hashEvents.length ≤ 7 + (before.parameters.sizes before.parameters.queryPointer).natAbs
  probe : NativeIntegerAddQueryProbeRun before.allocations before.heap (nativeIntegerHashedParameters before.heap before.parameters)
    before.state.array.entries (before.parameters.counts before.parameters.queryPointer) answer cost.lookupPositions cost.lookupRounds cost.equalityCalls probeEvents
  source : SourceSetStoredCallRun 16 pythonLongHash nativeSetHashWord64 malloc (nativeLongDecodedValue before.heap before.parameters.queryPointer)
    before.parameters.queryPointer true before.state outcome result.state cost
  packet : NativeAtomicByteRun before.allocations before.heap (hashEvents.map nativeAtomicScalarEvent ++ addEvents) result.allocations after
  post : NativePinnedIntegerStoredAddCurrentPost before.heap after (nativeIntegerHashedParameters before.heap before.parameters)
    scratch (before.parameters.counts before.parameters.queryPointer) outcome result
  frame : NativeIntegerAddProtectedFrame before.allocations result.allocations before.heap after (nativeIntegerHashedParameters before.heap before.parameters) before.state.array.entries scratch
  owners : NativeIntegerPayloadOwners result.allocations (nativeIntegerHashedParameters before.heap before.parameters) before.state.array.entries
  retained : NativeIntegerRetainedOwners before.allocations result.allocations (nativeIntegerHashedParameters before.heap before.parameters) before.state.array.entries
  destination : NativeSetCurrentTableGeometry before.allocations before.parameters.object before.parameters.table before.state.array.entries.length result
  bank : NativeIntegerRegistryBank result.allocations after (nativeIntegerPopulationNext before outcome result after).parameters
    result.state.array.entries scratch longHashSymbol pool
  membership : ∀ key, key ∈ sourceSetProbeKeys result.state.array.entries ↔
    key = nativeLongDecodedValue before.heap before.parameters.queryPointer ∨ key ∈ sourceSetProbeKeys before.state.array.entries
  normalArray : ∀ branch, outcome = some branch → SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue after) result.state.array
  values : ∀ pointer, pool pointer → nativeLongDecodedValue after pointer = nativeLongDecodedValue before.heap pointer
  roundBound : cost.lookupRounds ≤ 13 + before.state.array.entries.length
  positionBound : cost.lookupPositions.length ≤ 10 * (13 + before.state.array.entries.length)
  comparisonBound : cost.equalityCalls ≤ cost.lookupPositions.length
  resizeScanBound : cost.resizeScans ≤ before.state.array.entries.length
  resizeRoundBound : cost.resizeRounds ≤ (before.state.metadata.used + 1) * (13 + (pythonSetAllocationSize (sourceSetStoredMinimum before.state)).1)
  resizeSlotBound : cost.resizeSlots ≤ (before.state.metadata.used + 1) * (10 * (13 + (pythonSetAllocationSize (sourceSetStoredMinimum before.state)).1))

theorem nativeIntegerTransientAddRun_exists (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (before : NativeIntegerPopulationContext) (heapValid : NativeByteHeapValid before.heap)
    (bank : NativeIntegerRegistryBank before.allocations before.heap before.parameters before.state.array.entries scratch longHashSymbol pool)
    (receiver : NativeSetReceiverReady before.parameters.dummy (nativeLongDecodedValue before.heap) before.parameters.object scratch
      ⟨before.allocations, nativeAlignedByteWordHeap before.heap, before.parameters.table, before.state⟩)
    (arrayValid : SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue before.heap) before.state.array)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat) (roots : List (Nat × Nat)) (temporary : List Nat)
    (population : NativeReferenceSlots before.allocations before.heap (roots ++ nativeIntegerRegistryReferenceSlots records objects))
    (matching : NativeIntegerTransientReferenceMatches pool before.parameters.counts records objects roots temporary)
    (live : temporary.length ≤ 2) (bits : before.parameters.tableBits = before.state.array.tableBits)
    (dummyPositive : 0 < before.parameters.dummy) (dummyBound : before.parameters.dummy < 2 ^ 64)
    (selected : pool before.parameters.queryPointer) (notDummy : before.parameters.queryPointer ≠ before.parameters.dummy)
    (malloc : Nat → Option Nat) (provenance : NativeSetMallocProvenance before.allocations malloc) :
    ∃ outcome result after hashEvents addEvents cost answer probeEvents,
      NativeIntegerTransientAddRun scratch longHashSymbol pool before malloc outcome result after hashEvents addEvents cost answer probeEvents := by
  have room := nativeIntegerTransientReferenceMatches_room before.allocations receiver.allocationsValid before.heap pool before.parameters.counts
    records objects roots temporary population matching live
  have increment : ∀ pointer, pool pointer → before.parameters.counts pointer + 1 < 2 ^ 63 := by
    intro pointer registered
    have bound := room pointer registered
    omega
  obtain ⟨outcome, result, after, addEvents, cost, answer, probeEvents, hashEvents, provider, hashMemory, hashExact, hashBound,
      probe, source, packet, post, frame, owners, retained, destination, currentBank, clients, membership, normalArray,
      rounds, positions, comparisons, scans, resizeRounds, slots⟩ :=
    nativePinnedIntegerRegistryAdd_exists before.allocations receiver.allocationsValid before.heap heapValid before.parameters before.state scratch longHashSymbol pool
      bank selected increment receiver.represented receiver.storage receiver.countMatch arrayValid bits dummyPositive dummyBound notDummy malloc provenance receiver.ranges
  exact ⟨outcome, result, after, hashEvents, addEvents, cost, answer, probeEvents,
    ⟨provider, hashMemory, hashExact, hashBound, probe, source, packet, post, frame, owners, retained, destination, currentBank,
      membership, normalArray, fun pointer present => (clients pointer present).2.2.2.1,
      rounds, positions, comparisons, scans, resizeRounds, slots⟩⟩

end LNF.Reducible
