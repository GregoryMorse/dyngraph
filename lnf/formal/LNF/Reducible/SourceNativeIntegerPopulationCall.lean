module

public import LNF.Reducible.SourceNativeIntegerPopulationContext

public section

/-! A constructed individual call retains literal hash/probe events, the
SAME native/source body, actual current population and normal continuation.
The existence input is ordinary current representation and fresh primitive
allocator provenance, with no selected outcome or future state certificate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

structure NativeIntegerPopulationCallRun (scratch longHashSymbol : Nat) (pool : Nat → Prop) (external : List (Nat × Nat))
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
  current : NativeIntegerPopulationCurrent scratch longHashSymbol pool external (nativeIntegerPopulationNext before outcome result after)
  normal : ∀ branch, outcome = some branch → NativeIntegerPopulationReady scratch longHashSymbol pool external (nativeIntegerPopulationNext before outcome result after)
  values : ∀ pointer, pool pointer → nativeLongDecodedValue after pointer = nativeLongDecodedValue before.heap pointer
  roundBound : cost.lookupRounds ≤ 13 + before.state.array.entries.length
  positionBound : cost.lookupPositions.length ≤ 10 * (13 + before.state.array.entries.length)
  comparisonBound : cost.equalityCalls ≤ cost.lookupPositions.length
  resizeScanBound : cost.resizeScans ≤ before.state.array.entries.length
  resizeRoundBound : cost.resizeRounds ≤ (before.state.metadata.used + 1) * (13 + (pythonSetAllocationSize (sourceSetStoredMinimum before.state)).1)
  resizeSlotBound : cost.resizeSlots ≤ (before.state.metadata.used + 1) * (10 * (13 + (pythonSetAllocationSize (sourceSetStoredMinimum before.state)).1))

theorem nativeIntegerPopulationCallRun_exists (scratch longHashSymbol : Nat) (pool : Nat → Prop) (external : List (Nat × Nat))
    (before : NativeIntegerPopulationContext) (ready : NativeIntegerPopulationReady scratch longHashSymbol pool external before)
    (selected : pool before.parameters.queryPointer) (malloc : Nat → Option Nat) (provenance : NativeSetMallocProvenance before.allocations malloc) :
    ∃ outcome result after hashEvents addEvents cost answer probeEvents,
      NativeIntegerPopulationCallRun scratch longHashSymbol pool external before malloc outcome result after hashEvents addEvents cost answer probeEvents := by
  have initial := ready.current
  obtain ⟨outcome, result, after, addEvents, cost, answer, probeEvents, hashEvents, provider, hashMemory, hashExact, hashBound,
      probe, source, packet, post, frame, owners, retained, destination, bank, clients, externalFields, externalGeometry, matching, room,
      membership, normalArray, rounds, positions, comparisons, scans, resizeRounds, slots⟩ :=
    nativePinnedIntegerPopulationAdd_exists before.allocations initial.allocationsValid before.heap initial.heapValid before.parameters before.state scratch longHashSymbol
      pool initial.bank selected external initial.externalFields initial.externalGeometry initial.referenceMatching initial.represented initial.storage initial.counts ready.arrayValid
      initial.bits initial.dummyPositive initial.dummyBound (initial.notDummy before.parameters.queryPointer selected) malloc provenance initial.ready
  have represented : NativeSetStoredWords (nativeAlignedByteWordHeap after) before.parameters.dummy (nativeLongDecodedValue after)
      before.parameters.object result.destination result.state := by
    rw [post.matching]; exact post.represented
  have current : NativeIntegerPopulationCurrent scratch longHashSymbol pool external (nativeIntegerPopulationNext before outcome result after) :=
    ⟨post.allocationsValid, post.byteValid, bank, externalFields, externalGeometry, matching, represented, post.storage,
      post.counts, post.allocation, rfl, initial.dummyPositive, initial.dummyBound, initial.notDummy, post.ready⟩
  exact ⟨outcome, result, after, hashEvents, addEvents, cost, answer, probeEvents,
    ⟨provider, hashMemory, hashExact, hashBound, probe, source, packet, post, frame, owners, retained, destination, current,
      fun branch returned => ⟨current, normalArray branch returned⟩,
      fun pointer present => (clients pointer present).2.2.2.1,
      rounds, positions, comparisons, scans, resizeRounds, slots⟩⟩

end LNF.Reducible
