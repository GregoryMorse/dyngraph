module

public import LNF.Reducible.SourceNativeRegistryPopulationContext
import LNF.Reducible.SourceNativeIntegerSharedGraphCall

public section

/-! The SAME constructed shared graph add derives the total current owning
population, initialized global count matching and signed room for every
registered integer. Its peer slice is produced from current tables, not
supplied as a fixed external inventory or a future count budget. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

structure NativeIntegerRegistryPopulationPost (scratch : Nat) (pool : Nat → Prop) (objects : List Nat) (roots : List (Nat × Nat))
    (before : NativeIntegerPopulationContext) (records : Nat → Option (Nat × SourceSetStoredState Int))
    (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int) (after : NativeByteHeap) : Prop where
  enumeration : NativeIntegerReceiverEnumeration objects (nativeIntegerReceiverRecordsWrite records before.parameters.object result)
  rootsFields : NativeReferenceSlots result.allocations after roots
  rootsGeometry : NativeIntegerRegistryRootGeometry (nativeIntegerPopulationNext before outcome result after).parameters scratch pool
    (nativeIntegerReceiverRecordsWrite records before.parameters.object result) roots
  tables : NativeIntegerRegistryTableFields result.allocations after before.parameters.dummy
    (nativeIntegerReceiverRecordsWrite records before.parameters.object result)
  matching : NativeIntegerRegistryReferenceMatches pool (nativeIntegerPopulationNext before outcome result after).parameters.counts
    (nativeIntegerReceiverRecordsWrite records before.parameters.object result) objects roots
  population : NativeReferenceSlots result.allocations after
    (roots ++ nativeIntegerRegistryReferenceSlots (nativeIntegerReceiverRecordsWrite records before.parameters.object result) objects)
  room : ∀ pointer, pool pointer → (nativeIntegerPopulationNext before outcome result after).parameters.counts pointer + 2 < 2 ^ 63

theorem nativeIntegerRegistryPopulationCall_post (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (objects : List Nat) (roots : List (Nat × Nat)) (before : NativeIntegerPopulationContext)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (enumeration : NativeIntegerReceiverEnumeration objects records)
    (present : records before.parameters.object = some (before.parameters.table, before.state))
    (valid : NativeWordAllocationsValid before.allocations) (selected : pool before.parameters.queryPointer)
    (rootFields : NativeReferenceSlots before.allocations before.heap roots)
    (rootGeometry : NativeIntegerRegistryRootGeometry before.parameters scratch pool records roots)
    (matching : NativeIntegerRegistryReferenceMatches pool before.parameters.counts records objects roots)
    (allocation : SourceSetArrayAllocationValid 16 before.state.array) (malloc : Nat → Option Nat)
    (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int) (after : NativeByteHeap)
    (hashEvents : List NativeByteMemoryEvent) (addEvents : List NativeAtomicByteEvent) (cost : SourceSetCallCost)
    (answer : Nat × Bool) (probeEvents : List NativeAtomicByteEvent)
    (call : NativeIntegerPopulationCallRun scratch longHashSymbol pool
      (nativeIntegerRegistryExternalSlots records objects roots before.parameters.object) before malloc outcome result after hashEvents addEvents cost answer probeEvents)
    (peers : ∀ object table state, object ≠ before.parameters.object → records object = some (table, state) →
      NativeSetReceiverReady before.parameters.dummy (nativeLongDecodedValue after) object scratch ⟨result.allocations, result.heap, table, state⟩)
    (separated : NativeSetRegistrySeparated scratch (nativeSetRegistryWrite (nativeIntegerByteRegistry before records) before.parameters.object result)) :
    NativeIntegerRegistryPopulationPost scratch pool objects roots before records outcome result after := by
  let next := nativeIntegerPopulationNext before outcome result after
  let written := nativeIntegerReceiverRecordsWrite records before.parameters.object result
  have member := (enumeration.2 before.parameters.object).mpr ⟨before.parameters.table, before.state, present⟩
  have updatedEnumeration := nativeIntegerReceiverEnumeration_write objects records enumeration before.parameters.object member result
  have currentMatching := nativeIntegerRegistryReferenceMatches_source_add before.parameters pool records objects roots enumeration.1 member before.state present matching
    (nativeLongDecodedValue before.heap before.parameters.queryPointer) pythonLongHash nativeSetHashWord64 malloc outcome result cost call.source allocation
  have currentRoots := nativeIntegerRegistryRoots_updated before.allocations valid before.heap after
    (nativeIntegerHashedParameters before.heap before.parameters) before.state scratch longHashSymbol pool records roots present selected rootFields
    ⟨rootGeometry.receivers, rootGeometry.scratch, rootGeometry.counters⟩ outcome result call.frame call.destination
  have tables : NativeIntegerRegistryTableFields result.allocations after before.parameters.dummy written := by
    intro object table state record
    by_cases same : object = before.parameters.object
    · subst object
      simp only [written, nativeIntegerReceiverRecordsWrite, ↓reduceIte] at record
      have pair := Option.some.inj record; cases pair
      exact ⟨call.current.represented.2.2.2.2.1, call.current.storage.2.1⟩
    · simp only [written, nativeIntegerReceiverRecordsWrite, ite_eq_right same] at record
      have ready := peers object table state same record
      have represented := ready.represented.2.2.2.2.1
      rw [← call.post.matching] at represented
      exact ⟨represented, ready.storage.2.1⟩
  have population := nativeIntegerRegistryPopulation_fields result.allocations after call.post.byteValid next.parameters scratch pool written objects
    enumeration.1 roots currentRoots.1 currentRoots.2 tables separated
  have room := nativeIntegerRegistryReferenceMatches_room result.allocations call.post.allocationsValid after call.post.byteValid next.parameters scratch pool written objects
    enumeration.1 roots currentRoots.1 currentRoots.2 tables separated currentMatching
  exact ⟨updatedEnumeration, currentRoots.1, currentRoots.2, tables, currentMatching, population, room⟩

theorem nativePinnedIntegerTotalPopulationGraphAdd_exists (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (before : NativeIntegerPopulationContext) (records : Nat → Option (Nat × SourceSetStoredState Int))
    (objects : List Nat) (enumeration : NativeIntegerReceiverEnumeration objects records) (roots : List (Nat × Nat))
    (allocationsValid : NativeWordAllocationsValid before.allocations) (heapValid : NativeByteHeapValid before.heap)
    (present : records before.parameters.object = some (before.parameters.table, before.state))
    (banks : NativeIntegerReceiverBanks before.allocations before.heap before.parameters scratch longHashSymbol pool records)
    (registryReady : NativeSetRegistryReady before.parameters.dummy (nativeLongDecodedValue before.heap) scratch (nativeIntegerByteRegistry before records))
    (arrays : ∀ object table state, records object = some (table, state) →
      SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue before.heap) state.array)
    (rootFields : NativeReferenceSlots before.allocations before.heap roots)
    (rootGeometry : NativeIntegerRegistryRootGeometry before.parameters scratch pool records roots)
    (matching : NativeIntegerRegistryReferenceMatches pool before.parameters.counts records objects roots)
    (payloads : NativeIntegerReceiverPayloadGeometry before.parameters pool records)
    (types : NativeIntegerReceiverTypeGeometry before.parameters records)
    (shared : NativeIntegerReceiverSharedGeometry before.allocations before.parameters scratch pool records)
    (bits : before.parameters.tableBits = before.state.array.tableBits)
    (dummyPositive : 0 < before.parameters.dummy) (dummyBound : before.parameters.dummy < 2 ^ 64)
    (notDummy : ∀ pointer, pool pointer → pointer ≠ before.parameters.dummy)
    (selected : pool before.parameters.queryPointer) (malloc : Nat → Option Nat) (provenance : NativeSetMallocProvenance before.allocations malloc)
    (graph : SourceGraphSetState Int) (binding : NativeGraphSetBinding (nativeIntegerByteRegistry before records) graph)
    (valid : SourceGraphSetStateValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue before.heap) graph)
    (role : Bool) (node : Int) (record : SourceSetObjectRecord Int)
    (reference : graph.refs role node = some before.parameters.object) (found : graph.store before.parameters.object = some record)
    (recordReady : record.outcome = .finished before.state) :
    ∃ outcome result after hashEvents addEvents cost answer probeEvents,
      let next := nativeIntegerPopulationNext before outcome result after
      let written := nativeIntegerReceiverRecordsWrite records before.parameters.object result
      let registry := nativeSetRegistryWrite (nativeIntegerByteRegistry before records) before.parameters.object result
      let request : SourceSetRequest Int := ⟨true, nativeLongDecodedValue before.heap before.parameters.queryPointer, before.parameters.queryPointer, malloc⟩
      let updated := sourceGraphSetWrite graph before.parameters.object (sourceSetObjectCallRecord record request before.state result.state outcome cost)
      NativeIntegerPopulationCallRun scratch longHashSymbol pool (nativeIntegerRegistryExternalSlots records objects roots before.parameters.object)
        before malloc outcome result after hashEvents addEvents cost answer probeEvents ∧
      NativeIntegerReceiverBanks result.allocations after next.parameters scratch longHashSymbol pool written ∧
      NativeIntegerReceiverPayloadGeometry next.parameters pool written ∧ NativeIntegerReceiverTypeGeometry next.parameters written ∧
      NativeIntegerReceiverSharedGeometry result.allocations next.parameters scratch pool written ∧
      (∀ object table state, object ≠ before.parameters.object → records object = some (table, state) →
        NativeSetReceiverReady before.parameters.dummy (nativeLongDecodedValue after) object scratch ⟨result.allocations, result.heap, table, state⟩ ∧
          SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue after) state.array) ∧
      NativeSetRegistrySeparated scratch registry ∧
      (∀ branch, outcome = some branch → NativeSetRegistryReady before.parameters.dummy (nativeLongDecodedValue after) scratch registry ∧
        ∀ object table state, written object = some (table, state) → SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue after) state.array) ∧
      SourceGraphSetStep 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue before.heap) (.call role node request) graph updated (sourceSetMethodFailed true outcome) ∧
      NativeGraphSetBinding registry updated ∧
      SourceGraphSetStateValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue after) updated ∧
      (∀ key, key ∈ sourceGraphSetKeys updated role node ↔ key = nativeLongDecodedValue before.heap before.parameters.queryPointer ∨ key ∈ sourceGraphSetKeys graph role node) ∧
      (∀ otherRole otherNode, (otherRole, otherNode) ≠ (role, node) → sourceGraphSetKeys updated otherRole otherNode = sourceGraphSetKeys graph otherRole otherNode) ∧
      NativeIntegerRegistryPopulationPost scratch pool objects roots before records outcome result after := by
  have ready := nativeIntegerRegistryPopulationReady_select scratch longHashSymbol pool before records objects enumeration roots allocationsValid heapValid present banks
    registryReady arrays rootFields rootGeometry payloads matching bits dummyPositive dummyBound notDummy
  have active : ∀ object table state, records object = some (table, state) → ∀ slot, slot < state.array.entries.length →
      ∀ value pointer cached, sourceSetProbeArray state.array.entries slot = .active value pointer cached → pool pointer := by
    intro object table state present slot inside value pointer cached atSlot
    exact (banks object table state present).active slot inside value pointer cached atSlot
  obtain ⟨outcome, result, after, hashEvents, addEvents, cost, answer, probeEvents, call, currentBanks, currentPayloads, currentTypes, currentShared,
      peers, separated, normal, step, currentBinding, currentValid, target, logicalPeers⟩ :=
    nativePinnedIntegerSharedGraphAdd_exists scratch longHashSymbol pool _ before ready selected malloc provenance records present registryReady arrays active payloads types shared
      graph binding valid role node record reference found recordReady
  have population := nativeIntegerRegistryPopulationCall_post scratch longHashSymbol pool objects roots before records enumeration present allocationsValid selected rootFields rootGeometry
    matching ready.current.allocation malloc outcome result after hashEvents addEvents cost answer probeEvents call
    (fun object table state different present => (peers object table state different present).1) separated
  exact ⟨outcome, result, after, hashEvents, addEvents, cost, answer, probeEvents, call, currentBanks, currentPayloads, currentTypes, currentShared,
    peers, separated, normal, step, currentBinding, currentValid, target, logicalPeers, population⟩

end LNF.Reducible
