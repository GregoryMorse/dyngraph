module

public import LNF.Reducible.SourceNativeIntegerTransientAdd

public section

/-! Ordinary total registry observations construct the SAME transient-aware
add. Actual peer/root frames and source pointer multiplicity derive every
updated bank, initialized owning population and continuing count room. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

structure NativeIntegerTransientRegistryPost (scratch : Nat) (pool : Nat → Prop) (objects : List Nat) (roots : List (Nat × Nat)) (temporary : List Nat)
    (before : NativeIntegerPopulationContext) (records : Nat → Option (Nat × SourceSetStoredState Int))
    (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int) (after : NativeByteHeap) : Prop where
  enumeration : NativeIntegerReceiverEnumeration objects (nativeIntegerReceiverRecordsWrite records before.parameters.object result)
  rootsFields : NativeReferenceSlots result.allocations after roots
  rootsGeometry : NativeIntegerRegistryRootGeometry (nativeIntegerPopulationNext before outcome result after).parameters scratch pool
    (nativeIntegerReceiverRecordsWrite records before.parameters.object result) roots
  tables : NativeIntegerRegistryTableFields result.allocations after before.parameters.dummy
    (nativeIntegerReceiverRecordsWrite records before.parameters.object result)
  matching : NativeIntegerTransientReferenceMatches pool (nativeIntegerPopulationNext before outcome result after).parameters.counts
    (nativeIntegerReceiverRecordsWrite records before.parameters.object result) objects roots temporary
  population : NativeReferenceSlots result.allocations after
    (roots ++ nativeIntegerRegistryReferenceSlots (nativeIntegerReceiverRecordsWrite records before.parameters.object result) objects)
  room : ∀ pointer, pool pointer → (nativeIntegerPopulationNext before outcome result after).parameters.counts pointer + 2 < 2 ^ 63

theorem nativeIntegerTransientRegistryCall_post (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (objects : List Nat) (roots : List (Nat × Nat)) (temporary : List Nat) (live : temporary.length ≤ 2) (before : NativeIntegerPopulationContext)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (enumeration : NativeIntegerReceiverEnumeration objects records)
    (present : records before.parameters.object = some (before.parameters.table, before.state))
    (valid : NativeWordAllocationsValid before.allocations) (selected : pool before.parameters.queryPointer)
    (rootFields : NativeReferenceSlots before.allocations before.heap roots)
    (rootGeometry : NativeIntegerRegistryRootGeometry before.parameters scratch pool records roots)
    (matching : NativeIntegerTransientReferenceMatches pool before.parameters.counts records objects roots temporary)
    (allocation : SourceSetArrayAllocationValid 16 before.state.array) (malloc : Nat → Option Nat)
    (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int) (after : NativeByteHeap)
    (hashEvents : List NativeByteMemoryEvent) (addEvents : List NativeAtomicByteEvent) (cost : SourceSetCallCost)
    (answer : Nat × Bool) (probeEvents : List NativeAtomicByteEvent)
    (call : NativeIntegerTransientAddRun scratch longHashSymbol pool before malloc outcome result after hashEvents addEvents cost answer probeEvents)
    (peers : ∀ object table state, object ≠ before.parameters.object → records object = some (table, state) →
      NativeSetReceiverReady before.parameters.dummy (nativeLongDecodedValue after) object scratch ⟨result.allocations, result.heap, table, state⟩)
    (separated : NativeSetRegistrySeparated scratch (nativeSetRegistryWrite (nativeIntegerByteRegistry before records) before.parameters.object result)) :
    NativeIntegerTransientRegistryPost scratch pool objects roots temporary before records outcome result after := by
  let next := nativeIntegerPopulationNext before outcome result after
  let written := nativeIntegerReceiverRecordsWrite records before.parameters.object result
  have member := (enumeration.2 before.parameters.object).mpr ⟨before.parameters.table, before.state, present⟩
  have updatedEnumeration := nativeIntegerReceiverEnumeration_write objects records enumeration before.parameters.object member result
  have currentMatching := nativeIntegerTransientReferenceMatches_source_add before.parameters pool records objects roots temporary enumeration.1 member before.state present matching
    (nativeLongDecodedValue before.heap before.parameters.queryPointer) malloc outcome result cost call.source allocation
  have currentRoots := nativeIntegerRegistryRoots_updated before.allocations valid before.heap after
    (nativeIntegerHashedParameters before.heap before.parameters) before.state scratch longHashSymbol pool records roots present selected rootFields
    ⟨rootGeometry.receivers, rootGeometry.scratch, rootGeometry.counters⟩ outcome result call.frame call.destination
  have tables : NativeIntegerRegistryTableFields result.allocations after before.parameters.dummy written := by
    intro object table state record
    by_cases same : object = before.parameters.object
    · subst object
      simp only [written, nativeIntegerReceiverRecordsWrite, ↓reduceIte] at record
      have pair := Option.some.inj record; cases pair
      have represented := call.post.represented.2.2.2.2.1
      rw [← call.post.matching] at represented
      exact ⟨represented, call.post.storage.2.1⟩
    · simp only [written, nativeIntegerReceiverRecordsWrite, ite_eq_right same] at record
      have ready := peers object table state same record
      have represented := ready.represented.2.2.2.2.1
      rw [← call.post.matching] at represented
      exact ⟨represented, ready.storage.2.1⟩
  have population := nativeIntegerRegistryPopulation_fields result.allocations after call.post.byteValid next.parameters scratch pool written objects
    enumeration.1 roots currentRoots.1 currentRoots.2 tables separated
  have room := nativeIntegerTransientReferenceMatches_room result.allocations call.post.allocationsValid after pool next.parameters.counts
    written objects roots temporary population currentMatching live
  exact ⟨updatedEnumeration, currentRoots.1, currentRoots.2, tables, currentMatching, population, room⟩

theorem nativeIntegerTransientRegistryAdd_exists (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (before : NativeIntegerPopulationContext) (records : Nat → Option (Nat × SourceSetStoredState Int))
    (objects : List Nat) (enumeration : NativeIntegerReceiverEnumeration objects records) (roots : List (Nat × Nat))
    (temporary : List Nat) (live : temporary.length ≤ 2)
    (allocationsValid : NativeWordAllocationsValid before.allocations) (heapValid : NativeByteHeapValid before.heap)
    (present : records before.parameters.object = some (before.parameters.table, before.state))
    (banks : NativeIntegerReceiverBanks before.allocations before.heap before.parameters scratch longHashSymbol pool records)
    (registryReady : NativeSetRegistryReady before.parameters.dummy (nativeLongDecodedValue before.heap) scratch (nativeIntegerByteRegistry before records))
    (arrays : ∀ object table state, records object = some (table, state) →
      SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue before.heap) state.array)
    (rootFields : NativeReferenceSlots before.allocations before.heap roots)
    (rootGeometry : NativeIntegerRegistryRootGeometry before.parameters scratch pool records roots)
    (matching : NativeIntegerTransientReferenceMatches pool before.parameters.counts records objects roots temporary)
    (payloads : NativeIntegerReceiverPayloadGeometry before.parameters pool records)
    (types : NativeIntegerReceiverTypeGeometry before.parameters records)
    (shared : NativeIntegerReceiverSharedGeometry before.allocations before.parameters scratch pool records)
    (bits : before.parameters.tableBits = before.state.array.tableBits)
    (dummyPositive : 0 < before.parameters.dummy) (dummyBound : before.parameters.dummy < 2 ^ 64)
    (notDummy : ∀ pointer, pool pointer → pointer ≠ before.parameters.dummy)
    (selected : pool before.parameters.queryPointer) (malloc : Nat → Option Nat) (provenance : NativeSetMallocProvenance before.allocations malloc) :
    ∃ outcome result after hashEvents addEvents cost answer probeEvents,
      let next := nativeIntegerPopulationNext before outcome result after
      let written := nativeIntegerReceiverRecordsWrite records before.parameters.object result
      let registry := nativeSetRegistryWrite (nativeIntegerByteRegistry before records) before.parameters.object result
      NativeIntegerTransientAddRun scratch longHashSymbol pool before malloc outcome result after hashEvents addEvents cost answer probeEvents ∧
      NativeIntegerReceiverBanks result.allocations after next.parameters scratch longHashSymbol pool written ∧
      NativeIntegerReceiverPayloadGeometry next.parameters pool written ∧ NativeIntegerReceiverTypeGeometry next.parameters written ∧
      NativeIntegerReceiverSharedGeometry result.allocations next.parameters scratch pool written ∧
      (∀ object table state, object ≠ before.parameters.object → records object = some (table, state) →
        NativeSetReceiverReady before.parameters.dummy (nativeLongDecodedValue after) object scratch
          ⟨result.allocations, result.heap, table, state⟩ ∧
        SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue after) state.array) ∧
      NativeSetRegistrySeparated scratch registry ∧
      (∀ branch, outcome = some branch →
        NativeSetRegistryReady before.parameters.dummy (nativeLongDecodedValue after) scratch registry ∧
          ∀ object table state, written object = some (table, state) →
            SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue after) state.array) ∧
      NativeIntegerTransientRegistryPost scratch pool objects roots temporary before records outcome result after := by
  have receiver := registryReady.fields before.parameters.object before.parameters.table before.state present
  have tableFields : NativeIntegerRegistryTableFields before.allocations before.heap before.parameters.dummy records := by
    intro object table state member
    have fields := registryReady.fields object table state member
    exact ⟨fields.represented.2.2.2.2.1, fields.storage.2.1⟩
  have population := nativeIntegerRegistryPopulation_fields before.allocations before.heap heapValid before.parameters scratch pool records objects
    enumeration.1 roots rootFields rootGeometry tableFields registryReady.separated
  have selectedBank := banks before.parameters.object before.parameters.table before.state present
  have same : nativeIntegerReceiverParameters before.parameters before.parameters.object before.parameters.table before.state.array.tableBits = before.parameters := by
    rw [← bits]; rfl
  rw [same] at selectedBank
  have active : ∀ object table state, records object = some (table, state) → ∀ slot, slot < state.array.entries.length →
      ∀ value pointer cached, sourceSetProbeArray state.array.entries slot = .active value pointer cached → pool pointer := by
    intro object table state member slot inside value pointer cached atSlot
    exact (banks object table state member).active slot inside value pointer cached atSlot
  obtain ⟨outcome, result, after, hashEvents, addEvents, cost, answer, probeEvents, call⟩ :=
    nativeIntegerTransientAddRun_exists scratch longHashSymbol pool before heapValid selectedBank receiver (arrays _ _ _ present)
      records objects roots temporary population matching live bits dummyPositive dummyBound selected (notDummy _ selected) malloc provenance
  let hashed := nativeIntegerHashedParameters before.heap before.parameters
  let next := nativeIntegerPopulationNext before outcome result after
  let written := nativeIntegerReceiverRecordsWrite records before.parameters.object result
  let registry := nativeSetRegistryWrite (nativeIntegerByteRegistry before records) before.parameters.object result
  have updated := nativeIntegerReceiverGeometry_updated before.allocations before.heap after hashed before.state scratch longHashSymbol pool records
    present payloads types shared selected outcome result call.bank call.frame call.destination
  have currentActive : ∀ object table state, written object = some (table, state) → ∀ slot, slot < state.array.entries.length →
      ∀ value pointer cached, sourceSetProbeArray state.array.entries slot = .active value pointer cached → pool pointer := by
    intro object table state member slot inside value pointer cached atSlot
    by_cases same : object = before.parameters.object
    · subst object
      simp only [written, nativeIntegerReceiverRecordsWrite, ↓reduceIte] at member
      have pair := Option.some.inj member; cases pair
      exact call.bank.active slot inside value pointer cached atSlot
    · simp only [written, nativeIntegerReceiverRecordsWrite, ite_eq_right same] at member
      exact active object table state member slot inside value pointer cached atSlot
  have banks := nativeIntegerReceiverBanks_of_current result.allocations after next.parameters result.state.array.entries scratch longHashSymbol pool written
    call.bank updated.1 updated.2.1 updated.2.2 currentActive
  have peers (object table : Nat) (state : SourceSetStoredState Int) (different : object ≠ before.parameters.object)
      (member : records object = some (table, state)) :
      NativeSetReceiverReady before.parameters.dummy (nativeLongDecodedValue after) object scratch ⟨result.allocations, result.heap, table, state⟩ ∧
        SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue after) state.array := by
    have old := registryReady.fields object table state member
    have separated := registryReady.separated before.parameters.object before.parameters.table before.state object table state present member (Ne.symm different)
    have ranges := payloads object table state member before.parameters.queryPointer selected
    have originalGeometry := nativeIntegerPeerReceiverGeometry_of_payload before.parameters before.state.array.entries scratch object table state.array.entries.length
      separated ranges.1 ranges.2
    have geometry : NativeIntegerPeerReceiverGeometry hashed before.state.array.entries scratch object table state.array.entries.length :=
      ⟨originalGeometry.separated, originalGeometry.queryObject, originalGeometry.queryTable⟩
    have current := nativeIntegerStoredAdd_peer_ready before.allocations before.heap after hashed before.state.array.entries scratch pool object table state
      old geometry (active object table state member) call.values outcome result (before.parameters.counts before.parameters.queryPointer)
      call.post call.frame call.retained call.destination
    have peerReady := current.1
    rw [call.post.matching] at peerReady
    have currentArray := sourceSetArrayValid_current_words result.allocations result.heap before.parameters.dummy (nativeLongDecodedValue before.heap)
      (nativeLongDecodedValue after) pythonLongHash nativeSetHashWord64 object table state (arrays object table state member) peerReady.represented peerReady.storage
    exact ⟨peerReady, currentArray⟩
  have separated : NativeSetRegistrySeparated scratch registry :=
    nativeSetRegistryWrite_separated before.parameters.dummy (nativeLongDecodedValue before.heap) scratch (nativeIntegerByteRegistry before records) registryReady
      before.parameters.object before.parameters.table before.state present result call.destination call.post.ready
  have normal (branch : PythonSetMutationBranch) (returned : outcome = some branch) :
      NativeSetRegistryReady before.parameters.dummy (nativeLongDecodedValue after) scratch registry ∧
        ∀ object table state, written object = some (table, state) → SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue after) state.array := by
    have normalFields := call.normalArray branch returned
    have heapValid : NativeWordHeapValid result.heap := by
      rw [← call.post.matching]; exact nativeAlignedByteWordHeap_valid after call.post.byteValid
    have selectedReady : NativeSetReceiverReady before.parameters.dummy (nativeLongDecodedValue after) before.parameters.object scratch
        ⟨result.allocations, result.heap, result.destination, result.state⟩ :=
      ⟨call.post.allocationsValid, heapValid, call.post.represented, call.post.storage, call.post.counts, call.post.allocation,
        normalFields.2.1, call.post.ready⟩
    refine ⟨⟨?_, separated⟩, ?_⟩
    · intro object table state member
      by_cases same : object = before.parameters.object
      · subst object
        change written before.parameters.object = some (table, state) at member
        simp only [written, nativeIntegerReceiverRecordsWrite, ↓reduceIte] at member
        have pair := Option.some.inj member; cases pair
        exact selectedReady
      · change written object = some (table, state) at member
        simp only [written, nativeIntegerReceiverRecordsWrite, ite_eq_right same] at member
        exact (peers object table state same member).1
    · intro object table state member
      by_cases same : object = before.parameters.object
      · subst object
        simp only [written, nativeIntegerReceiverRecordsWrite, ↓reduceIte] at member
        have pair := Option.some.inj member; cases pair
        exact normalFields
      · simp only [written, nativeIntegerReceiverRecordsWrite, ite_eq_right same] at member
        exact (peers object table state same member).2
  have global := nativeIntegerTransientRegistryCall_post scratch longHashSymbol pool objects roots temporary live before records enumeration present allocationsValid
    selected rootFields rootGeometry matching receiver.allocation malloc outcome result after hashEvents addEvents cost answer probeEvents call
    (fun object table state different present => (peers object table state different present).1) separated
  exact ⟨outcome, result, after, hashEvents, addEvents, cost, answer, probeEvents, call, banks, updated.1, updated.2.1, updated.2.2, peers, separated, normal, global⟩

end LNF.Reducible
