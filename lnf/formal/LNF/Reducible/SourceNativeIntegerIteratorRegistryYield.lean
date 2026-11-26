module

public import LNF.Reducible.SourceNativeIntegerIteratorRegistryFrames
import LNF.NativeSetValueFrames

public section

/-! The SAME constructed cursor yield produces one byte heap with every
current receiver/integer/root observation needed by the independent source-key
pred-add. Its actual raw key read derives persistent ownership and the new
physical remaining cursor, rather than supplying either as an after input. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

structure NativeIntegerIteratorYieldGlobalPost (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (before : NativeIntegerPopulationContext) (records : Nat → Option (Nat × SourceSetStoredState Int))
    (objects : List Nat) (roots : List (Nat × Nat)) (temporary : List Nat) (graph : SourceGraphSetState Int)
    (iterator object table : Nat) (state : SourceSetStoredState Int) (remaining : List (PythonSetProbeEntry Int))
    (held : Nat) (after : NativeWordHeap) (result : NativeSetIteratorFields) (events : List NativeOwnedMemoryEvent) (afterHeap : NativeByteHeap) : Prop where
  aligned : nativeAlignedByteWordHeap afterHeap = after
  memory : NativeOwnedByteLibraryRun before.allocations (events.map nativeWordMemoryEventBytes) before.heap afterHeap
  heapValid : NativeByteHeapValid afterHeap
  registered : pool held
  bank : NativeIntegerRegistryBank before.allocations afterHeap (nativeIntegerReferenceCounterParameters before.parameters held true)
    before.state.array.entries scratch longHashSymbol pool
  banks : NativeIntegerReceiverBanks before.allocations afterHeap (nativeIntegerReferenceCounterParameters before.parameters held true) scratch longHashSymbol pool records
  receivers : NativeSetRegistryReady before.parameters.dummy (nativeLongDecodedValue afterHeap) scratch ⟨before.allocations, nativeAlignedByteWordHeap afterHeap, records⟩
  arrays : ∀ object table state, records object = some (table, state) → SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue afterHeap) state.array
  rootsFields : NativeReferenceSlots before.allocations afterHeap roots
  population : NativeReferenceSlots before.allocations afterHeap (roots ++ nativeIntegerRegistryReferenceSlots records objects)
  matching : NativeIntegerTransientReferenceMatches pool (nativeIntegerReferenceCounterParameters before.parameters held true).counts records objects roots (held :: temporary)
  room : ∀ pointer, pool pointer → (nativeIntegerReferenceCounterParameters before.parameters held true).counts pointer + 2 < 2 ^ 63
  values : ∀ pointer, pool pointer → nativeLongDecodedValue afterHeap pointer = nativeLongDecodedValue before.heap pointer
  valid : SourceGraphSetStateValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue afterHeap) graph
  cursor : NativeSetIteratorCursor (nativeAlignedByteWordHeap afterHeap) before.parameters.dummy (nativeLongDecodedValue afterHeap) iterator object table state result
    (remaining.drop (pythonSetNextScan (remaining.map sourceSetProbeSlot)).inspected)
  owner : ∃ address, (address, held) ∈ roots ++ nativeIntegerRegistryReferenceSlots records objects

theorem nativeIntegerIteratorYield_global_post_exists (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (before : NativeIntegerPopulationContext) (records : Nat → Option (Nat × SourceSetStoredState Int))
    (objects : List Nat) (enumeration : NativeIntegerReceiverEnumeration objects records) (roots : List (Nat × Nat)) (temporary : List Nat)
    (allocationsValid : NativeWordAllocationsValid before.allocations) (heapValid : NativeByteHeapValid before.heap)
    (bank : NativeIntegerRegistryBank before.allocations before.heap before.parameters before.state.array.entries scratch longHashSymbol pool)
    (registryReady : NativeSetRegistryReady before.parameters.dummy (nativeLongDecodedValue before.heap) scratch (nativeIntegerByteRegistry before records))
    (arrays : ∀ object table state, records object = some (table, state) → SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue before.heap) state.array)
    (active : ∀ object table state, records object = some (table, state) → ∀ slot, slot < state.array.entries.length →
      ∀ value pointer cached, sourceSetProbeArray state.array.entries slot = .active value pointer cached → pool pointer)
    (rootFields : NativeReferenceSlots before.allocations before.heap roots)
    (rootGeometry : NativeIntegerRegistryRootGeometry before.parameters scratch pool records roots)
    (matching : NativeIntegerTransientReferenceMatches pool before.parameters.counts records objects roots temporary) (live : temporary.length ≤ 1)
    (payloads : NativeIntegerReceiverPayloadGeometry before.parameters pool records)
    (types : NativeIntegerReceiverTypeGeometry before.parameters records)
    (shared : NativeIntegerReceiverSharedGeometry before.allocations before.parameters scratch pool records)
    (graph : SourceGraphSetState Int) (binding : NativeGraphSetBinding (nativeIntegerByteRegistry before records) graph)
    (graphValid : SourceGraphSetStateValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue before.heap) graph)
    (iterator object table : Nat) (state : SourceSetStoredState Int) (present : records object = some (table, state))
    (geometry : NativeIntegerIteratorRegistryGeometry before.parameters scratch pool records roots iterator)
    (fields : NativeSetIteratorFields) (remaining : List (PythonSetProbeEntry Int))
    (cursor : NativeSetIteratorCursor (nativeAlignedByteWordHeap before.heap) before.parameters.dummy (nativeLongDecodedValue before.heap) iterator object table state fields remaining)
    (dummyPositive : 0 < before.parameters.dummy) (held : Nat)
    {after : NativeWordHeap} {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent} {deallocate : Bool}
    (run : NativeSetIteratorReferenceNextRun before.allocations (nativeAlignedByteWordHeap before.heap) iterator fields before.parameters.dummy table state (some held) false after result events
      (pythonSetNextScan (remaining.map sourceSetProbeSlot)).inspected (some held) deallocate)
    (value : (some held).map (nativeLongDecodedValue before.heap) = (pythonSetNextScan (remaining.map sourceSetProbeSlot)).key) :
    ∃ afterHeap, NativeIntegerIteratorYieldGlobalPost scratch longHashSymbol pool before records objects roots temporary graph iterator object table state remaining
      held after result events afterHeap := by
  have receiver := registryReady.fields object table state present
  have tableFields : NativeIntegerRegistryTableFields before.allocations before.heap before.parameters.dummy records := by
    intro peer peerTable peerState member
    have fields := registryReady.fields peer peerTable peerState member
    exact ⟨fields.represented.2.2.2.2.1, fields.storage.2.1⟩
  have population := nativeIntegerRegistryPopulation_fields before.allocations before.heap heapValid before.parameters scratch pool records objects enumeration.1 roots
    rootFields rootGeometry tableFields registryReady.separated
  have returned : ∃ position, 0 < held ∧ held ≠ before.parameters.dummy ∧
      NativeOwnedWordRead before.allocations (nativeAlignedByteWordHeap before.heap) (nativeSetTableBuffer table state.array.entries.length) (2 * position) held := by
    cases run with
    | yielded guard loads advance reference separate =>
      exact nativeSetIteratorAdvanceRun_return_active before.allocations _ iterator fields before.parameters.dummy table _ held advance
  obtain ⟨position, positive, different, read⟩ := returned
  have registered := nativeIntegerIteratorKeyRead_registered before.allocations _ before.parameters.dummy table (nativeLongDecodedValue before.heap) state.array.entries pool
    receiver.represented.2.2.2.2.1 receiver.storage.2.1 (active object table state present) position held read positive different
  have slotIterator := nativeIntegerIteratorRegistryGeometry_slots before.parameters scratch pool records objects roots iterator geometry
  have slotCounter := nativeIntegerRegistryPopulation_counter_separated before.parameters scratch pool records objects roots rootGeometry payloads held registered
  obtain ⟨afterHeap, aligned, memory, currentValid, currentRegistered, noDeallocate, currentBank, slots, currentMatching, room, values⟩ :=
    nativeIntegerIteratorYield_transient_bank before.allocations allocationsValid before.heap heapValid before.parameters before.state.array.entries scratch longHashSymbol pool bank
      iterator geometry.bank fields table state receiver.represented.2.2.2.2.1 receiver.storage.2.1 (active object table state present) records objects roots temporary
      population matching live held run slotIterator slotCounter
  have ranges (peer peerTable : Nat) (peerState : SourceSetStoredState Int) (member : records peer = some (peerTable, peerState)) :
      NativeWordBuffersDisjoint (nativeReferenceCountBuffer held) (nativeSetObjectBuffer peer) ∧
      NativeWordBuffersDisjoint (nativeReferenceCountBuffer held) (nativeSetTableBuffer peerTable peerState.array.entries.length) := by
    have separated := payloads peer peerTable peerState member held registered
    exact ⟨nativeWordSubview_disjoint _ _ _ _ (nativeLongPayload_reference_subview held (before.parameters.sizes held)) (nativeWordSubview_refl _) separated.1.symm,
      nativeWordSubview_disjoint _ _ _ _ (nativeLongPayload_reference_subview held (before.parameters.sizes held)) (nativeWordSubview_refl _) separated.2.symm⟩
  have receivers (peer peerTable : Nat) (peerState : SourceSetStoredState Int) (member : records peer = some (peerTable, peerState)) :
      NativeSetReceiverReady before.parameters.dummy (nativeLongDecodedValue afterHeap) peer scratch
        ⟨before.allocations, nativeAlignedByteWordHeap afterHeap, peerTable, peerState⟩ := by
    have old := registryReady.fields peer peerTable peerState member
    have wordFrame := nativeIntegerIteratorYield_word_frame before.allocations (nativeAlignedByteWordHeap before.heap) iterator fields before.parameters.dummy table state held run
    have regions := geometry.receivers peer peerTable peerState member
    have words := nativeSetStoredWords_client_frame _ after before.parameters.dummy (nativeLongDecodedValue before.heap) peer peerTable peerState old.represented
      (wordFrame _ regions.1.symm (ranges peer peerTable peerState member).1)
      (wordFrame _ regions.2.1.symm (ranges peer peerTable peerState member).2)
    rw [← aligned] at words
    have currentTable := nativeSetTableWords_value_transport _ before.parameters.dummy (nativeLongDecodedValue before.heap) (nativeLongDecodedValue afterHeap)
      peerTable peerState.array.entries words.2.2.2.2.1 (fun slot inside value pointer cached atSlot => values pointer (active peer peerTable peerState member slot inside value pointer cached atSlot))
    exact ⟨allocationsValid, nativeAlignedByteWordHeap_valid afterHeap currentValid,
      ⟨words.1, words.2.1, words.2.2.1, words.2.2.2.1, currentTable, words.2.2.2.2.2⟩, old.storage, old.countMatch, old.allocation, old.metadata, old.ranges⟩
  have currentArrays (peer peerTable : Nat) (peerState : SourceSetStoredState Int) (member : records peer = some (peerTable, peerState)) :
      SourceSetArrayValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue afterHeap) peerState.array :=
    sourceSetArrayValid_current_words before.allocations (nativeAlignedByteWordHeap afterHeap) before.parameters.dummy (nativeLongDecodedValue before.heap)
      (nativeLongDecodedValue afterHeap) pythonLongHash nativeSetHashWord64 peer peerTable peerState (arrays peer peerTable peerState member)
      (receivers peer peerTable peerState member).represented (receivers peer peerTable peerState member).storage
  have banks := nativeIntegerReceiverBanks_of_current before.allocations afterHeap (nativeIntegerReferenceCounterParameters before.parameters held true)
    before.state.array.entries scratch longHashSymbol pool records currentBank payloads types shared active
  have rootsNow : NativeReferenceSlots before.allocations afterHeap roots := by
    refine ⟨rootFields.1, ?_⟩
    intro slot member
    exact slots.2 slot (List.mem_append_left _ member)
  have validNow : SourceGraphSetStateValid 16 pythonLongHash nativeSetHashWord64 (nativeLongDecodedValue afterHeap) graph := by
    refine ⟨?_, graphValid.2⟩
    intro peer record member
    have old := graphValid.1 peer record member
    refine ⟨old.1, ?_⟩
    intro peerState completed
    obtain ⟨peerTable, nativeRecord⟩ := binding peer record member
    change records peer = some (peerTable, sourceSetStoredReturned record.outcome) at nativeRecord
    rw [completed] at nativeRecord
    exact ⟨(old.2 peerState completed).1, currentArrays peer peerTable peerState nativeRecord⟩
  have tableSeparate := (ranges object table state present).2
  have cursorOld : NativeSetIteratorCursor after before.parameters.dummy (nativeLongDecodedValue before.heap) iterator object table state result
      (remaining.drop (pythonSetNextScan (remaining.map sourceSetProbeSlot)).inspected) := by
    cases run with
    | yielded guard loads advance reference iteratorSeparate =>
      have phaseCursor := nativeSetIteratorCursor_yield before.allocations _ iterator object fields before.parameters.dummy dummyPositive (nativeLongDecodedValue before.heap)
        table state remaining cursor receiver.storage.2.1 (geometry.receivers object table state present).2.1.symm advance value
      exact nativeSetIteratorCursor_frame _ after before.parameters.dummy (nativeLongDecodedValue before.heap) iterator object table state result _ phaseCursor
        (nativeReferenceCountRun_frame before.allocations _ held reference _ iteratorSeparate)
        (nativeReferenceCountRun_frame before.allocations _ held reference _ tableSeparate)
  have oldTableNow := nativeSetTableWords_frame (nativeAlignedByteWordHeap before.heap) after before.parameters.dummy (nativeLongDecodedValue before.heap) table state.array.entries
    receiver.represented.2.2.2.2.1
    (nativeIntegerIteratorYield_word_frame before.allocations _ iterator fields before.parameters.dummy table state held run _
      (geometry.receivers object table state present).2.1.symm tableSeparate)
  rw [← aligned] at cursorOld oldTableNow
  have cursorNow := nativeIntegerSetIteratorCursor_value_transport before.allocations _ before.parameters.dummy (nativeLongDecodedValue before.heap) (nativeLongDecodedValue afterHeap)
    iterator object table state result _ pool oldTableNow receiver.storage.2.1 (active object table state present) cursorOld values
  have ownerSlot := nativeIntegerIteratorKeyRead_persistent_owner before.allocations _ before.parameters.dummy table (nativeLongDecodedValue before.heap) state.array.entries
    receiver.represented.2.2.2.2.1 receiver.storage.2.1 position held read positive different
  have member := (enumeration.2 object).mpr ⟨table, state, present⟩
  have owned : (nativeSetKeyAddress table position, held) ∈ roots ++ nativeIntegerRegistryReferenceSlots records objects := by
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨object, member, ?_⟩
    simpa only [nativeIntegerReceiverReferenceSlots, present] using ownerSlot
  exact ⟨afterHeap, ⟨aligned, memory, currentValid, currentRegistered, currentBank, banks, ⟨receivers, registryReady.separated⟩,
    currentArrays, rootsNow, slots, currentMatching, room, values, validNow, cursorNow, nativeSetKeyAddress table position, owned⟩⟩

end LNF.Reducible
