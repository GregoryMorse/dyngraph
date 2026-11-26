module

public import LNF.Reducible.SourceNativeIntegerIteratorRegistryYield

public section

/-! Ordinary current fields construct the literal cursor next. For every
actual yielded identity, the SAME run constructs its complete global byte
poststate and persistent owning occurrence. Exhaustion's set-counter and
physical caller/GC paths retain their explicit separate scope. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerIteratorRegistry_next_exists (scratch longHashSymbol : Nat) (pool : Nat → Prop)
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
    (owned : NativeWordOwns before.allocations (nativeSetIteratorBuffer iterator))
    (fields : NativeSetIteratorFields) (remaining : List (PythonSetProbeEntry Int))
    (cursor : NativeSetIteratorCursor (nativeAlignedByteWordHeap before.heap) before.parameters.dummy (nativeLongDecodedValue before.heap) iterator object table state fields remaining)
    (dummyPositive : 0 < before.parameters.dummy)
    (setReference : NativeSetIteratorSetReferenceFields before.allocations (nativeAlignedByteWordHeap before.heap) iterator fields.setPointer) :
    ∃ pointer after result events counter deallocate,
      pointer.map (nativeLongDecodedValue before.heap) = (pythonSetNextScan (remaining.map sourceSetProbeSlot)).key ∧
      NativeSetIteratorReferenceNextRun before.allocations (nativeAlignedByteWordHeap before.heap) iterator fields before.parameters.dummy table state pointer false after result events
        (pythonSetNextScan (remaining.map sourceSetProbeSlot)).inspected counter deallocate ∧ NativeSetIteratorWords after iterator result ∧
      ∀ held, pointer = some held → counter = some held ∧ deallocate = false ∧
        ∃ afterHeap, NativeIntegerIteratorYieldGlobalPost scratch longHashSymbol pool before records objects roots temporary graph iterator object table state remaining
          held after result events afterHeap := by
  have receiver := registryReady.fields object table state present
  have tableFields : NativeIntegerRegistryTableFields before.allocations before.heap before.parameters.dummy records := by
    intro peer peerTable peerState member
    have fields := registryReady.fields peer peerTable peerState member
    exact ⟨fields.represented.2.2.2.2.1, fields.storage.2.1⟩
  have population := nativeIntegerRegistryPopulation_fields before.allocations before.heap heapValid before.parameters scratch pool records objects enumeration.1 roots
    rootFields rootGeometry tableFields registryReady.separated
  obtain ⟨pointer, after, result, events, counter, deallocate, value, actual, words⟩ :=
    nativeIntegerIteratorCursor_reference_next_exists before.allocations allocationsValid before.heap before.parameters before.state.array.entries scratch longHashSymbol pool
      bank iterator geometry.bank object table state receiver dummyPositive owned (geometry.receivers object table state present).2.1.symm fields remaining cursor
      (active object table state present) records objects roots temporary population matching live setReference
  refine ⟨pointer, after, result, events, counter, deallocate, value, actual, words, ?_⟩
  intro held returned
  have suffix : counter = some held ∧ deallocate = false := by
    rw [returned] at actual
    cases actual with
    | yielded guard loads advance reference separate => exact ⟨rfl, rfl⟩
  have yielded : NativeSetIteratorReferenceNextRun before.allocations (nativeAlignedByteWordHeap before.heap) iterator fields before.parameters.dummy table state
      (some held) false after result events (pythonSetNextScan (remaining.map sourceSetProbeSlot)).inspected (some held) deallocate := by
    simpa only [returned, suffix.1] using actual
  have selectedValue : (some held).map (nativeLongDecodedValue before.heap) = (pythonSetNextScan (remaining.map sourceSetProbeSlot)).key := by
    rw [← returned]; exact value
  have post := nativeIntegerIteratorYield_global_post_exists scratch longHashSymbol pool before records objects enumeration roots temporary allocationsValid heapValid bank
    registryReady arrays active rootFields rootGeometry matching live payloads types shared graph binding graphValid iterator object table state present geometry fields remaining cursor
    dummyPositive held yielded selectedValue
  exact ⟨suffix.1, suffix.2, post⟩

end LNF.Reducible
