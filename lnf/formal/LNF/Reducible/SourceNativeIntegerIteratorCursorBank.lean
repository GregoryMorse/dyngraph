module

public import LNF.Reducible.SourceNativeIntegerIteratorYieldBank

public section

/-! Current persistent owner words and live temporaries construct the literal
cursor next call without a supplied increment reserve. Its yielded byte bank
and initialized reference population belong to the SAME produced byte heap. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerIteratorCursor_key_reference_fields
    (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (bank : NativeIntegerRegistryBank allocations heap p entries scratch longHashSymbol pool)
    (iterator : Nat) (geometry : NativeIntegerIteratorBankGeometry p pool iterator)
    (table : Nat) (state : SourceSetStoredState Int)
    (represented : NativeSetTableWords (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) table state.array.entries)
    (tableOwned : NativeWordOwns allocations (nativeSetTableBuffer table state.array.entries.length))
    (active : ∀ slot, slot < state.array.entries.length → ∀ value pointer cached,
      sourceSetProbeArray state.array.entries slot = .active value pointer cached → pool pointer)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat)
    (roots : List (Nat × Nat)) (temporary : List Nat)
    (population : NativeReferenceSlots allocations heap (roots ++ nativeIntegerRegistryReferenceSlots records objects))
    (matching : NativeIntegerTransientReferenceMatches pool p.counts records objects roots temporary)
    (live : temporary.length ≤ 1) :
    NativeSetIteratorKeyReferenceFields allocations (nativeAlignedByteWordHeap heap) iterator p.dummy table state.array.entries.length := by
  have room := nativeIntegerTransientReferenceMatches_room allocations valid heap pool p.counts records objects roots temporary population matching (by omega)
  intro position pointer read positive different
  have registered := nativeIntegerIteratorKeyRead_registered allocations _ p.dummy table (nativeLongDecodedValue heap) state.array.entries pool
    represented tableOwned active position pointer read positive different
  have reference := bank.references pointer registered
  refine ⟨p.counts pointer,
    nativeWordOwns_subview allocations _ _ (bank.payloads pointer registered).1 (nativeLongPayload_reference_subview pointer (p.sizes pointer)),
    reference.countRead, reference.positive, ?_, (nativeIntegerIteratorBankGeometry_counters p pool iterator geometry pointer registered).symm⟩
  have bound := room pointer registered
  omega

theorem nativeIntegerIteratorCursor_reference_next_exists
    (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (bank : NativeIntegerRegistryBank allocations heap p entries scratch longHashSymbol pool)
    (iterator : Nat) (geometry : NativeIntegerIteratorBankGeometry p pool iterator)
    (object table : Nat) (state : SourceSetStoredState Int)
    (ready : NativeSetReceiverReady p.dummy (nativeLongDecodedValue heap) object scratch ⟨allocations, nativeAlignedByteWordHeap heap, table, state⟩)
    (dummyPositive : 0 < p.dummy)
    (owned : NativeWordOwns allocations (nativeSetIteratorBuffer iterator))
    (separate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) (nativeSetTableBuffer table state.array.entries.length))
    (fields : NativeSetIteratorFields) (remaining : List (PythonSetProbeEntry Int))
    (cursor : NativeSetIteratorCursor (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) iterator object table state fields remaining)
    (active : ∀ slot, slot < state.array.entries.length → ∀ value pointer cached,
      sourceSetProbeArray state.array.entries slot = .active value pointer cached → pool pointer)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat)
    (roots : List (Nat × Nat)) (temporary : List Nat)
    (population : NativeReferenceSlots allocations heap (roots ++ nativeIntegerRegistryReferenceSlots records objects))
    (matching : NativeIntegerTransientReferenceMatches pool p.counts records objects roots temporary)
    (live : temporary.length ≤ 1)
    (setReference : NativeSetIteratorSetReferenceFields allocations (nativeAlignedByteWordHeap heap) iterator fields.setPointer) :
    ∃ pointer after result events counter deallocate,
      pointer.map (nativeLongDecodedValue heap) = (pythonSetNextScan (remaining.map sourceSetProbeSlot)).key ∧
      NativeSetIteratorReferenceNextRun allocations (nativeAlignedByteWordHeap heap) iterator fields p.dummy table state pointer false after result events
        (pythonSetNextScan (remaining.map sourceSetProbeSlot)).inspected counter deallocate ∧
      NativeSetIteratorWords after iterator result := by
  have keys := nativeIntegerIteratorCursor_key_reference_fields allocations valid heap p entries scratch longHashSymbol pool bank iterator geometry
    table state ready.represented.2.2.2.2.1 ready.storage.2.1 active records objects roots temporary population matching live
  exact nativeSetIteratorCursor_reference_next_exists p.dummy dummyPositive (nativeLongDecodedValue heap) scratch iterator object table state allocations
    (nativeAlignedByteWordHeap heap) ready owned separate fields remaining cursor keys setReference

theorem nativeIntegerIteratorYield_transient_bank
    (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (bank : NativeIntegerRegistryBank allocations heap p entries scratch longHashSymbol pool)
    (iterator : Nat) (geometry : NativeIntegerIteratorBankGeometry p pool iterator)
    (fields : NativeSetIteratorFields) (table : Nat) (state : SourceSetStoredState Int)
    (represented : NativeSetTableWords (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) table state.array.entries)
    (tableOwned : NativeWordOwns allocations (nativeSetTableBuffer table state.array.entries.length))
    (active : ∀ slot, slot < state.array.entries.length → ∀ value pointer cached,
      sourceSetProbeArray state.array.entries slot = .active value pointer cached → pool pointer)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat)
    (roots : List (Nat × Nat)) (temporary : List Nat)
    (population : NativeReferenceSlots allocations heap (roots ++ nativeIntegerRegistryReferenceSlots records objects))
    (matching : NativeIntegerTransientReferenceMatches pool p.counts records objects roots temporary)
    (live : temporary.length ≤ 1) (held : Nat)
    {after : NativeWordHeap} {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent} {inspected : Nat} {deallocate : Bool}
    (run : NativeSetIteratorReferenceNextRun allocations (nativeAlignedByteWordHeap heap) iterator fields p.dummy table state
      (some held) false after result events inspected (some held) deallocate)
    (slotIterator : ∀ slot, slot ∈ roots ++ nativeIntegerRegistryReferenceSlots records objects →
      NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) ⟨slot.1, 1⟩)
    (slotCounter : ∀ slot, slot ∈ roots ++ nativeIntegerRegistryReferenceSlots records objects →
      NativeWordBuffersDisjoint (nativeReferenceCountBuffer held) ⟨slot.1, 1⟩) :
    ∃ afterHeap, nativeAlignedByteWordHeap afterHeap = after ∧
      NativeOwnedByteLibraryRun allocations (events.map nativeWordMemoryEventBytes) heap afterHeap ∧ NativeByteHeapValid afterHeap ∧
      pool held ∧ deallocate = false ∧
      NativeIntegerRegistryBank allocations afterHeap (nativeIntegerReferenceCounterParameters p held true) entries scratch longHashSymbol pool ∧
      NativeReferenceSlots allocations afterHeap (roots ++ nativeIntegerRegistryReferenceSlots records objects) ∧
      NativeIntegerTransientReferenceMatches pool (nativeIntegerReferenceCounterParameters p held true).counts records objects roots (held :: temporary) ∧
      (∀ pointer, pool pointer → (nativeIntegerReferenceCounterParameters p held true).counts pointer + 2 < 2 ^ 63) ∧
      (∀ pointer, pool pointer → nativeLongDecodedValue afterHeap pointer = nativeLongDecodedValue heap pointer) := by
  obtain ⟨afterHeap, aligned, memory, currentValid, registered, noDeallocate, currentBank, values⟩ :=
    nativeIntegerIteratorYield_byte_bank allocations valid heap heapValid p entries scratch longHashSymbol pool bank iterator geometry fields table state
      represented tableOwned active held run
  have slotFrame (slot : Nat × Nat) (member : slot ∈ roots ++ nativeIntegerRegistryReferenceSlots records objects) :
      after slot.1 = nativeAlignedByteWordHeap heap slot.1 := by
    have atSlot : NativeWordMember (⟨slot.1, 1⟩ : NativeWordBuffer) slot.1 := by
      simpa only [nativeWordAddress, Nat.mul_zero, Nat.add_zero] using
        nativeWordAddress_member (⟨slot.1, 1⟩ : NativeWordBuffer) 0 (by change 0 < 1; decide)
    cases run with
    | yielded guard loads advance reference separate =>
      exact (nativeReferenceCountRun_frame allocations _ held reference _ (slotCounter slot member) slot.1 atSlot).trans
        (nativeSetIteratorAdvanceRun_frame allocations _ iterator fields p.dummy table _ advance _ (slotIterator slot member) slot.1 atSlot)
  have slots : NativeReferenceSlots allocations afterHeap (roots ++ nativeIntegerRegistryReferenceSlots records objects) := by
    refine ⟨population.1, ?_⟩
    intro slot member
    have old := population.2 slot member
    refine ⟨old.owned, old.inside, ?_⟩
    simp only [nativeWordAddress, Nat.mul_zero, Nat.add_zero] at old ⊢
    rw [aligned, slotFrame slot member]
    exact old.observed
  have exactCounts := nativeIntegerTransientReferenceMatches_acquire pool p.counts records objects roots temporary matching held
  have room := nativeIntegerTransientReferenceMatches_room allocations valid afterHeap pool _ records objects roots (held :: temporary) slots exactCounts
    (by simp only [List.length_cons]; omega)
  exact ⟨afterHeap, aligned, memory, currentValid, registered, noDeallocate, currentBank, slots, exactCounts, room, values⟩

theorem nativeIntegerIteratorCursor_next_byte_bank_exists
    (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (bank : NativeIntegerRegistryBank allocations heap p entries scratch longHashSymbol pool)
    (iterator : Nat) (geometry : NativeIntegerIteratorBankGeometry p pool iterator)
    (object table : Nat) (state : SourceSetStoredState Int)
    (ready : NativeSetReceiverReady p.dummy (nativeLongDecodedValue heap) object scratch ⟨allocations, nativeAlignedByteWordHeap heap, table, state⟩)
    (dummyPositive : 0 < p.dummy)
    (owned : NativeWordOwns allocations (nativeSetIteratorBuffer iterator))
    (separate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) (nativeSetTableBuffer table state.array.entries.length))
    (fields : NativeSetIteratorFields) (remaining : List (PythonSetProbeEntry Int))
    (cursor : NativeSetIteratorCursor (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) iterator object table state fields remaining)
    (active : ∀ slot, slot < state.array.entries.length → ∀ value pointer cached,
      sourceSetProbeArray state.array.entries slot = .active value pointer cached → pool pointer)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat)
    (roots : List (Nat × Nat)) (temporary : List Nat)
    (population : NativeReferenceSlots allocations heap (roots ++ nativeIntegerRegistryReferenceSlots records objects))
    (matching : NativeIntegerTransientReferenceMatches pool p.counts records objects roots temporary)
    (live : temporary.length ≤ 1)
    (setReference : NativeSetIteratorSetReferenceFields allocations (nativeAlignedByteWordHeap heap) iterator fields.setPointer)
    (slotIterator : ∀ slot, slot ∈ roots ++ nativeIntegerRegistryReferenceSlots records objects →
      NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) ⟨slot.1, 1⟩)
    (slotCounter : ∀ pointer, pool pointer → ∀ slot, slot ∈ roots ++ nativeIntegerRegistryReferenceSlots records objects →
      NativeWordBuffersDisjoint (nativeReferenceCountBuffer pointer) ⟨slot.1, 1⟩) :
    ∃ pointer after result events counter deallocate,
      pointer.map (nativeLongDecodedValue heap) = (pythonSetNextScan (remaining.map sourceSetProbeSlot)).key ∧
      NativeSetIteratorReferenceNextRun allocations (nativeAlignedByteWordHeap heap) iterator fields p.dummy table state pointer false after result events
        (pythonSetNextScan (remaining.map sourceSetProbeSlot)).inspected counter deallocate ∧
      NativeSetIteratorWords after iterator result ∧
      ∀ held, pointer = some held → counter = some held ∧ deallocate = false ∧
        ∃ afterHeap, nativeAlignedByteWordHeap afterHeap = after ∧
          NativeOwnedByteLibraryRun allocations (events.map nativeWordMemoryEventBytes) heap afterHeap ∧ NativeByteHeapValid afterHeap ∧
          pool held ∧ NativeIntegerRegistryBank allocations afterHeap (nativeIntegerReferenceCounterParameters p held true) entries scratch longHashSymbol pool ∧
          NativeReferenceSlots allocations afterHeap (roots ++ nativeIntegerRegistryReferenceSlots records objects) ∧
          NativeIntegerTransientReferenceMatches pool (nativeIntegerReferenceCounterParameters p held true).counts records objects roots (held :: temporary) ∧
          (∀ pointer, pool pointer → (nativeIntegerReferenceCounterParameters p held true).counts pointer + 2 < 2 ^ 63) ∧
          (∀ pointer, pool pointer → nativeLongDecodedValue afterHeap pointer = nativeLongDecodedValue heap pointer) := by
  obtain ⟨pointer, after, result, events, counter, deallocate, value, actual, words⟩ :=
    nativeIntegerIteratorCursor_reference_next_exists allocations valid heap p entries scratch longHashSymbol pool bank iterator geometry object table state
      ready dummyPositive owned separate fields remaining cursor active records objects roots temporary population matching live setReference
  refine ⟨pointer, after, result, events, counter, deallocate, value, actual, words, ?_⟩
  intro held returned
  have suffix : counter = some held ∧ deallocate = false := by
    rw [returned] at actual
    cases actual with
    | yielded guard loads advance reference iteratorSeparate => exact ⟨rfl, rfl⟩
  have yielded : NativeSetIteratorReferenceNextRun allocations (nativeAlignedByteWordHeap heap) iterator fields p.dummy table state
      (some held) false after result events (pythonSetNextScan (remaining.map sourceSetProbeSlot)).inspected (some held) deallocate := by
    simpa only [returned, suffix.1] using actual
  have registered : pool held := by
    cases yielded with
    | yielded guard loads advance reference iteratorSeparate =>
      obtain ⟨position, positive, different, read⟩ := nativeSetIteratorAdvanceRun_return_active allocations _ iterator fields p.dummy table _ held advance
      exact nativeIntegerIteratorKeyRead_registered allocations _ p.dummy table (nativeLongDecodedValue heap) state.array.entries pool
        ready.represented.2.2.2.2.1 ready.storage.2.1 active position held read positive different
  obtain ⟨afterHeap, aligned, memory, currentValid, present, noDeallocate, currentBank, slots, exactCounts, room, values⟩ :=
    nativeIntegerIteratorYield_transient_bank allocations valid heap heapValid p entries scratch longHashSymbol pool bank iterator geometry fields table state
      ready.represented.2.2.2.2.1 ready.storage.2.1 active records objects roots temporary population matching live held yielded slotIterator (slotCounter held registered)
  exact ⟨suffix.1, noDeallocate, afterHeap, aligned, memory, currentValid, present, currentBank, slots, exactCounts, room, values⟩

end LNF.Reducible
