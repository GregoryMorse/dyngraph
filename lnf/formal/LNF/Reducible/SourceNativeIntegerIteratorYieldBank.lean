module

public import LNF.Reducible.SourceNativeIntegerIteratorPrefixBank

public section

/-! The SAME iterator prefix byte realization supplies the bank used by its
literal yielded-key INCREF. One complete byte run derives the current bank and
registered values, with no intermediate bank or wanted after-field input. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeOwnedByteLibraryRun_append (allocations : List NativeWordBuffer)
    {left right : List NativeByteLibraryMemoryEvent} {heap middle after : NativeByteHeap}
    (first : NativeOwnedByteLibraryRun allocations left heap middle)
    (second : NativeOwnedByteLibraryRun allocations right middle after) :
    NativeOwnedByteLibraryRun allocations (left ++ right) heap after := by
  induction first with
  | done => exact second
  | next step tail ih => exact .next step (ih second)

theorem nativeOwnedByteRun_library_scalar (allocations : List NativeWordBuffer)
    {events : List NativeByteMemoryEvent} {heap after : NativeByteHeap}
    (run : NativeOwnedByteRun allocations events heap after) :
    NativeOwnedByteLibraryRun allocations (events.map NativeByteLibraryMemoryEvent.scalar) heap after := by
  induction run with
  | done => exact .done _
  | next step tail ih => exact .next (.scalar step) ih

theorem nativeIntegerIteratorYield_byte_bank (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (bank : NativeIntegerRegistryBank allocations heap p entries scratch longHashSymbol pool) (iterator : Nat)
    (geometry : NativeIntegerIteratorBankGeometry p pool iterator) (fields : NativeSetIteratorFields) (table : Nat) (state : SourceSetStoredState Int)
    (represented : NativeSetTableWords (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) table state.array.entries)
    (tableOwned : NativeWordOwns allocations (nativeSetTableBuffer table state.array.entries.length))
    (active : ∀ slot, slot < state.array.entries.length → ∀ value pointer cached, sourceSetProbeArray state.array.entries slot = .active value pointer cached → pool pointer)
    (held : Nat) {after : NativeWordHeap} {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent} {inspected : Nat} {deallocate : Bool}
    (run : NativeSetIteratorReferenceNextRun allocations (nativeAlignedByteWordHeap heap) iterator fields p.dummy table state (some held) false after result events inspected (some held) deallocate) :
    ∃ afterHeap, nativeAlignedByteWordHeap afterHeap = after ∧
      NativeOwnedByteLibraryRun allocations (events.map nativeWordMemoryEventBytes) heap afterHeap ∧ NativeByteHeapValid afterHeap ∧
      pool held ∧ deallocate = false ∧
      NativeIntegerRegistryBank allocations afterHeap (nativeIntegerReferenceCounterParameters p held true) entries scratch longHashSymbol pool ∧
      ∀ pointer, pool pointer → nativeLongDecodedValue afterHeap pointer = nativeLongDecodedValue heap pointer := by
  cases run with
  | yielded guard loads advance reference iteratorSeparate =>
    obtain ⟨position, positive, different, read⟩ := nativeSetIteratorAdvanceRun_return_active allocations _ iterator fields p.dummy table _ held advance
    have registered := nativeIntegerIteratorKeyRead_registered allocations _ p.dummy table (nativeLongDecodedValue heap) state.array.entries pool represented tableOwned active
      position held read positive different
    have body := NativeSetIteratorNextRun.normal (objectValue := nativeLongDecodedValue heap) guard loads advance
    obtain ⟨phaseHeap, phaseMatching, prefixMemory, phaseValid, phaseBank, phaseValues, prefixFrame⟩ :=
      nativeSetIteratorNextRun_byte_bank allocations valid heap heapValid p entries scratch longHashSymbol pool bank iterator geometry fields table state body
    cases reference with
    | incref count referenceRead referencePositive bounded =>
      have observed := referenceRead.observed
      simp only [nativeWordAddress, nativeReferenceCountBuffer, Nat.mul_zero, Nat.add_zero] at observed
      have phaseCount := (phaseBank.references held registered).countRead
      rw [phaseMatching] at phaseCount
      have countSame := Option.some.inj (observed.symm.trans phaseCount)
      have incrementBound : p.counts held + 1 < 2 ^ 63 := by rw [← countSame]; exact bounded
      have actual := nativeIntegerReferenceCounter_registry_bank allocations valid phaseHeap p entries scratch longHashSymbol pool phaseBank held registered true
        (fun _ => incrementBound) (by intro impossible; cases impossible)
      let afterHeap := nativeByteStoreLE phaseHeap held 8 (p.counts held + 1)
      have counterOwned := nativeWordOwns_subview allocations _ _ (phaseBank.payloads held registered).1 (nativeLongPayload_reference_subview held (p.sizes held))
      have aligned := (nativeWordOwns_valid allocations valid _ counterOwned).2.1
      have matching := nativeAlignedByteWordHeap_store phaseHeap held (p.counts held + 1) aligned
      rw [phaseMatching] at matching
      have counterMemory := nativeOwnedByteRun_library_scalar allocations (nativeByteCountRun_memory allocations phaseHeap held 8 actual.1).1
      have memory := nativeOwnedByteLibraryRun_append allocations prefixMemory counterMemory
      refine ⟨afterHeap, ?_, ?_, nativeOwnedByteLibraryRun_valid allocations memory heapValid, registered, rfl, actual.2.2.1, ?_⟩
      · simpa only [countSame] using matching
      · simpa only [List.map_append, List.map_cons, List.map_nil, nativeWordMemoryEventBytes,
          nativeReferenceCountBuffer, nativeWordAddress, Nat.mul_zero, Nat.add_zero, countSame,
          nativeByteCountResult, afterHeap, ↓reduceIte] using memory
      · intro pointer present
        exact (actual.2.2.2 pointer present).trans (phaseValues pointer present)

end LNF.Reducible
