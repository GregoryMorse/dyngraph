module

public import LNF.Reducible.SourceNativeIntegerTransientReferences

public section

/-! Literal eight-byte INCREF and nonzero DECREF construct their current
integer/reference/type/thread/Boolean bank. The only byte write is the selected
counter; signed safety and nonzero release are explicit immediate conditions,
derived from current owning populations by the transient caller constructors. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

@[expose] def nativeIntegerReferenceCounterParameters (p : NativeIntegerProbeParameters) (held : Nat) (adding : Bool) : NativeIntegerProbeParameters :=
  {p with counts := nativeIntegerReferenceCounterCounts p.counts held adding}

theorem nativeIntegerReferenceCounter_protected_frame (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (scratch held value : Nat) :
    NativeIntegerAddProtectedFrame allocations allocations heap (nativeByteStoreLE heap held 8 value)
      (nativeIntegerHashClientParameters p held) entries scratch := by
  intro kept owned positive counterSeparate objectSeparate tableSeparate scratchSeparate
  refine ⟨owned, ?_⟩
  intro byte member
  change kept.base ≤ byte ∧ byte < kept.base + 8 * kept.words at member
  change held + 8 ≤ kept.base ∨ kept.base + 8 * kept.words ≤ held at counterSeparate
  exact nativeByteStoreLE_outside heap held 8 value byte (by omega)

theorem nativeIntegerReferenceCounter_registry_bank (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (bank : NativeIntegerRegistryBank allocations heap p entries scratch longHashSymbol pool) (held : Nat) (registered : pool held)
    (adding : Bool) (incrementBound : adding = true → p.counts held + 1 < 2 ^ 63) (releasePositive : adding = false → 1 < p.counts held) :
    let after := nativeByteStoreLE heap held 8 (nativeByteCountResult adding (p.counts held))
    let next := nativeIntegerReferenceCounterParameters p held adding
    NativeByteCountRun allocations heap held 8 adding (p.counts held) after
      [.read held 8 (p.counts held), .store held 8 (nativeByteCountResult adding (p.counts held))] ∧
    NativeReferenceCountRun allocations (nativeAlignedByteWordHeap heap) held adding (p.counts held) (nativeAlignedByteWordHeap after)
      (if adding then false else decide (p.counts held = 1))
      [.read (nativeReferenceCountBuffer held) 0 (p.counts held),
        .write (.store (nativeReferenceCountBuffer held) 0 (nativeReferenceCountResult adding (p.counts held)))] ∧
    NativeIntegerRegistryBank allocations after next entries scratch longHashSymbol pool ∧
      ∀ pointer, pool pointer → nativeLongDecodedValue after pointer = nativeLongDecodedValue heap pointer := by
  let value := nativeByteCountResult adding (p.counts held)
  let after := nativeByteStoreLE heap held 8 value
  let next := nativeIntegerReferenceCounterParameters p held adding
  let selected := nativeIntegerHashClientParameters p held
  have before := bank.references held registered
  have counterOwned := nativeWordOwns_subview allocations _ _ (bank.payloads held registered).1 (nativeLongPayload_reference_subview held (p.sizes held))
  have aligned := (nativeWordOwns_valid allocations valid _ counterOwned).2.1
  have wordRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeReferenceCountBuffer held) 0 (p.counts held) :=
    ⟨counterOwned, by change 0 < 1; decide, by simpa only [nativeWordAddress, nativeReferenceCountBuffer, Nat.mul_zero, Nat.add_zero] using before.countRead⟩
  have byteRead : NativeOwnedByteRead allocations heap held 8 (p.counts held) := by
    simpa only [nativeWordAddress, nativeReferenceCountBuffer, Nat.mul_zero, Nat.add_zero] using nativeOwnedWordRead_byte allocations valid heap _ _ _ wordRead
  have counter : NativeByteCountRun allocations heap held 8 adding (p.counts held) after
      [.read held 8 (p.counts held), .store held 8 value] := by
    cases adding with
    | true => exact .increase _ (Or.inr rfl) byteRead (incrementBound rfl)
    | false => exact .decrease _ (Or.inr rfl) byteRead before.positive before.countBound
  have wordCounter := nativeByteCountRun_reference_word allocations heap held counter counterOwned aligned before.positive
  have countFacts := nativeByteCountRun_result allocations heap held 8 counter
  have positive : 0 < value := by
    cases adding with
    | true => change 0 < p.counts held + 1; omega
    | false => have live := releasePositive rfl; change 0 < p.counts held - 1; omega
  have selectedBank := nativeIntegerRegistryBank_query allocations heap p entries scratch longHashSymbol pool bank held
  have frame := nativeIntegerReferenceCounter_protected_frame allocations heap p entries scratch held value
  have clients (pointer : Nat) (present : pool pointer) : NativeIntegerCurrentHashClient allocations heap after selected pointer longHashSymbol :=
    nativeIntegerAddProtectedFrame_hash_client allocations allocations heap after selected entries scratch pointer longHashSymbol frame
      (nativeIntegerRegistryBank_hash_geometry allocations heap selected entries scratch longHashSymbol pool selectedBank registered pointer present)
      (bank.integers pointer present) (bank.hashes pointer present) bank.nonUnicode
  have typeBefore := nativeIntegerRegistryTypeGeometry_selected allocations selected entries scratch pool selectedBank.typeGeometry registered
  have typeFrame := frame _ typeBefore.owned (by change 0 < 26; decide) typeBefore.querySeparate typeBefore.objectSeparate typeBefore.tableSeparate typeBefore.scratchSeparate
  have rich (pointer : Nat) (present : pool pointer) : NativeLongDispatchFields allocations after pointer pointer p.intType p.longRichCompareSymbol p.flags := by
    have geometry := nativeIntegerRegistryBank_hash_geometry allocations heap selected entries scratch longHashSymbol pool selectedBank registered pointer present
    have tail := frame _ geometry.1.owned (by change 0 < 2 + ((p.sizes pointer).natAbs + 1) / 2; omega)
      geometry.1.querySeparate geometry.1.objectSeparate geometry.1.tableSeparate geometry.1.scratchSeparate
    exact nativeLongDispatchFields_live_frame allocations allocations heap after pointer pointer p.intType p.longRichCompareSymbol p.flags
      (p.sizes pointer) (p.sizes pointer) (bank.rich pointer present) tail.1 tail.2 tail.1 tail.2 typeFrame.1 typeFrame.2
  have references (pointer : Nat) (present : pool pointer) : NativeIntegerCurrentReferenceFields allocations after pointer (next.counts pointer) := by
    have old := bank.references pointer present
    by_cases same : pointer = held
    · subst pointer
      have countSame : next.counts held = value := by simp only [next, nativeIntegerReferenceCounterParameters, nativeIntegerReferenceCounterCounts, ↓reduceIte]; rfl
      refine ⟨old.headerOwned, ?_, ?_, ?_⟩
      · rw [countSame, nativeAlignedByteWordHeap_at after held aligned]; exact countFacts.1
      · rw [countSame]; exact positive
      · rw [countSame]; exact countFacts.2
    · have countSame : next.counts pointer = p.counts pointer := by
        simp only [next, nativeIntegerReferenceCounterParameters, nativeIntegerReferenceCounterCounts, ite_eq_right same]
      refine ⟨old.headerOwned, ?_, by rw [countSame]; exact old.positive, by rw [countSame]; exact old.countBound⟩
      rw [countSame]
      change nativeAlignedByteWordHeap (nativeByteStoreLE heap held 8 value) pointer = some (p.counts pointer)
      rw [nativeAlignedByteWordHeap_store heap held value aligned, nativeWordStore_other (nativeAlignedByteWordHeap heap) held pointer value same]
      exact old.countRead
  have sharedBefore := nativeIntegerRegistrySharedGeometry_selected allocations selected entries scratch pool selectedBank.sharedGeometry registered
  have shared := nativeIntegerAddProtectedFrame_shared_fields allocations allocations heap after selected entries scratch frame sharedBefore bank.threadFields bank.boolFields
  refine ⟨counter, wordCounter, ⟨(fun pointer present => (clients pointer present).1), (fun pointer present => (clients pointer present).2.1), rich,
    references, bank.payloads, bank.pairs, bank.geometry, bank.protectedRanges, bank.currentSeparate, bank.interpreterSeparate,
    ⟨bank.typeGeometry.owned, bank.typeGeometry.objectSeparate, bank.typeGeometry.tableSeparate, bank.typeGeometry.scratchSeparate, bank.typeGeometry.counters⟩,
    bank.sharedGeometry, shared.1, shared.2, bank.room, bank.limitBound, bank.nonUnicode, bank.active⟩, ?_⟩
  intro pointer present
  exact (clients pointer present).2.2.2.1

end LNF.Reducible
