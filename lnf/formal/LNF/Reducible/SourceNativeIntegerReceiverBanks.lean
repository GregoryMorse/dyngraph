module

public import LNF.Reducible.SourceNativeIntegerRegistryGeometry

public section

/-! One actual current integer bank plus global current receiver geometry
derives the complete bank for EVERY receiver, preserving the same count map,
initialized fields and uniform shared witnesses. Peer active membership is
an ordinary source representation property, derived by the call constructor. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

@[expose] def NativeIntegerReceiverBanks (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (scratch longHashSymbol : Nat) (pool : Nat → Prop) (records : Nat → Option (Nat × SourceSetStoredState Int)) : Prop :=
  ∀ object table state, records object = some (table, state) →
    NativeIntegerRegistryBank allocations heap (nativeIntegerReceiverParameters p object table state.array.tableBits) state.array.entries scratch longHashSymbol pool

theorem nativeIntegerReceiverBanks_of_current (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (records : Nat → Option (Nat × SourceSetStoredState Int))
    (current : NativeIntegerRegistryBank allocations heap p entries scratch longHashSymbol pool)
    (payloads : NativeIntegerReceiverPayloadGeometry p pool records) (types : NativeIntegerReceiverTypeGeometry p records)
    (shared : NativeIntegerReceiverSharedGeometry allocations p scratch pool records)
    (active : ∀ object table state, records object = some (table, state) → ∀ slot, slot < state.array.entries.length →
      ∀ value pointer cached, sourceSetProbeArray state.array.entries slot = .active value pointer cached → pool pointer) :
    NativeIntegerReceiverBanks allocations heap p scratch longHashSymbol pool records := by
  intro object table state present
  have geometry := types object table state present
  exact ⟨current.integers, current.hashes, current.rich, current.references,
    (fun pointer member => ⟨(current.payloads pointer member).1, (payloads object table state present pointer member).1,
      (payloads object table state present pointer member).2, (current.payloads pointer member).2.2.2⟩),
    current.pairs, current.geometry, current.protectedRanges, current.currentSeparate, current.interpreterSeparate,
    ⟨current.typeGeometry.owned, geometry.1, geometry.2, current.typeGeometry.scratchSeparate, current.typeGeometry.counters⟩,
    nativeIntegerReceiverSharedGeometry_project allocations p scratch pool records shared object table state present,
    current.threadFields, current.boolFields, current.room, current.limitBound, current.nonUnicode, active object table state present⟩

end LNF.Reducible
