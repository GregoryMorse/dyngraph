module

public import LNF.Reducible.SourceNativeIntegerTypedGraphAdd

public section

/-! Whole live integer payload views survive every represented resize choice.
Header/reference ownership follows from those original views. Integer tails
alone are not used to invent ownership of the preceding reference word. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

@[expose] def NativeIntegerPayloadOwners (allocations : List NativeWordBuffer) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) : Prop :=
  NativeWordOwns allocations (nativeLongPayloadBuffer p.queryPointer (p.sizes p.queryPointer)) ∧
    ∀ slot, slot < entries.length → ∀ value pointer cached, sourceSetProbeArray entries slot = .active value pointer cached →
      NativeWordOwns allocations (nativeLongPayloadBuffer pointer (p.sizes pointer))

@[expose] def NativeIntegerRetainedOwners (allocations afterAllocations : List NativeWordBuffer) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) : Prop :=
  ∀ owner, owner ∈ allocations → 0 < owner.words →
    NativeWordBuffersDisjoint owner (nativeSetTableBuffer p.table entries.length) → owner ∈ afterAllocations

theorem nativeIntegerAddResizeGeometry_payload_owners (allocations : List NativeWordBuffer) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (scratch : Nat) (geometry : NativeIntegerAddResizeGeometry allocations p entries scratch) :
    NativeIntegerPayloadOwners allocations p entries :=
  ⟨geometry.query.1, fun slot inside value pointer cached active => (geometry.keys slot inside value pointer cached active).1⟩

theorem nativeLongPayload_header_subview (pointer : Nat) (size : Int) :
    NativeWordSubview (nativeObjectHeaderBuffer pointer) (nativeLongPayloadBuffer pointer size) :=
  ⟨0, by simp [nativeObjectHeaderBuffer, nativeLongPayloadBuffer],
    by change 0 + 2 ≤ 3 + (size.natAbs + 1) / 2; omega⟩

theorem nativeLongPayload_reference_subview (pointer : Nat) (size : Int) :
    NativeWordSubview (nativeReferenceCountBuffer pointer) (nativeLongPayloadBuffer pointer size) :=
  ⟨0, by simp [nativeReferenceCountBuffer, nativeLongPayloadBuffer],
    by change 0 + 1 ≤ 3 + (size.natAbs + 1) / 2; omega⟩

theorem nativeIntegerResizeProtectedFrame_payload_owners (allocations afterAllocations : List NativeWordBuffer)
    (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (scratch : Nat)
    (geometry : NativeIntegerAddResizeGeometry allocations p entries scratch)
    (frame : NativeIntegerResizeProtectedFrame allocations afterAllocations heap after p entries scratch) :
    NativeIntegerPayloadOwners afterAllocations p entries := by
  refine ⟨(frame _ geometry.query.1 (by change 0 < 3 + ((p.sizes p.queryPointer).natAbs + 1) / 2; omega)
    geometry.query.2.1 geometry.query.2.2.1 geometry.query.2.2.2).1, ?_⟩
  intro slot inside value pointer cached active
  have key := geometry.keys slot inside value pointer cached active
  exact (frame _ key.1 (by change 0 < 3 + ((p.sizes pointer).natAbs + 1) / 2; omega) key.2.1 key.2.2.1 key.2.2.2).1

end LNF.Reducible
