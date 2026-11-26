module

public import LNF.Reducible.SourceNativeIntegerQueryRetarget

public section

/-! A different registered integer supplies only initial reads, live views,
numeric room and physical ranges. The SAME first add constructs its current
hash/count/header/payload fields through actual protected byte/owner frames. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

structure NativeIntegerRegisteredQuery (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (scratch pointer longHashSymbol : Nat) : Prop where
  different : pointer ≠ p.queryPointer
  notDummy : pointer ≠ p.dummy
  payload : NativeIntegerProtectedViewGeometry allocations p entries scratch (nativeLongPayloadBuffer pointer (p.sizes pointer))
  integerFields : NativeLongFields allocations heap pointer (p.sizes pointer) (p.digits pointer)
  hashDispatch : NativeLongHashDispatchFields allocations heap pointer p.intType longHashSymbol
  countRead : NativeOwnedByteRead allocations heap pointer 8 (p.counts pointer)
  positive : 0 < p.counts pointer
  bounded : p.counts pointer + 1 < 2 ^ 63
  richGeometry : NativeLongRichCompareGeometry pointer pointer p.intType p.trueObject p.falseObject
    (nativeThreadRecursionDepthAddress p.tstate) (nativeInterpreterRecursionLimitAddress p.layout p.interpreter) (p.sizes pointer) (p.sizes pointer)
  protectedRanges : ∀ buffer, buffer ∈ nativeSetLongRichProtectedBuffers pointer p.intType p.trueObject p.falseObject
    (nativeThreadRecursionDepthAddress p.tstate) (nativeInterpreterRecursionLimitAddress p.layout p.interpreter) (p.sizes pointer) → NativeByteBuffersDisjoint ⟨pointer, 8⟩ buffer
  currentSeparate : NativeByteBuffersDisjoint ⟨pointer, 8⟩ ⟨nativeRuntimeCurrentAddress p.layout, 8⟩
  interpreterSeparate : NativeByteBuffersDisjoint ⟨pointer, 8⟩ ⟨nativeThreadInterpreterAddress p.tstate, 8⟩
  previousSeparate : NativeWordBuffersDisjoint (nativeLongPayloadBuffer pointer (p.sizes pointer)) (nativeLongPayloadBuffer p.queryPointer (p.sizes p.queryPointer))
  keysSeparate : ∀ slot, slot < entries.length → ∀ value key cached, sourceSetProbeArray entries slot = .active value key cached → key ≠ pointer →
    NativeWordBuffersDisjoint (nativeLongPayloadBuffer pointer (p.sizes pointer)) (nativeLongPayloadBuffer key (p.sizes key))

@[expose] def NativeIntegerCurrentRegisteredQuery (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (scratch count : Nat) (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int) (pointer longHashSymbol : Nat) : Prop :=
  NativeIntegerCurrentHashClient result.allocations heap after p pointer longHashSymbol ∧
    NativeIntegerCurrentReferenceFields result.allocations after pointer (p.counts pointer) ∧
    NativeIntegerProtectedViewGeometry result.allocations (nativeIntegerNextProbeParameters after p count outcome result) result.state.array.entries scratch (nativeLongPayloadBuffer pointer (p.sizes pointer))

theorem nativeIntegerStoredAdd_current_registered_query (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (scratch count : Nat)
    (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int) (pointer longHashSymbol : Nat)
    (registered : NativeIntegerRegisteredQuery allocations heap p entries scratch pointer longHashSymbol)
    (typeGeometry : NativeIntegerProtectedViewGeometry allocations p entries scratch (nativeLongHashTypeBuffer p.intType))
    (frame : NativeIntegerAddProtectedFrame allocations result.allocations heap after p entries scratch)
    (tableGeometry : NativeSetCurrentTableGeometry allocations p.object p.table entries.length result)
    (nonUnicode : p.intType ≠ p.unicodeType) :
    NativeIntegerCurrentRegisteredQuery heap after p scratch count outcome result pointer longHashSymbol := by
  have subview := nativeLongTailBuffer_subview pointer (p.sizes pointer)
  have tailGeometry : NativeIntegerProtectedViewGeometry allocations p entries scratch (nativeLongTailBuffer pointer (p.sizes pointer)) :=
    ⟨nativeWordOwns_subview allocations _ _ registered.payload.owned subview,
      by
        have before := registered.payload.querySeparate
        have bounds := nativeWordSubview_bounds _ _ subview
        change p.queryPointer + 8 ≤ (nativeLongPayloadBuffer pointer (p.sizes pointer)).base ∨ (nativeLongPayloadBuffer pointer (p.sizes pointer)).base + 8 * (nativeLongPayloadBuffer pointer (p.sizes pointer)).words ≤ p.queryPointer at before
        change p.queryPointer + 8 ≤ (nativeLongTailBuffer pointer (p.sizes pointer)).base ∨ (nativeLongTailBuffer pointer (p.sizes pointer)).base + 8 * (nativeLongTailBuffer pointer (p.sizes pointer)).words ≤ p.queryPointer
        omega,
      nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) subview registered.payload.objectSeparate,
      nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) subview registered.payload.tableSeparate,
      nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) subview registered.payload.scratchSeparate⟩
  have client := nativeIntegerAddProtectedFrame_hash_client allocations result.allocations heap after p entries scratch pointer longHashSymbol frame
    ⟨tailGeometry, typeGeometry⟩ registered.integerFields registered.hashDispatch nonUnicode
  have retained := frame _ registered.payload.owned (by change 0 < 3 + ((p.sizes pointer).natAbs + 1) / 2; omega)
    registered.payload.querySeparate registered.payload.objectSeparate registered.payload.tableSeparate registered.payload.scratchSeparate
  have read := nativeOwnedByteRead_live_frame allocations result.allocations heap after _ retained.1 retained.2 pointer 8 (p.counts pointer) registered.countRead
    (Nat.le_refl _) (by change pointer + 8 ≤ pointer + 8 * (3 + ((p.sizes pointer).natAbs + 1) / 2); omega)
  have aligned := (nativeWordOwns_valid allocations valid _ registered.payload.owned).2.1
  have reference : NativeIntegerCurrentReferenceFields result.allocations after pointer (p.counts pointer) :=
    ⟨nativeWordOwns_subview result.allocations _ _ retained.1 (nativeLongPayload_header_subview pointer (p.sizes pointer)),
      by rw [nativeAlignedByteWordHeap_at after pointer aligned]; exact read.observed,
      registered.positive, by have bounded := registered.bounded; omega⟩
  exact ⟨client, reference, nativeIntegerStoredAdd_current_view_geometry allocations heap after p entries scratch count outcome result frame tableGeometry _
    (by change 0 < 3 + ((p.sizes pointer).natAbs + 1) / 2; omega) registered.payload⟩

end LNF.Reducible
