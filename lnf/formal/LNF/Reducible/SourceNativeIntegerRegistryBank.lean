module

public import LNF.Reducible.SourceNativeIntegerRegisteredGraphAdd

public section

/-! Ordinary fixed integer-registry observations and common type/shared live
views. Count observations are exact and signed, without promoting one current
increment of room into arbitrary future room. All views are initial geometry. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

structure NativeIntegerRegistryTypeGeometry (allocations : List NativeWordBuffer) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (scratch : Nat) (pool : Nat → Prop) : Prop where
  owned : NativeWordOwns allocations (nativeLongHashTypeBuffer p.intType)
  objectSeparate : NativeWordBuffersDisjoint (nativeSetObjectBuffer p.object) (nativeLongHashTypeBuffer p.intType)
  tableSeparate : NativeWordBuffersDisjoint (nativeSetTableBuffer p.table entries.length) (nativeLongHashTypeBuffer p.intType)
  scratchSeparate : NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) (nativeLongHashTypeBuffer p.intType)
  counters : ∀ pointer, pool pointer → NativeByteBuffersDisjoint ⟨pointer, 8⟩ ⟨(nativeLongHashTypeBuffer p.intType).base, 8 * (nativeLongHashTypeBuffer p.intType).words⟩

@[expose] def NativeIntegerRegistrySharedGeometry (allocations : List NativeWordBuffer) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (scratch : Nat) (pool : Nat → Prop) : Prop :=
  ∀ buffer, buffer ∈ nativeIntegerSharedFieldBuffers p → ∃ kept,
    NativeWordOwns allocations kept ∧
    NativeWordBuffersDisjoint (nativeSetObjectBuffer p.object) kept ∧
    NativeWordBuffersDisjoint (nativeSetTableBuffer p.table entries.length) kept ∧
    NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) kept ∧
    kept.base ≤ buffer.base ∧ buffer.base + buffer.bytes ≤ kept.base + 8 * kept.words ∧
    ∀ pointer, pool pointer → NativeByteBuffersDisjoint ⟨pointer, 8⟩ ⟨kept.base, 8 * kept.words⟩

structure NativeIntegerRegistryBank (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (scratch longHashSymbol : Nat) (pool : Nat → Prop) : Prop where
  integers : ∀ pointer, pool pointer → NativeLongFields allocations heap pointer (p.sizes pointer) (p.digits pointer)
  hashes : ∀ pointer, pool pointer → NativeLongHashDispatchFields allocations heap pointer p.intType longHashSymbol
  rich : ∀ pointer, pool pointer → NativeLongDispatchFields allocations heap pointer pointer p.intType p.longRichCompareSymbol p.flags
  references : ∀ pointer, pool pointer → NativeIntegerCurrentReferenceFields allocations heap pointer (p.counts pointer)
  payloads : ∀ pointer, pool pointer →
    NativeWordOwns allocations (nativeLongPayloadBuffer pointer (p.sizes pointer)) ∧
    NativeWordBuffersDisjoint (nativeSetObjectBuffer p.object) (nativeLongPayloadBuffer pointer (p.sizes pointer)) ∧
    NativeWordBuffersDisjoint (nativeSetTableBuffer p.table entries.length) (nativeLongPayloadBuffer pointer (p.sizes pointer)) ∧
    NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) (nativeLongPayloadBuffer pointer (p.sizes pointer))
  pairs : ∀ left, pool left → ∀ right, pool right → left ≠ right →
    NativeWordBuffersDisjoint (nativeLongPayloadBuffer left (p.sizes left)) (nativeLongPayloadBuffer right (p.sizes right))
  geometry : ∀ pointer, pool pointer → NativeLongRichCompareGeometry pointer pointer p.intType p.trueObject p.falseObject
    (nativeThreadRecursionDepthAddress p.tstate) (nativeInterpreterRecursionLimitAddress p.layout p.interpreter) (p.sizes pointer) (p.sizes pointer)
  protectedRanges : ∀ pointer, pool pointer → ∀ buffer, buffer ∈ nativeSetLongRichProtectedBuffers pointer p.intType p.trueObject p.falseObject
    (nativeThreadRecursionDepthAddress p.tstate) (nativeInterpreterRecursionLimitAddress p.layout p.interpreter) (p.sizes pointer) → NativeByteBuffersDisjoint ⟨pointer, 8⟩ buffer
  currentSeparate : ∀ pointer, pool pointer → NativeByteBuffersDisjoint ⟨pointer, 8⟩ ⟨nativeRuntimeCurrentAddress p.layout, 8⟩
  interpreterSeparate : ∀ pointer, pool pointer → NativeByteBuffersDisjoint ⟨pointer, 8⟩ ⟨nativeThreadInterpreterAddress p.tstate, 8⟩
  typeGeometry : NativeIntegerRegistryTypeGeometry allocations p entries scratch pool
  sharedGeometry : NativeIntegerRegistrySharedGeometry allocations p entries scratch pool
  threadFields : NativeThreadRecursionFields allocations heap p.layout p.tstate p.interpreter p.depth p.limit
  boolFields : NativeBooleanSingletonFields allocations heap p.trueObject p.falseObject p.boolType p.notImplemented p.trueCount p.falseCount
  room : p.depth + 1 ≤ p.limit
  limitBound : p.limit < 2 ^ 31
  nonUnicode : p.intType ≠ p.unicodeType
  active : ∀ slot, slot < entries.length → ∀ value pointer cached, sourceSetProbeArray entries slot = .active value pointer cached → pool pointer

theorem nativeIntegerRegistryTypeGeometry_selected (allocations : List NativeWordBuffer) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (scratch : Nat) (pool : Nat → Prop)
    (geometry : NativeIntegerRegistryTypeGeometry allocations p entries scratch pool) (selected : pool p.queryPointer) :
    NativeIntegerProtectedViewGeometry allocations p entries scratch (nativeLongHashTypeBuffer p.intType) :=
  ⟨geometry.owned, geometry.counters p.queryPointer selected, geometry.objectSeparate, geometry.tableSeparate, geometry.scratchSeparate⟩

theorem nativeIntegerRegistrySharedGeometry_selected (allocations : List NativeWordBuffer) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (scratch : Nat) (pool : Nat → Prop)
    (geometry : NativeIntegerRegistrySharedGeometry allocations p entries scratch pool) (selected : pool p.queryPointer) :
    NativeIntegerSharedGeometry allocations p entries scratch := by
  intro buffer member
  obtain ⟨kept, owned, objectSeparate, tableSeparate, scratchSeparate, lower, upper, counters⟩ := geometry buffer member
  exact ⟨kept, ⟨owned, counters p.queryPointer selected, objectSeparate, tableSeparate, scratchSeparate⟩, lower, upper⟩

theorem nativeIntegerRegistryBank_hash_geometry (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (bank : NativeIntegerRegistryBank allocations heap p entries scratch longHashSymbol pool) (selected : pool p.queryPointer)
    (pointer : Nat) (present : pool pointer) : NativeIntegerHashClientGeometry allocations p entries scratch pointer := by
  have payload := bank.payloads pointer present
  have subview := nativeLongTailBuffer_subview pointer (p.sizes pointer)
  refine ⟨⟨nativeWordOwns_subview allocations _ _ payload.1 subview, ?_,
    nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) subview payload.2.1,
    nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) subview payload.2.2.1,
    nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) subview payload.2.2.2⟩,
    nativeIntegerRegistryTypeGeometry_selected allocations p entries scratch pool bank.typeGeometry selected⟩
  by_cases same : pointer = p.queryPointer
  · subst pointer
    exact Or.inl (by change p.queryPointer + 8 ≤ p.queryPointer + 8; omega)
  · have full := bank.pairs p.queryPointer selected pointer present (Ne.symm same)
    have ranges := nativeWordSubview_disjoint (nativeReferenceCountBuffer p.queryPointer) (nativeLongTailBuffer pointer (p.sizes pointer))
      (nativeLongPayloadBuffer p.queryPointer (p.sizes p.queryPointer)) (nativeLongPayloadBuffer pointer (p.sizes pointer))
      (nativeLongPayload_reference_subview _ _) subview full
    change p.queryPointer + 8 * 1 ≤ (nativeLongTailBuffer pointer (p.sizes pointer)).base ∨
      (nativeLongTailBuffer pointer (p.sizes pointer)).base + 8 * (nativeLongTailBuffer pointer (p.sizes pointer)).words ≤ p.queryPointer at ranges
    change p.queryPointer + 8 ≤ (nativeLongTailBuffer pointer (p.sizes pointer)).base ∨
      (nativeLongTailBuffer pointer (p.sizes pointer)).base + 8 * (nativeLongTailBuffer pointer (p.sizes pointer)).words ≤ p.queryPointer
    omega

end LNF.Reducible
