module

public import LNF.Reducible.SourceNativeIntegerStoredAddProtected
public import LNF.NativeByteReadFrames

public section

/-! Ordinary initial physical client geometry derives current normalized
integer bytes, type/hash-slot reads and a new hash provider on the SAME
after heap/owner list. Reference-count words are handled separately. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

structure NativeIntegerProtectedViewGeometry (allocations : List NativeWordBuffer) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (scratch : Nat) (kept : NativeWordBuffer) : Prop where
  owned : NativeWordOwns allocations kept
  querySeparate : NativeByteBuffersDisjoint ⟨p.queryPointer, 8⟩ ⟨kept.base, 8 * kept.words⟩
  objectSeparate : NativeWordBuffersDisjoint (nativeSetObjectBuffer p.object) kept
  tableSeparate : NativeWordBuffersDisjoint (nativeSetTableBuffer p.table entries.length) kept
  scratchSeparate : NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) kept

@[expose] def NativeIntegerHashClientGeometry (allocations : List NativeWordBuffer) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (scratch pointer : Nat) : Prop :=
  NativeIntegerProtectedViewGeometry allocations p entries scratch (nativeLongTailBuffer pointer (p.sizes pointer)) ∧
    NativeIntegerProtectedViewGeometry allocations p entries scratch (nativeLongHashTypeBuffer p.intType)

theorem nativeIntegerHashClientGeometry_query (allocations : List NativeWordBuffer) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (scratch : Nat) (geometry : NativeIntegerAddResizeGeometry allocations p entries scratch)
    (typeGeometry : NativeIntegerProtectedViewGeometry allocations p entries scratch (nativeLongHashTypeBuffer p.intType)) :
    NativeIntegerHashClientGeometry allocations p entries scratch p.queryPointer := by
  have subview := nativeLongTailBuffer_subview p.queryPointer (p.sizes p.queryPointer)
  exact ⟨⟨nativeWordOwns_subview allocations _ _ geometry.query.1 subview,
    Or.inl (by change p.queryPointer + 8 ≤ p.queryPointer + 8; omega),
    nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) subview geometry.query.2.1,
    nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) subview geometry.query.2.2.1,
    nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) subview geometry.query.2.2.2⟩, typeGeometry⟩

@[expose] def nativeIntegerHashClientParameters (p : NativeIntegerProbeParameters) (pointer : Nat) : NativeIntegerProbeParameters :=
  {p with queryPointer := pointer}

@[expose] def NativeIntegerCurrentHashClient (afterAllocations : List NativeWordBuffer)
    (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters) (pointer longHashSymbol : Nat) : Prop :=
  NativeLongFields afterAllocations after pointer (p.sizes pointer) (p.digits pointer) ∧
    NativeLongHashDispatchFields afterAllocations after pointer p.intType longHashSymbol ∧
    nativeLongObjectValue after pointer = nativeLongObjectValue heap pointer ∧
    nativeLongDecodedValue after pointer = nativeLongDecodedValue heap pointer ∧
    ∃ events, NativeIntegerHashProviderRun afterAllocations after (nativeIntegerHashClientParameters p pointer) longHashSymbol
      (pythonLongHash (nativeLongDecodedValue heap pointer)) events ∧
      NativeOwnedByteRun afterAllocations events after after ∧
      events.length = 4 + pythonLongHashReadCount (p.sizes pointer) (p.digits pointer) ∧ events.length ≤ 7 + (p.sizes pointer).natAbs

theorem nativeIntegerAddProtectedFrame_hash_client (allocations afterAllocations : List NativeWordBuffer)
    (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (scratch pointer longHashSymbol : Nat)
    (frame : NativeIntegerAddProtectedFrame allocations afterAllocations heap after p entries scratch)
    (geometry : NativeIntegerHashClientGeometry allocations p entries scratch pointer)
    (fields : NativeLongFields allocations heap pointer (p.sizes pointer) (p.digits pointer))
    (dispatch : NativeLongHashDispatchFields allocations heap pointer p.intType longHashSymbol)
    (nonUnicode : p.intType ≠ p.unicodeType) :
    NativeIntegerCurrentHashClient afterAllocations heap after p pointer longHashSymbol := by
  have tail := frame _ geometry.1.owned (by change 0 < 2 + ((p.sizes pointer).natAbs + 1) / 2; omega)
    geometry.1.querySeparate geometry.1.objectSeparate geometry.1.tableSeparate geometry.1.scratchSeparate
  have type := frame _ geometry.2.owned (by change 0 < 26; decide)
    geometry.2.querySeparate geometry.2.objectSeparate geometry.2.tableSeparate geometry.2.scratchSeparate
  have current := nativeLongFields_live_tail_frame allocations afterAllocations heap after pointer (p.sizes pointer) (p.digits pointer) fields tail.1 tail.2
  have currentDispatch := nativeLongHashDispatchFields_live_frame allocations afterAllocations heap after pointer p.intType longHashSymbol
    (p.sizes pointer) dispatch tail.1 tail.2 type.1 type.2
  obtain ⟨events, provider, memory, exactReads, bound, signed, notError⟩ := nativeIntegerHashProviderRun_exists afterAllocations after
    (nativeIntegerHashClientParameters p pointer) longHashSymbol currentDispatch nonUnicode current.1
  have sameHash : (nativeIntegerHashedParameters after (nativeIntegerHashClientParameters p pointer)).hash =
      pythonLongHash (nativeLongDecodedValue heap pointer) := congrArg pythonLongHash current.2.2
  rw [sameHash] at provider
  exact ⟨current.1, currentDispatch, current.2.1, current.2.2, events, provider, memory, exactReads, bound⟩

theorem nativeIntegerHashClientGeometry_active (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (scratch : Nat)
    (queryGeometry : NativeIntegerAddQueryGeometry p entries) (geometry : NativeIntegerAddResizeGeometry allocations p entries scratch)
    (typeGeometry : NativeIntegerProtectedViewGeometry allocations p entries scratch (nativeLongHashTypeBuffer p.intType))
    (slot : Nat) (inside : slot < entries.length) (value : Int) (pointer : Nat) (cached : Int)
    (active : sourceSetProbeArray entries slot = .active value pointer cached) :
    NativeIntegerHashClientGeometry allocations p entries scratch pointer := by
  have key := geometry.keys slot inside value pointer cached active
  have separate := queryGeometry.keys slot inside value pointer cached active
  have queryAligned := (nativeWordOwns_valid allocations valid _ geometry.query.1).2.1
  have keyAligned := (nativeWordOwns_valid allocations valid _ key.1).2.1
  have subview := nativeLongTailBuffer_subview pointer (p.sizes pointer)
  refine ⟨⟨nativeWordOwns_subview allocations _ _ key.1 subview, ?_,
    nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) subview key.2.1,
    nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) subview key.2.2.1,
    nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) subview key.2.2.2⟩, typeGeometry⟩
  change p.queryPointer % 8 = 0 at queryAligned
  change pointer % 8 = 0 at keyAligned
  have typeSeparate := separate.1
  have fieldsSeparate := separate.2
  change p.queryPointer + 8 ≤ pointer + 8 ∨ pointer + 16 ≤ p.queryPointer at typeSeparate
  change p.queryPointer + 8 ≤ pointer + 16 ∨ pointer + 16 + (8 + 4 * (p.sizes pointer).natAbs) ≤ p.queryPointer at fieldsSeparate
  change p.queryPointer + 8 ≤ pointer + 8 ∨ pointer + 8 + 8 * (2 + ((p.sizes pointer).natAbs + 1) / 2) ≤ p.queryPointer
  omega

end LNF.Reducible
