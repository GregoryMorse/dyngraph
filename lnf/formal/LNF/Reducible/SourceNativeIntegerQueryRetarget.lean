module

public import LNF.Reducible.SourceNativeIntegerNextGraphAdd

public section

/-! Ordinary integer payload separation derives both counter-to-query read
ranges. Current type reads and initial numeric rich geometry retarget the
same integer comparator to a different query without assuming its result. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeLongPayload_reference_fields_separate (left right : Nat) (leftSize rightSize : Int)
    (separate : NativeWordBuffersDisjoint (nativeLongPayloadBuffer left leftSize) (nativeLongPayloadBuffer right rightSize)) :
    NativeByteBuffersDisjoint ⟨left, 8⟩ ⟨right + 8, 8⟩ ∧
      NativeByteBuffersDisjoint ⟨left, 8⟩ ⟨right + 16, 8 + 4 * rightSize.natAbs⟩ := by
  have extent := nativeLongPayloadBuffer_extent right rightSize
  have whole : NativeByteBuffersDisjoint ⟨left, 8⟩ ⟨right, 8 * (3 + (rightSize.natAbs + 1) / 2)⟩ := by
    change left + 8 * (3 + (leftSize.natAbs + 1) / 2) ≤ right ∨ right + 8 * (3 + (rightSize.natAbs + 1) / 2) ≤ left at separate
    change left + 8 ≤ right ∨ right + 8 * (3 + (rightSize.natAbs + 1) / 2) ≤ left
    omega
  change right + 24 + 4 * rightSize.natAbs ≤ right + 8 * (3 + (rightSize.natAbs + 1) / 2) at extent
  exact ⟨nativeByteBuffersDisjoint_right_subrange _ _ _ whole (by change right ≤ right + 8; omega) (by change right + 8 + 8 ≤ right + 8 * (3 + (rightSize.natAbs + 1) / 2); omega),
    nativeByteBuffersDisjoint_right_subrange _ _ _ whole (by change right ≤ right + 16; omega) (by change right + 16 + (8 + 4 * rightSize.natAbs) ≤ right + 8 * (3 + (rightSize.natAbs + 1) / 2); omega)⟩

theorem nativeLongRichCompareGeometry_retarget (left oldQuery newQuery intType trueObject falseObject depthAddress limitAddress : Nat)
    (leftSize oldSize newSize : Int)
    (old : NativeLongRichCompareGeometry left oldQuery intType trueObject falseObject depthAddress limitAddress leftSize oldSize)
    (query : NativeLongRichCompareGeometry newQuery newQuery intType trueObject falseObject depthAddress limitAddress newSize newSize) :
    NativeLongRichCompareGeometry left newQuery intType trueObject falseObject depthAddress limitAddress leftSize newSize :=
  ⟨old.limit, old.leftType, query.rightType, old.richSlot, old.typeFlags, old.leftDigits, query.rightDigits, old.trueHeader, old.falseHeader⟩

theorem nativeIntegerProtectedRanges_retarget (p : NativeIntegerProbeParameters) (pointer query : Nat)
    (old : ∀ buffer, buffer ∈ nativeSetLongRichProtectedBuffers p.queryPointer p.intType p.trueObject p.falseObject
      (nativeThreadRecursionDepthAddress p.tstate) (nativeInterpreterRecursionLimitAddress p.layout p.interpreter) (p.sizes p.queryPointer) → NativeByteBuffersDisjoint ⟨pointer, 8⟩ buffer)
    (queryType : NativeByteBuffersDisjoint ⟨pointer, 8⟩ ⟨query + 8, 8⟩)
    (queryDigits : NativeByteBuffersDisjoint ⟨pointer, 8⟩ ⟨query + 16, 8 + 4 * (p.sizes query).natAbs⟩) :
    ∀ buffer, buffer ∈ nativeSetLongRichProtectedBuffers query p.intType p.trueObject p.falseObject
      (nativeThreadRecursionDepthAddress p.tstate) (nativeInterpreterRecursionLimitAddress p.layout p.interpreter) (p.sizes query) → NativeByteBuffersDisjoint ⟨pointer, 8⟩ buffer := by
  intro buffer member
  simp only [nativeSetLongRichProtectedBuffers, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact queryType
  · exact old _ (by simp [nativeSetLongRichProtectedBuffers])
  · exact old _ (by simp [nativeSetLongRichProtectedBuffers])
  · exact queryDigits
  · exact old _ (by simp [nativeSetLongRichProtectedBuffers])
  · exact old _ (by simp [nativeSetLongRichProtectedBuffers])
  · exact old _ (by simp [nativeSetLongRichProtectedBuffers])
  · exact old _ (by simp [nativeSetLongRichProtectedBuffers])

end LNF.Reducible
