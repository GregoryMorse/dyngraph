module

public import LNF.NativeLongHashDispatch
public import LNF.NativeByteLifetimeFrames

public section

/-! Retained live views and actual protected byte frames derive initialized
current reads. Integer tails exclude the changing reference-count word while
retaining type, size and digit bytes, including uninitialized digit padding. -/

set_option autoImplicit false
namespace LNF

theorem nativeOwnedByteRead_live_frame (beforeAllocations afterAllocations : List NativeWordBuffer)
    (heap after : NativeByteHeap) (kept : NativeWordBuffer) (owned : NativeWordOwns afterAllocations kept)
    (frame : ∀ byte, NativeByteAllocationMember kept byte → after byte = heap byte)
    (address width value : Nat) (read : NativeOwnedByteRead beforeAllocations heap address width value)
    (lower : kept.base ≤ address) (upper : address + width ≤ kept.base + 8 * kept.words) :
    NativeOwnedByteRead afterAllocations after address width value := by
  refine ⟨nativeByteOwns_word_range afterAllocations kept owned address width lower upper, ?_⟩
  have same := nativeByteLoadLE_frame heap after address width (by
    intro byte byteLower byteUpper
    exact frame byte ⟨Nat.le_trans lower byteLower, by omega⟩)
  exact same.trans read.observed

@[expose] def nativeLongTailBuffer (object : Nat) (size : Int) : NativeWordBuffer :=
  ⟨object + 8, 2 + (size.natAbs + 1) / 2⟩

theorem nativeLongTailBuffer_subview (object : Nat) (size : Int) :
    NativeWordSubview (nativeLongTailBuffer object size) (nativeLongPayloadBuffer object size) :=
  ⟨1, rfl, by change 1 + (2 + (size.natAbs + 1) / 2) ≤ 3 + (size.natAbs + 1) / 2; omega⟩

theorem nativeLongTailBuffer_extent (object : Nat) (size : Int) :
    object + 24 + 4 * size.natAbs ≤ (nativeLongTailBuffer object size).base + 8 * (nativeLongTailBuffer object size).words := by
  dsimp only [nativeLongTailBuffer]
  omega

theorem nativeLongFields_live_tail_frame (beforeAllocations afterAllocations : List NativeWordBuffer)
    (heap after : NativeByteHeap) (object : Nat) (size : Int) (digits : Nat → Nat)
    (fields : NativeLongFields beforeAllocations heap object size digits)
    (owned : NativeWordOwns afterAllocations (nativeLongTailBuffer object size))
    (frame : ∀ byte, NativeByteAllocationMember (nativeLongTailBuffer object size) byte → after byte = heap byte) :
    NativeLongFields afterAllocations after object size digits ∧
      nativeLongObjectValue after object = nativeLongObjectValue heap object ∧
      nativeLongDecodedValue after object = nativeLongDecodedValue heap object := by
  have extent := nativeLongTailBuffer_extent object size
  have current : NativeLongFields afterAllocations after object size digits := { fields with
    sizeRead := nativeOwnedByteRead_live_frame beforeAllocations afterAllocations heap after _ owned frame (object + 16) 8 _ fields.sizeRead
      (by change object + 8 ≤ object + 16; omega) (by omega)
    digitRead := by
      intro i inside
      exact nativeOwnedByteRead_live_frame beforeAllocations afterAllocations heap after _ owned frame _ 4 _ (fields.digitRead i inside)
        (by unfold nativeLongDigitAddress; change object + 8 ≤ object + 24 + 4 * i; omega)
        (by unfold nativeLongDigitAddress; omega) }
  exact ⟨current, (nativeLongObjectValue_fields afterAllocations after object size digits current).trans
      (nativeLongObjectValue_fields beforeAllocations heap object size digits fields).symm,
    (nativeLongDecodedValue_fields afterAllocations after object size digits current).trans
      (nativeLongDecodedValue_fields beforeAllocations heap object size digits fields).symm⟩

@[expose] def nativeLongHashTypeBuffer (intType : Nat) : NativeWordBuffer := ⟨intType, 26⟩

theorem nativeLongHashDispatchFields_live_frame (beforeAllocations afterAllocations : List NativeWordBuffer)
    (heap after : NativeByteHeap) (object intType longHashSymbol : Nat) (size : Int)
    (fields : NativeLongHashDispatchFields beforeAllocations heap object intType longHashSymbol)
    (objectOwned : NativeWordOwns afterAllocations (nativeLongTailBuffer object size))
    (objectFrame : ∀ byte, NativeByteAllocationMember (nativeLongTailBuffer object size) byte → after byte = heap byte)
    (typeOwned : NativeWordOwns afterAllocations (nativeLongHashTypeBuffer intType))
    (typeFrame : ∀ byte, NativeByteAllocationMember (nativeLongHashTypeBuffer intType) byte → after byte = heap byte) :
    NativeLongHashDispatchFields afterAllocations after object intType longHashSymbol := by
  refine { fields with
    objectType := nativeOwnedByteRead_live_frame beforeAllocations afterAllocations heap after _ objectOwned objectFrame (object + 8) 8 intType fields.objectType
      (Nat.le_refl _) ?_
    hashSlot := nativeOwnedByteRead_live_frame beforeAllocations afterAllocations heap after _ typeOwned typeFrame (intType + 120) 8 longHashSymbol fields.hashSlot ?_ ?_ }
  · change object + 8 + 8 ≤ object + 8 + 8 * (2 + (size.natAbs + 1) / 2); omega
  · change intType ≤ intType + 120; omega
  · change intType + 120 + 8 ≤ intType + 8 * 26; omega

theorem nativeLongDispatchFields_live_frame (beforeAllocations afterAllocations : List NativeWordBuffer)
    (heap after : NativeByteHeap) (leftObject rightObject intType longRichCompareSymbol flags : Nat) (leftSize rightSize : Int)
    (fields : NativeLongDispatchFields beforeAllocations heap leftObject rightObject intType longRichCompareSymbol flags)
    (leftOwned : NativeWordOwns afterAllocations (nativeLongTailBuffer leftObject leftSize))
    (leftFrame : ∀ byte, NativeByteAllocationMember (nativeLongTailBuffer leftObject leftSize) byte → after byte = heap byte)
    (rightOwned : NativeWordOwns afterAllocations (nativeLongTailBuffer rightObject rightSize))
    (rightFrame : ∀ byte, NativeByteAllocationMember (nativeLongTailBuffer rightObject rightSize) byte → after byte = heap byte)
    (typeOwned : NativeWordOwns afterAllocations (nativeLongHashTypeBuffer intType))
    (typeFrame : ∀ byte, NativeByteAllocationMember (nativeLongHashTypeBuffer intType) byte → after byte = heap byte) :
    NativeLongDispatchFields afterAllocations after leftObject rightObject intType longRichCompareSymbol flags := by
  refine { fields with
    leftType := nativeOwnedByteRead_live_frame beforeAllocations afterAllocations heap after _ leftOwned leftFrame (leftObject + 8) 8 intType fields.leftType
      (Nat.le_refl _) ?_
    rightType := nativeOwnedByteRead_live_frame beforeAllocations afterAllocations heap after _ rightOwned rightFrame (rightObject + 8) 8 intType fields.rightType
      (Nat.le_refl _) ?_
    richSlot := nativeOwnedByteRead_live_frame beforeAllocations afterAllocations heap after _ typeOwned typeFrame (intType + 200) 8 longRichCompareSymbol fields.richSlot ?_ ?_
    typeFlags := nativeOwnedByteRead_live_frame beforeAllocations afterAllocations heap after _ typeOwned typeFrame (intType + 168) 8 flags fields.typeFlags ?_ ?_ }
  · change leftObject + 8 + 8 ≤ leftObject + 8 + 8 * (2 + (leftSize.natAbs + 1) / 2); omega
  · change rightObject + 8 + 8 ≤ rightObject + 8 + 8 * (2 + (rightSize.natAbs + 1) / 2); omega
  · change intType ≤ intType + 200; omega
  · change intType + 200 + 8 ≤ intType + 8 * 26; omega
  · change intType ≤ intType + 168; omega
  · change intType + 168 + 8 ≤ intType + 8 * 26; omega

end LNF
