module

public import LNF.NativeByteFootprint

public section

/-! Protected live integer payloads survive actual allocation/release range
effects, including partially initialized containing words. Current ownership
and successful size/digit reads are derived from the retained whole view. -/

set_option autoImplicit false
namespace LNF

theorem nativeByteInvalidateHeap_range_frame (heap : NativeByteHeap) (owner : NativeWordBuffer) (kept : NativeByteBuffer)
    (separate : NativeByteBuffersDisjoint ⟨owner.base, 8 * owner.words⟩ kept) :
    ∀ byte, kept.base ≤ byte → byte < kept.base + kept.bytes → nativeByteInvalidateHeap heap owner byte = heap byte := by
  intro byte lower upper
  have outside : ¬ NativeByteAllocationMember owner byte := by
    change owner.base + 8 * owner.words ≤ kept.base ∨ kept.base + kept.bytes ≤ owner.base at separate
    unfold NativeByteAllocationMember
    omega
  simp only [nativeByteInvalidateHeap, outside, ite_false]

theorem nativeByteOwns_word_range (allocations : List NativeWordBuffer) (view : NativeWordBuffer)
    (owned : NativeWordOwns allocations view) (address width : Nat) (lower : view.base ≤ address)
    (upper : address + width ≤ view.base + 8 * view.words) : NativeByteOwns allocations ⟨address, width⟩ := by
  obtain ⟨owner, live, subview⟩ := owned
  have bounds := nativeWordSubview_bounds view owner subview
  exact ⟨owner, live, by dsimp; omega, by dsimp; omega⟩

@[expose] def nativeLongPayloadBuffer (object : Nat) (size : Int) : NativeWordBuffer := ⟨object, 3 + (size.natAbs + 1) / 2⟩

theorem nativeLongPayloadBuffer_extent (object : Nat) (size : Int) :
    object + 24 + 4 * size.natAbs ≤ (nativeLongPayloadBuffer object size).base + 8 * (nativeLongPayloadBuffer object size).words := by
  unfold nativeLongPayloadBuffer
  dsimp only
  omega

theorem nativeLongFields_live_payload_frame (beforeAllocations afterAllocations : List NativeWordBuffer)
    (heap after : NativeByteHeap) (object : Nat) (size : Int) (digits : Nat → Nat)
    (fields : NativeLongFields beforeAllocations heap object size digits)
    (owned : NativeWordOwns afterAllocations (nativeLongPayloadBuffer object size))
    (frame : ∀ byte, (nativeLongPayloadBuffer object size).base ≤ byte →
      byte < (nativeLongPayloadBuffer object size).base + 8 * (nativeLongPayloadBuffer object size).words → after byte = heap byte) :
    NativeLongFields afterAllocations after object size digits ∧
      nativeLongObjectValue after object = nativeLongObjectValue heap object ∧
      nativeLongDecodedValue after object = nativeLongDecodedValue heap object := by
  have extent := nativeLongPayloadBuffer_extent object size
  have sizeOwned := nativeByteOwns_word_range afterAllocations _ owned (object + 16) 8 (by change object ≤ object + 16; omega) (by omega)
  have sizeSame := nativeByteLoadLE_frame heap after (object + 16) 8 (by
    intro byte lower upper
    exact frame byte (by change object ≤ byte; omega) (by omega))
  have current : NativeLongFields afterAllocations after object size digits := { fields with
    sizeRead := ⟨sizeOwned, sizeSame.trans fields.sizeRead.observed⟩
    digitRead := by
      intro index inside
      have digitOwned := nativeByteOwns_word_range afterAllocations _ owned (nativeLongDigitAddress object index) 4
        (by unfold nativeLongDigitAddress; change object ≤ object + 24 + 4 * index; omega)
        (by unfold nativeLongDigitAddress; omega)
      have digitSame := nativeByteLoadLE_frame heap after (nativeLongDigitAddress object index) 4 (by
        intro byte lower upper
        unfold nativeLongDigitAddress at lower upper
        exact frame byte (by change object ≤ byte; omega) (by omega))
      exact ⟨digitOwned, digitSame.trans (fields.digitRead index inside).observed⟩ }
  exact ⟨current, (nativeLongObjectValue_fields afterAllocations after object size digits current).trans
      (nativeLongObjectValue_fields beforeAllocations heap object size digits fields).symm,
    (nativeLongDecodedValue_fields afterAllocations after object size digits current).trans
      (nativeLongDecodedValue_fields beforeAllocations heap object size digits fields).symm⟩

end LNF
