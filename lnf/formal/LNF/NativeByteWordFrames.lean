module

import LNF.NativeByteWordBridge
public import LNF.NativeByteLifetime

public section

/-! Equality of every byte of a retained view preserves its aligned word
projection, including uninitialized words. No initialized padding is assumed. -/

set_option autoImplicit false
namespace LNF

theorem nativeAlignedByteWordHeap_byte_frame (heap after : NativeByteHeap) (kept : NativeWordBuffer)
    (frame : ∀ byte, NativeByteAllocationMember kept byte → after byte = heap byte)
    (address : Nat) (member : NativeWordMember kept address) :
    nativeAlignedByteWordHeap after address = nativeAlignedByteWordHeap heap address := by
  obtain ⟨index, inside, same⟩ := nativeWordMember_index kept address member
  by_cases aligned : address % 8 = 0
  · rw [nativeAlignedByteWordHeap_at after address aligned, nativeAlignedByteWordHeap_at heap address aligned]
    apply nativeByteLoadLE_frame
    intro byte lower upper
    apply frame
    change kept.base ≤ byte ∧ byte < kept.base + 8 * kept.words
    unfold nativeWordAddress at same
    omega
  · simp only [nativeAlignedByteWordHeap, ite_eq_right aligned]

end LNF
