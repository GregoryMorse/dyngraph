module

public import LNF.NativeByteLifetime

public section

/-! Byte payload semantics of the EXISTING zero-memset and disjoint memcpy
primitive interface. Every byte of the original extent participates; aligned
word projections refine the same bulk events. External library/compiler/ABI
binding and machine costs are separate from these payload semantics. -/

set_option autoImplicit false
namespace LNF

@[expose] def nativeByteMemsetHeap (heap : NativeByteHeap) (buffer : NativeWordBuffer) : NativeByteHeap :=
  fun address => if NativeByteAllocationMember buffer address then some 0 else heap address

@[expose] def nativeByteMemcpyHeap (heap : NativeByteHeap) (source destination : NativeWordBuffer) : NativeByteHeap :=
  fun address => if NativeByteAllocationMember destination address then heap (source.base + (address - destination.base)) else heap address

theorem nativeByteLoadLE_translate (before after : NativeByteHeap) (beforeAddress afterAddress width : Nat)
    (frame : ∀ offset, offset < width → after (afterAddress + offset) = before (beforeAddress + offset)) :
    nativeByteLoadLE after afterAddress width = nativeByteLoadLE before beforeAddress width := by
  induction width generalizing beforeAddress afterAddress with
  | zero => rfl
  | succ width ih =>
    have first : after afterAddress = before beforeAddress := by simpa using frame 0 (by omega)
    simp only [nativeByteLoadLE]
    rw [first, ih (beforeAddress + 1) (afterAddress + 1) (by
      intro offset inside
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using frame (offset + 1) (by omega))]

theorem nativeByteLoadLE_zero_heap (address width : Nat) : nativeByteLoadLE (fun _ => some 0) address width = some 0 := by
  induction width generalizing address with
  | zero => rfl
  | succ width ih => simp [nativeByteLoadLE, ih]

theorem nativeByteMemsetHeap_valid (heap : NativeByteHeap) (valid : NativeByteHeapValid heap) (buffer : NativeWordBuffer) :
    NativeByteHeapValid (nativeByteMemsetHeap heap buffer) := by
  intro address value found
  unfold nativeByteMemsetHeap at found
  split at found
  · cases found; decide
  · exact valid address value found

theorem nativeByteMemcpyHeap_valid (heap : NativeByteHeap) (valid : NativeByteHeapValid heap) (source destination : NativeWordBuffer) :
    NativeByteHeapValid (nativeByteMemcpyHeap heap source destination) := by
  intro address value found
  unfold nativeByteMemcpyHeap at found
  split at found
  · exact valid _ value found
  · exact valid address value found

theorem nativeByteMemsetHeap_projection (heap : NativeByteHeap) (buffer : NativeWordBuffer) (aligned : buffer.base % 8 = 0) :
    nativeAlignedByteWordHeap (nativeByteMemsetHeap heap buffer) = nativeWordMemset (nativeAlignedByteWordHeap heap) buffer := by
  funext address
  by_cases addressAligned : address % 8 = 0
  · rw [nativeAlignedByteWordHeap_at _ address addressAligned]
    by_cases member : NativeWordMember buffer address
    · have inside : ∀ offset, offset < 8 → NativeByteAllocationMember buffer (address + offset) := by
        obtain ⟨index, indexInside, atIndex⟩ := nativeWordMember_index buffer address member
        intro offset offsetInside
        unfold NativeByteAllocationMember nativeWordAddress at *
        omega
      have zero : nativeByteLoadLE (nativeByteMemsetHeap heap buffer) address 8 = nativeByteLoadLE (fun _ => some 0) address 8 := by
        apply nativeByteLoadLE_translate
        intro offset offsetInside
        simp [nativeByteMemsetHeap, inside offset offsetInside]
      rw [zero, nativeByteLoadLE_zero_heap]
      simp [nativeWordMemset, member]
    · have separated : address + 8 ≤ buffer.base ∨ buffer.base + 8 * buffer.words ≤ address := by unfold NativeWordMember at member; omega
      rw [show nativeWordMemset (nativeAlignedByteWordHeap heap) buffer address = nativeAlignedByteWordHeap heap address from by simp [nativeWordMemset, member],
        nativeAlignedByteWordHeap_at heap address addressAligned]
      apply nativeByteLoadLE_frame
      intro byte lower upper
      have outside : ¬ NativeByteAllocationMember buffer byte := by unfold NativeByteAllocationMember; omega
      simp [nativeByteMemsetHeap, outside]
  · have outside : ¬ NativeWordMember buffer address := by unfold NativeWordMember; omega
    simp [nativeAlignedByteWordHeap, addressAligned, nativeWordMemset, outside]

theorem nativeByteMemcpyHeap_projection (heap : NativeByteHeap) (source destination : NativeWordBuffer)
    (sourceAligned : source.base % 8 = 0) (destinationAligned : destination.base % 8 = 0) :
    nativeAlignedByteWordHeap (nativeByteMemcpyHeap heap source destination) = nativeWordMemcpy (nativeAlignedByteWordHeap heap) source destination := by
  funext address
  by_cases addressAligned : address % 8 = 0
  · rw [nativeAlignedByteWordHeap_at _ address addressAligned]
    by_cases member : NativeWordMember destination address
    · obtain ⟨index, indexInside, atIndex⟩ := nativeWordMember_index destination address member
      have lower : destination.base ≤ address := member.1
      have inside : ∀ offset, offset < 8 → NativeByteAllocationMember destination (address + offset) := by
        intro offset offsetInside
        unfold NativeByteAllocationMember nativeWordAddress at *
        omega
      have copied : nativeByteLoadLE (nativeByteMemcpyHeap heap source destination) address 8 = nativeByteLoadLE heap (source.base + (address - destination.base)) 8 := by
        apply nativeByteLoadLE_translate
        intro offset offsetInside
        have same : source.base + (address + offset - destination.base) = source.base + (address - destination.base) + offset := by omega
        simp [nativeByteMemcpyHeap, inside offset offsetInside, same]
      have sourceAddressAligned : (source.base + (address - destination.base)) % 8 = 0 := by
        unfold nativeWordAddress at atIndex
        omega
      rw [copied]
      simp [nativeWordMemcpy, member, nativeAlignedByteWordHeap_at heap _ sourceAddressAligned]
    · have separated : address + 8 ≤ destination.base ∨ destination.base + 8 * destination.words ≤ address := by unfold NativeWordMember at member; omega
      rw [show nativeWordMemcpy (nativeAlignedByteWordHeap heap) source destination address = nativeAlignedByteWordHeap heap address from by simp [nativeWordMemcpy, member],
        nativeAlignedByteWordHeap_at heap address addressAligned]
      apply nativeByteLoadLE_frame
      intro byte lower upper
      have outside : ¬ NativeByteAllocationMember destination byte := by unfold NativeByteAllocationMember; omega
      simp [nativeByteMemcpyHeap, outside]
  · have outside : ¬ NativeWordMember destination address := by unfold NativeWordMember; omega
    simp [nativeAlignedByteWordHeap, addressAligned, nativeWordMemcpy, outside]

end LNF
