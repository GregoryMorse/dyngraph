module

public import LNF.NativeByteMemory

public section

/-! SAME initialized little-endian bytes realize aligned eight-byte word
stores. Projection excludes unaligned word starts; partial bytes yield no
initialized word. Store refinement is derived globally, not assumed after
execution. Compiler, allocator and installed ABI remain separate. -/

set_option autoImplicit false
namespace LNF

theorem nativeByteStoreLE_load8 (heap : NativeByteHeap) (address value : Nat) :
    nativeByteLoadLE (nativeByteStoreLE heap address 8 value) address 8 = some (value % 2 ^ 64) := by
  simp [nativeByteLoadLE, nativeByteStoreLE, nativeByteStore, Nat.add_assoc]
  omega

@[expose] def nativeAlignedByteWordHeap (heap : NativeByteHeap) : NativeWordHeap :=
  fun address => if address % 8 = 0 then nativeByteLoadLE heap address 8 else none

theorem nativeAlignedByteWordHeap_valid (heap : NativeByteHeap) (valid : NativeByteHeapValid heap) :
    NativeWordHeapValid (nativeAlignedByteWordHeap heap) := by
  intro address value found
  unfold nativeAlignedByteWordHeap at found
  split at found
  · exact nativeByteLoadLE_bound heap valid address 8 value found
  · cases found

theorem nativeAlignedByteWordHeap_at (heap : NativeByteHeap) (address : Nat) (aligned : address % 8 = 0) :
    nativeAlignedByteWordHeap heap address = nativeByteLoadLE heap address 8 := by simp [nativeAlignedByteWordHeap, aligned]

theorem nativeAlignedByteWordHeap_store (heap : NativeByteHeap) (address value : Nat) (aligned : address % 8 = 0) :
    nativeAlignedByteWordHeap (nativeByteStoreLE heap address 8 value) = nativeWordStore (nativeAlignedByteWordHeap heap) address value := by
  funext other
  by_cases same : other = address
  · subst other
    rw [nativeAlignedByteWordHeap_at _ address aligned, nativeByteStoreLE_load8, nativeWordStore_self]
  · rw [nativeWordStore_other _ address other value same]
    by_cases otherAligned : other % 8 = 0
    · rw [nativeAlignedByteWordHeap_at _ other otherAligned, nativeAlignedByteWordHeap_at _ other otherAligned]
      apply nativeByteLoadLE_frame
      intro byte lower upper
      apply nativeByteStoreLE_outside
      omega
    · simp [nativeAlignedByteWordHeap, otherAligned]

theorem nativeWordOwns_address_aligned (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (buffer : NativeWordBuffer) (owned : NativeWordOwns allocations buffer) (index : Nat) (_inside : index < buffer.words) :
    nativeWordAddress buffer index % 8 = 0 := by
  have baseAligned := (nativeWordOwns_valid allocations valid buffer owned).2.1
  unfold nativeWordAddress
  omega

theorem nativeOwnedWordRead_byte (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations) (heap : NativeByteHeap)
    (buffer : NativeWordBuffer) (index value : Nat)
    (read : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) buffer index value) :
    NativeOwnedByteRead allocations heap (nativeWordAddress buffer index) 8 value := by
  have aligned := nativeWordOwns_address_aligned allocations valid buffer read.owned index read.inside
  have inside := read.inside
  obtain ⟨owner, live, subview⟩ := read.owned
  have bounds := nativeWordSubview_bounds buffer owner subview
  refine ⟨⟨owner, live, ?_, ?_⟩, ?_⟩
  · change owner.base ≤ buffer.base + 8 * index; omega
  · change buffer.base + 8 * index + 8 ≤ owner.base + 8 * owner.words; omega
  · simpa only [nativeAlignedByteWordHeap_at heap _ aligned] using read.observed

theorem nativeOwnedWordStore_byte (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations) (heap : NativeByteHeap)
    (buffer : NativeWordBuffer) (index value : Nat) (owned : NativeWordOwns allocations buffer) (inside : index < buffer.words) :
    NativeOwnedByteStep allocations (.store (nativeWordAddress buffer index) 8 value) heap
      (nativeByteStoreLE heap (nativeWordAddress buffer index) 8 value) ∧
    nativeAlignedByteWordHeap (nativeByteStoreLE heap (nativeWordAddress buffer index) 8 value) =
      nativeWordStore (nativeAlignedByteWordHeap heap) (nativeWordAddress buffer index) value := by
  obtain ⟨owner, live, subview⟩ := owned
  have bounds := nativeWordSubview_bounds buffer owner subview
  refine ⟨.store heap _ 8 value ⟨owner, live, ?_, ?_⟩, nativeAlignedByteWordHeap_store heap _ value
    (nativeWordOwns_address_aligned allocations valid buffer ⟨owner, live, subview⟩ index inside)⟩
  · change owner.base ≤ buffer.base + 8 * index; omega
  · change buffer.base + 8 * index + 8 ≤ owner.base + 8 * owner.words; omega

end LNF
