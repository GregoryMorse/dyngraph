module

import LNF.NativeByteLifetimeFrames
public import LNF.Reducible.SourceNativeSetByteLifetime
import LNF.Reducible.SourceNativeSetResizeFrame

public section

/-! Byte and live-view frames at the SAME actual malloc and original-owner
retirement boundaries. Fresh allocation separation derives all old-client
frames; release frames depend on the original captured owner extent. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeSetTableMallocStep_byte_frames (malloc : Nat → Option Nat) (slots : Nat)
    {allocations afterAllocations : List NativeWordBuffer} {wordHeap after : NativeWordHeap} {outcome : Option Nat}
    (step : NativeSetTableMallocStep malloc slots allocations wordHeap outcome afterAllocations after)
    (heap : NativeByteHeap) (matching : wordHeap = nativeAlignedByteWordHeap heap) :
    ∃ afterHeap events, nativeAlignedByteWordHeap afterHeap = after ∧
      NativeByteLibraryLifetimeRun allocations heap events afterAllocations afterHeap ∧
      ∀ kept, NativeWordOwns allocations kept → NativeWordOwns afterAllocations kept ∧
        ∀ byte, NativeByteAllocationMember kept byte → afterHeap byte = heap byte := by
  cases step with
  | error failed =>
    exact ⟨heap, [.allocationFailure (slots * 16)], matching.symm,
      .next (.allocationFailure allocations heap _) (.done allocations heap), fun kept owned => ⟨owned, by intro byte member; rfl⟩⟩
  | success pointer returned allocation =>
    cases allocation with
    | allocate freshValid separate =>
      refine ⟨nativeByteInvalidateHeap heap (nativeSetTableBuffer pointer slots), [.allocate (nativeSetTableBuffer pointer slots)], ?_,
        .next (.allocate (.allocate allocations heap _ freshValid separate)) (.done _ _), ?_⟩
      · rw [nativeByteInvalidateHeap_projection heap _ freshValid.2.1, ← matching]; rfl
      · intro kept owned
        have disjoint := nativeByteOwns_fresh_disjoint allocations (nativeSetTableBuffer pointer slots) separate _ (nativeByteOwns_word_view allocations kept owned)
        exact ⟨nativeWordOwns_cons _ _ _ owned, fun byte member =>
          nativeByteInvalidateHeap_range_frame heap _ ⟨kept.base, 8 * kept.words⟩ disjoint byte member.1 member.2⟩

theorem nativeSetResizeExitStep_byte_frames (object original slots : Nat)
    {allocations afterAllocations : List NativeWordBuffer} {wordHeap after : NativeWordHeap}
    (step : NativeSetResizeExitStep object original slots allocations wordHeap afterAllocations after)
    (valid : NativeWordAllocationsValid allocations) (heap : NativeByteHeap) (matching : wordHeap = nativeAlignedByteWordHeap heap) :
    ∃ afterHeap events, nativeAlignedByteWordHeap afterHeap = after ∧
      NativeByteLibraryLifetimeRun allocations heap events afterAllocations afterHeap ∧
      ∀ kept, NativeWordOwns allocations kept → 0 < kept.words →
        NativeWordBuffersDisjoint (nativeSetTableBuffer original slots) kept →
        NativeWordOwns afterAllocations kept ∧ ∀ byte, NativeByteAllocationMember kept byte → afterHeap byte = heap byte := by
  cases step with
  | embedded same =>
    exact ⟨heap, [], matching.symm, .done allocations heap, fun kept owned positive separate => ⟨owned, by intro byte member; rfl⟩⟩
  | malloced large release =>
    cases release with
    | release live =>
      refine ⟨nativeByteInvalidateHeap heap (nativeSetTableBuffer original slots), [.release (nativeSetTableBuffer original slots)], ?_,
        .next (.release (.release allocations heap _ live)) (.done _ _), ?_⟩
      · rw [nativeByteInvalidateHeap_projection heap _ (valid.1 _ live).2.1, ← matching]
      · intro kept owned positive separate
        exact ⟨nativeWordRetireAllocations_owns allocations _ kept owned positive separate,
          fun byte member => nativeByteInvalidateHeap_range_frame heap (nativeSetTableBuffer original slots) ⟨kept.base, 8 * kept.words⟩ separate byte member.1 member.2⟩

end LNF.Reducible
