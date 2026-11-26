module

import LNF.NativeByteReadFrames
public import LNF.Reducible.SourceNativeIntegerHashedGraphAdd

public section

/-! Generic physical clients retain ownership and every byte through the
actual query increment, virgin stores and computed resize. Input range
separation is ordinary geometry, rather than a desired after-heap frame. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

@[expose] def NativeIntegerResizeProtectedFrame (allocations afterAllocations : List NativeWordBuffer)
    (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (scratch : Nat) : Prop :=
  ∀ kept, NativeWordOwns allocations kept → 0 < kept.words →
    NativeWordBuffersDisjoint (nativeSetObjectBuffer p.object) kept →
    NativeWordBuffersDisjoint (nativeSetTableBuffer p.table entries.length) kept →
    NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) kept →
    NativeWordOwns afterAllocations kept ∧ ∀ byte, NativeByteAllocationMember kept byte → after byte = heap byte

@[expose] def NativeIntegerAddProtectedFrame (allocations afterAllocations : List NativeWordBuffer)
    (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (scratch : Nat) : Prop :=
  ∀ kept, NativeWordOwns allocations kept → 0 < kept.words →
    NativeByteBuffersDisjoint ⟨p.queryPointer, 8⟩ ⟨kept.base, 8 * kept.words⟩ →
    NativeWordBuffersDisjoint (nativeSetObjectBuffer p.object) kept →
    NativeWordBuffersDisjoint (nativeSetTableBuffer p.table entries.length) kept →
    NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) kept →
    NativeWordOwns afterAllocations kept ∧ ∀ byte, NativeByteAllocationMember kept byte → after byte = heap byte

theorem nativeIntegerAddVirginCurrentPost_protected_frame (allocations : List NativeWordBuffer) (heap after : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int) (count index scratch : Nat)
    (post : NativeIntegerAddVirginCurrentPost allocations heap after p state count index) (inside : index < state.array.entries.length) :
    NativeIntegerAddProtectedFrame allocations allocations heap after p state.array.entries scratch := by
  intro kept owned positive querySeparate objectSeparate tableSeparate scratchSeparate
  have header : NativeByteBuffersDisjoint ⟨p.object, 64⟩ ⟨kept.base, 8 * kept.words⟩ := by
    change p.object + 200 ≤ kept.base ∨ kept.base + 8 * kept.words ≤ p.object at objectSeparate
    change p.object + 64 ≤ kept.base ∨ kept.base + 8 * kept.words ≤ p.object
    omega
  have table : NativeByteBuffersDisjoint ⟨p.table, 16 * state.array.entries.length⟩ ⟨kept.base, 8 * kept.words⟩ := by
    change p.table + 8 * (2 * state.array.entries.length) ≤ kept.base ∨ kept.base + 8 * kept.words ≤ p.table at tableSeparate
    change p.table + 16 * state.array.entries.length ≤ kept.base ∨ kept.base + 8 * kept.words ≤ p.table
    omega
  have mutation := nativeOwnedByteLibraryRun_range_frame allocations post.writes ⟨kept.base, 8 * kept.words⟩
    (nativeSetAddPrefix_library_range_safe _ p.object p.table state.array.entries.length index p.queryPointer p.hash inside _ header table)
  refine ⟨owned, ?_⟩
  intro byte member
  have held := nativeByteStoreLE_outside heap p.queryPointer 8 (count + 1) byte (by
    change p.queryPointer + 8 ≤ kept.base ∨ kept.base + 8 * kept.words ≤ p.queryPointer at querySeparate
    unfold NativeByteAllocationMember at member
    omega)
  exact (mutation byte member.1 member.2).trans held

theorem nativeIntegerAddProtectedFrame_resize (allocations middleAllocations afterAllocations : List NativeWordBuffer)
    (heap middle after : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (scratch : Nat)
    (prefixFrame : NativeIntegerAddProtectedFrame allocations middleAllocations heap middle p entries scratch)
    (resize : NativeIntegerResizeProtectedFrame middleAllocations afterAllocations middle after p entries scratch) :
    NativeIntegerAddProtectedFrame allocations afterAllocations heap after p entries scratch := by
  intro kept owned positive querySeparate objectSeparate tableSeparate scratchSeparate
  have first := prefixFrame kept owned positive querySeparate objectSeparate tableSeparate scratchSeparate
  have last := resize kept first.1 positive objectSeparate tableSeparate scratchSeparate
  exact ⟨last.1, fun byte member => (last.2 byte member).trans (first.2 byte member)⟩

end LNF.Reducible
