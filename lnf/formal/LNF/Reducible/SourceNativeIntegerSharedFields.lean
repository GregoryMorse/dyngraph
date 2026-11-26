module

public import LNF.Reducible.SourceNativeIntegerReferencedGraphAdd

public section

/-! Initial owned enclosing views and ordinary range separation retain the
shared Boolean headers and thread fields through the SAME add/resize packet.
Four-byte fields need only their initialized bytes, not initialized padding. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

@[expose] def nativeIntegerSharedFieldBuffers (p : NativeIntegerProbeParameters) : List NativeByteBuffer :=
  [⟨p.trueObject, 16⟩, ⟨p.falseObject, 16⟩,
    ⟨nativeRuntimeCurrentAddress p.layout, 8⟩,
    ⟨nativeThreadInterpreterAddress p.tstate, 8⟩,
    ⟨nativeThreadRecursionDepthAddress p.tstate, 4⟩,
    ⟨nativeInterpreterRecursionLimitAddress p.layout p.interpreter, 4⟩]

@[expose] def NativeIntegerSharedGeometry (allocations : List NativeWordBuffer) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (scratch : Nat) : Prop :=
  ∀ buffer, buffer ∈ nativeIntegerSharedFieldBuffers p → ∃ kept,
    NativeIntegerProtectedViewGeometry allocations p entries scratch kept ∧
      kept.base ≤ buffer.base ∧ buffer.base + buffer.bytes ≤ kept.base + 8 * kept.words

theorem nativeIntegerAddProtectedFrame_byte_read (allocations afterAllocations : List NativeWordBuffer)
    (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (scratch : Nat)
    (frame : NativeIntegerAddProtectedFrame allocations afterAllocations heap after p entries scratch)
    (kept : NativeWordBuffer) (geometry : NativeIntegerProtectedViewGeometry allocations p entries scratch kept)
    (address width value : Nat) (read : NativeOwnedByteRead allocations heap address width value)
    (positive : 0 < width) (lower : kept.base ≤ address) (upper : address + width ≤ kept.base + 8 * kept.words) :
    NativeOwnedByteRead afterAllocations after address width value := by
  have retained := frame kept geometry.owned (by omega) geometry.querySeparate geometry.objectSeparate geometry.tableSeparate geometry.scratchSeparate
  exact nativeOwnedByteRead_live_frame allocations afterAllocations heap after kept retained.1 retained.2 address width value read lower upper

theorem nativeIntegerAddProtectedFrame_shared_fields (allocations afterAllocations : List NativeWordBuffer)
    (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (scratch : Nat)
    (frame : NativeIntegerAddProtectedFrame allocations afterAllocations heap after p entries scratch)
    (geometry : NativeIntegerSharedGeometry allocations p entries scratch)
    (thread : NativeThreadRecursionFields allocations heap p.layout p.tstate p.interpreter p.depth p.limit)
    (booleans : NativeBooleanSingletonFields allocations heap p.trueObject p.falseObject p.boolType p.notImplemented p.trueCount p.falseCount) :
    NativeThreadRecursionFields afterAllocations after p.layout p.tstate p.interpreter p.depth p.limit ∧
      NativeBooleanSingletonFields afterAllocations after p.trueObject p.falseObject p.boolType p.notImplemented p.trueCount p.falseCount := by
  have currentRead (buffer : NativeByteBuffer) (member : buffer ∈ nativeIntegerSharedFieldBuffers p)
      (address width value : Nat) (read : NativeOwnedByteRead allocations heap address width value)
      (positive : 0 < width) (lower : buffer.base ≤ address) (upper : address + width ≤ buffer.base + buffer.bytes) :
      NativeOwnedByteRead afterAllocations after address width value := by
    obtain ⟨kept, protectedView, keptLower, keptUpper⟩ := geometry buffer member
    exact nativeIntegerAddProtectedFrame_byte_read allocations afterAllocations heap after p entries scratch frame kept protectedView
      address width value read positive (Nat.le_trans keptLower lower) (Nat.le_trans upper keptUpper)
  refine ⟨{ thread with
    currentRead := currentRead ⟨nativeRuntimeCurrentAddress p.layout, 8⟩ (by simp [nativeIntegerSharedFieldBuffers]) _ 8 _ thread.currentRead (by decide) (Nat.le_refl _) (Nat.le_refl _)
    interpreterRead := currentRead ⟨nativeThreadInterpreterAddress p.tstate, 8⟩ (by simp [nativeIntegerSharedFieldBuffers]) _ 8 _ thread.interpreterRead (by decide) (Nat.le_refl _) (Nat.le_refl _)
    depthRead := currentRead ⟨nativeThreadRecursionDepthAddress p.tstate, 4⟩ (by simp [nativeIntegerSharedFieldBuffers]) _ 4 _ thread.depthRead (by decide) (Nat.le_refl _) (Nat.le_refl _)
    limitRead := currentRead ⟨nativeInterpreterRecursionLimitAddress p.layout p.interpreter, 4⟩ (by simp [nativeIntegerSharedFieldBuffers]) _ 4 _ thread.limitRead (by decide) (Nat.le_refl _) (Nat.le_refl _) },
    { booleans with
    trueRead := currentRead ⟨p.trueObject, 16⟩ (by simp [nativeIntegerSharedFieldBuffers]) _ 8 _ booleans.trueRead (by decide) (Nat.le_refl _) (by change p.trueObject + 8 ≤ p.trueObject + 16; omega)
    falseRead := currentRead ⟨p.falseObject, 16⟩ (by simp [nativeIntegerSharedFieldBuffers]) _ 8 _ booleans.falseRead (by decide) (Nat.le_refl _) (by change p.falseObject + 8 ≤ p.falseObject + 16; omega)
    trueType := currentRead ⟨p.trueObject, 16⟩ (by simp [nativeIntegerSharedFieldBuffers]) _ 8 _ booleans.trueType (by decide) (by change p.trueObject ≤ p.trueObject + 8; omega) (by change p.trueObject + 8 + 8 ≤ p.trueObject + 16; omega)
    falseType := currentRead ⟨p.falseObject, 16⟩ (by simp [nativeIntegerSharedFieldBuffers]) _ 8 _ booleans.falseType (by decide) (by change p.falseObject ≤ p.falseObject + 8; omega) (by change p.falseObject + 8 + 8 ≤ p.falseObject + 16; omega) }⟩

end LNF.Reducible
