module

public import LNF.Reducible.SourceNativeIntegerIteratorTransient
import LNF.NativeByteFootprint
import LNF.NativeByteWordFrames

public section

/-! Ordinary initial iterator versus integer/type/shared range separation.
Actual byte frames transport the complete initialized bank and integer values
through an iterator prefix whose writes stay inside its own object. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

structure NativeIntegerIteratorBankGeometry (p : NativeIntegerProbeParameters) (pool : Nat → Prop) (iterator : Nat) : Prop where
  payloads : ∀ pointer, pool pointer → NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) (nativeLongPayloadBuffer pointer (p.sizes pointer))
  type : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) (nativeLongHashTypeBuffer p.intType)
  shared : ∀ buffer, buffer ∈ nativeIntegerSharedFieldBuffers p → NativeByteBuffersDisjoint ⟨iterator, 48⟩ buffer

theorem nativeIntegerIteratorBankGeometry_counters (p : NativeIntegerProbeParameters) (pool : Nat → Prop) (iterator : Nat)
    (geometry : NativeIntegerIteratorBankGeometry p pool iterator) :
    ∀ pointer, pool pointer → NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) (nativeReferenceCountBuffer pointer) := by
  intro pointer present
  exact nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) (nativeLongPayload_reference_subview pointer (p.sizes pointer)) (geometry.payloads pointer present)

theorem nativeIntegerRegistryBank_iterator_frame (allocations : List NativeWordBuffer) (heap after : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (bank : NativeIntegerRegistryBank allocations heap p entries scratch longHashSymbol pool) (iterator : Nat)
    (geometry : NativeIntegerIteratorBankGeometry p pool iterator)
    (frame : ∀ kept : NativeByteBuffer, NativeByteBuffersDisjoint ⟨iterator, 48⟩ kept →
      ∀ byte, kept.base ≤ byte → byte < kept.base + kept.bytes → after byte = heap byte) :
    NativeIntegerRegistryBank allocations after p entries scratch longHashSymbol pool ∧
      ∀ pointer, pool pointer → nativeLongDecodedValue after pointer = nativeLongDecodedValue heap pointer := by
  have payloadFrame (pointer : Nat) (present : pool pointer) :
      ∀ byte, NativeByteAllocationMember (nativeLongPayloadBuffer pointer (p.sizes pointer)) byte → after byte = heap byte := by
    intro byte member
    exact frame ⟨(nativeLongPayloadBuffer pointer (p.sizes pointer)).base, 8 * (nativeLongPayloadBuffer pointer (p.sizes pointer)).words⟩
      (geometry.payloads pointer present) byte member.1 member.2
  have tail (pointer : Nat) (present : pool pointer) := nativeWordOwns_subview allocations _ _ (bank.payloads pointer present).1
    (nativeLongTailBuffer_subview pointer (p.sizes pointer))
  have tailFrame (pointer : Nat) (present : pool pointer) :
      ∀ byte, NativeByteAllocationMember (nativeLongTailBuffer pointer (p.sizes pointer)) byte → after byte = heap byte := by
    have bounds := nativeWordSubview_bounds _ _ (nativeLongTailBuffer_subview pointer (p.sizes pointer))
    intro byte member
    exact payloadFrame pointer present byte ⟨Nat.le_trans bounds.1 member.1, Nat.lt_of_lt_of_le member.2 bounds.2⟩
  have typeFrame : ∀ byte, NativeByteAllocationMember (nativeLongHashTypeBuffer p.intType) byte → after byte = heap byte := by
    intro byte member
    exact frame ⟨(nativeLongHashTypeBuffer p.intType).base, 8 * (nativeLongHashTypeBuffer p.intType).words⟩ geometry.type byte member.1 member.2
  have integers (pointer : Nat) (present : pool pointer) := nativeLongFields_live_tail_frame allocations allocations heap after pointer (p.sizes pointer) (p.digits pointer)
    (bank.integers pointer present) (tail pointer present) (tailFrame pointer present)
  have hashes (pointer : Nat) (present : pool pointer) := nativeLongHashDispatchFields_live_frame allocations allocations heap after pointer p.intType longHashSymbol (p.sizes pointer)
    (bank.hashes pointer present) (tail pointer present) (tailFrame pointer present) bank.typeGeometry.owned typeFrame
  have rich (pointer : Nat) (present : pool pointer) := nativeLongDispatchFields_live_frame allocations allocations heap after pointer pointer p.intType p.longRichCompareSymbol p.flags
    (p.sizes pointer) (p.sizes pointer) (bank.rich pointer present) (tail pointer present) (tailFrame pointer present) (tail pointer present) (tailFrame pointer present)
    bank.typeGeometry.owned typeFrame
  have references (pointer : Nat) (present : pool pointer) : NativeIntegerCurrentReferenceFields allocations after pointer (p.counts pointer) := by
    have old := bank.references pointer present
    have atCounter : NativeWordMember (nativeLongPayloadBuffer pointer (p.sizes pointer)) pointer := by
      simpa only [nativeLongPayloadBuffer, nativeWordAddress, Nat.mul_zero, Nat.add_zero] using
        nativeWordAddress_member (nativeLongPayloadBuffer pointer (p.sizes pointer)) 0 (by change 0 < 3 + ((p.sizes pointer).natAbs + 1) / 2; omega)
    exact ⟨old.headerOwned, (nativeAlignedByteWordHeap_byte_frame heap after _ (payloadFrame pointer present) pointer atCounter).trans old.countRead, old.positive, old.countBound⟩
  have sharedRead (buffer : NativeByteBuffer) (member : buffer ∈ nativeIntegerSharedFieldBuffers p)
      (address width value : Nat) (read : NativeOwnedByteRead allocations heap address width value)
      (lower : buffer.base ≤ address) (upper : address + width ≤ buffer.base + buffer.bytes) : NativeOwnedByteRead allocations after address width value :=
    nativeOwnedByteRead_frame allocations heap after address width value read (by
      intro byte byteLower byteUpper
      exact frame buffer (geometry.shared buffer member) byte (Nat.le_trans lower byteLower) (by omega))
  have thread : NativeThreadRecursionFields allocations after p.layout p.tstate p.interpreter p.depth p.limit := { bank.threadFields with
    currentRead := sharedRead ⟨nativeRuntimeCurrentAddress p.layout, 8⟩ (by simp [nativeIntegerSharedFieldBuffers]) _ 8 _ bank.threadFields.currentRead (Nat.le_refl _) (Nat.le_refl _)
    interpreterRead := sharedRead ⟨nativeThreadInterpreterAddress p.tstate, 8⟩ (by simp [nativeIntegerSharedFieldBuffers]) _ 8 _ bank.threadFields.interpreterRead (Nat.le_refl _) (Nat.le_refl _)
    depthRead := sharedRead ⟨nativeThreadRecursionDepthAddress p.tstate, 4⟩ (by simp [nativeIntegerSharedFieldBuffers]) _ 4 _ bank.threadFields.depthRead (Nat.le_refl _) (Nat.le_refl _)
    limitRead := sharedRead ⟨nativeInterpreterRecursionLimitAddress p.layout p.interpreter, 4⟩ (by simp [nativeIntegerSharedFieldBuffers]) _ 4 _ bank.threadFields.limitRead (Nat.le_refl _) (Nat.le_refl _) }
  have booleans : NativeBooleanSingletonFields allocations after p.trueObject p.falseObject p.boolType p.notImplemented p.trueCount p.falseCount := { bank.boolFields with
    trueRead := sharedRead ⟨p.trueObject, 16⟩ (by simp [nativeIntegerSharedFieldBuffers]) _ 8 _ bank.boolFields.trueRead (Nat.le_refl _) (by change p.trueObject + 8 ≤ p.trueObject + 16; omega)
    falseRead := sharedRead ⟨p.falseObject, 16⟩ (by simp [nativeIntegerSharedFieldBuffers]) _ 8 _ bank.boolFields.falseRead (Nat.le_refl _) (by change p.falseObject + 8 ≤ p.falseObject + 16; omega)
    trueType := sharedRead ⟨p.trueObject, 16⟩ (by simp [nativeIntegerSharedFieldBuffers]) _ 8 _ bank.boolFields.trueType (by change p.trueObject ≤ p.trueObject + 8; omega) (by change p.trueObject + 8 + 8 ≤ p.trueObject + 16; omega)
    falseType := sharedRead ⟨p.falseObject, 16⟩ (by simp [nativeIntegerSharedFieldBuffers]) _ 8 _ bank.boolFields.falseType (by change p.falseObject ≤ p.falseObject + 8; omega) (by change p.falseObject + 8 + 8 ≤ p.falseObject + 16; omega) }
  exact ⟨⟨(fun pointer present => (integers pointer present).1), hashes, rich, references, bank.payloads, bank.pairs, bank.geometry, bank.protectedRanges,
    bank.currentSeparate, bank.interpreterSeparate, bank.typeGeometry, bank.sharedGeometry, thread, booleans, bank.room, bank.limitBound, bank.nonUnicode, bank.active⟩,
    fun pointer present => (integers pointer present).2.2⟩

end LNF.Reducible
