module

public import LNF.Reducible.SourceNativeIntegerRegistryBank
import LNF.Reducible.SourceSetResizeEntryOrigin

public section

/-! SAME actual stored add, protected bytes, chosen destination and retained
owners preserve every fixed-registry integer and shared type/thread/Boolean
field. Exact counts use the actual branch update; future room is not assumed
or inferred from a signed current count. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerStoredAdd_registry_bank (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap after : NativeByteHeap) (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int) (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (bank : NativeIntegerRegistryBank allocations heap p state.array.entries scratch longHashSymbol pool) (selected : pool p.queryPointer)
    (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int)
    (post : NativePinnedIntegerStoredAddCurrentPost heap after p scratch (p.counts p.queryPointer) outcome result)
    (frame : NativeIntegerAddProtectedFrame allocations result.allocations heap after p state.array.entries scratch)
    (owners : NativeIntegerPayloadOwners result.allocations p state.array.entries)
    (tableGeometry : NativeSetCurrentTableGeometry allocations p.object p.table state.array.entries.length result)
    (bounded : p.counts p.queryPointer + 1 < 2 ^ 63) (hash : Int → Int) (malloc : Nat → Option Nat) (cost : SourceSetCallCost)
    (source : SourceSetStoredCallRun 16 hash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state outcome result.state cost)
    (allocation : SourceSetArrayAllocationValid 16 state.array) :
    NativeIntegerRegistryBank result.allocations after
      (nativeIntegerNextProbeParameters after p (p.counts p.queryPointer) outcome result) result.state.array.entries scratch longHashSymbol pool ∧
      ∀ pointer, pool pointer → NativeIntegerCurrentHashClient result.allocations heap after p pointer longHashSymbol := by
  let next := nativeIntegerNextProbeParameters after p (p.counts p.queryPointer) outcome result
  have typeBefore := nativeIntegerRegistryTypeGeometry_selected allocations p state.array.entries scratch pool bank.typeGeometry selected
  have typeFrame := frame _ typeBefore.owned (by change 0 < 26; decide) typeBefore.querySeparate typeBefore.objectSeparate typeBefore.tableSeparate typeBefore.scratchSeparate
  have clients (pointer : Nat) (present : pool pointer) : NativeIntegerCurrentHashClient result.allocations heap after p pointer longHashSymbol :=
    nativeIntegerAddProtectedFrame_hash_client allocations result.allocations heap after p state.array.entries scratch pointer longHashSymbol frame
      (nativeIntegerRegistryBank_hash_geometry allocations heap p state.array.entries scratch longHashSymbol pool bank selected pointer present)
      (bank.integers pointer present) (bank.hashes pointer present) bank.nonUnicode
  have payloadFrame (pointer : Nat) (present : pool pointer) (different : pointer ≠ p.queryPointer) :
      NativeWordOwns result.allocations (nativeLongPayloadBuffer pointer (p.sizes pointer)) ∧
        ∀ byte, NativeByteAllocationMember (nativeLongPayloadBuffer pointer (p.sizes pointer)) byte → after byte = heap byte := by
    have before := bank.payloads pointer present
    have full := bank.pairs p.queryPointer selected pointer present (Ne.symm different)
    have separate := nativeWordSubview_disjoint (nativeReferenceCountBuffer p.queryPointer) (nativeLongPayloadBuffer pointer (p.sizes pointer))
      (nativeLongPayloadBuffer p.queryPointer (p.sizes p.queryPointer)) (nativeLongPayloadBuffer pointer (p.sizes pointer))
      (nativeLongPayload_reference_subview _ _) (nativeWordSubview_refl _) full
    have byteSeparate : NativeByteBuffersDisjoint ⟨p.queryPointer, 8⟩ ⟨(nativeLongPayloadBuffer pointer (p.sizes pointer)).base, 8 * (nativeLongPayloadBuffer pointer (p.sizes pointer)).words⟩ := by
      change p.queryPointer + 8 * 1 ≤ (nativeLongPayloadBuffer pointer (p.sizes pointer)).base ∨
        (nativeLongPayloadBuffer pointer (p.sizes pointer)).base + 8 * (nativeLongPayloadBuffer pointer (p.sizes pointer)).words ≤ p.queryPointer at separate
      change p.queryPointer + 8 ≤ (nativeLongPayloadBuffer pointer (p.sizes pointer)).base ∨
        (nativeLongPayloadBuffer pointer (p.sizes pointer)).base + 8 * (nativeLongPayloadBuffer pointer (p.sizes pointer)).words ≤ p.queryPointer
      omega
    exact frame _ before.1 (by change 0 < 3 + ((p.sizes pointer).natAbs + 1) / 2; omega) byteSeparate before.2.1 before.2.2.1 before.2.2.2
  have currentPayload (pointer : Nat) (present : pool pointer) :
      NativeWordOwns result.allocations (nativeLongPayloadBuffer pointer (p.sizes pointer)) ∧
      NativeWordBuffersDisjoint (nativeSetObjectBuffer p.object) (nativeLongPayloadBuffer pointer (p.sizes pointer)) ∧
      NativeWordBuffersDisjoint (nativeSetTableBuffer result.destination result.state.array.entries.length) (nativeLongPayloadBuffer pointer (p.sizes pointer)) ∧
      NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) (nativeLongPayloadBuffer pointer (p.sizes pointer)) := by
    have before := bank.payloads pointer present
    have owned : NativeWordOwns result.allocations (nativeLongPayloadBuffer pointer (p.sizes pointer)) := by
      by_cases same : pointer = p.queryPointer
      · subst pointer; exact owners.1
      · exact (payloadFrame pointer present same).1
    exact ⟨owned, before.2.1,
      nativeSetCurrentTableGeometry_view_disjoint allocations p.object p.table state.array.entries.length result tableGeometry _ before.1 before.2.1 before.2.2.1,
      before.2.2.2⟩
  have currentReference (pointer : Nat) (present : pool pointer) : NativeIntegerCurrentReferenceFields result.allocations after pointer (next.counts pointer) := by
    have before := bank.references pointer present
    have payload := currentPayload pointer present
    have header := nativeWordOwns_subview result.allocations _ _ payload.1 (nativeLongPayload_header_subview pointer (p.sizes pointer))
    by_cases same : pointer = p.queryPointer
    · subst pointer
      have bounds := nativePinnedIntegerStoredAddQueryCount_bounds (p.counts p.queryPointer) before.positive bounded outcome
      exact ⟨header, by simpa only [next, nativeIntegerNextProbeParameters, nativeIntegerAddCurrentCounts, ↓reduceIte] using post.queryCount,
        by simpa only [next, nativeIntegerNextProbeParameters, nativeIntegerAddCurrentCounts, ↓reduceIte] using bounds.1,
        by simpa only [next, nativeIntegerNextProbeParameters, nativeIntegerAddCurrentCounts, ↓reduceIte] using bounds.2⟩
    · have sameCount : next.counts pointer = p.counts pointer := by
        change nativeIntegerAddCurrentCounts p (p.counts p.queryPointer) outcome pointer = p.counts pointer
        simp only [nativeIntegerAddCurrentCounts, ite_eq_right same]
      have originalRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeReferenceCountBuffer pointer) 0 (p.counts pointer) :=
        ⟨nativeWordOwns_subview allocations _ _ (bank.payloads pointer present).1 (nativeLongPayload_reference_subview pointer (p.sizes pointer)),
          by change 0 < 1; decide, by simpa only [nativeWordAddress, nativeReferenceCountBuffer, Nat.mul_zero, Nat.add_zero] using before.countRead⟩
      have originalByte := nativeOwnedWordRead_byte allocations valid heap _ _ _ originalRead
      have retained := payloadFrame pointer present same
      have currentByte := nativeOwnedByteRead_live_frame allocations result.allocations heap after _ retained.1 retained.2 pointer 8 (p.counts pointer)
        (by simpa only [nativeWordAddress, nativeReferenceCountBuffer, Nat.mul_zero, Nat.add_zero] using originalByte)
        (Nat.le_refl _) (by change pointer + 8 ≤ pointer + 8 * (3 + ((p.sizes pointer).natAbs + 1) / 2); omega)
      have aligned := (nativeWordOwns_valid allocations valid _ (bank.payloads pointer present).1).2.1
      exact ⟨header, by rw [sameCount, nativeAlignedByteWordHeap_at after pointer aligned]; exact currentByte.observed,
        by rw [sameCount]; exact before.positive, by rw [sameCount]; exact before.countBound⟩
  have sharedBefore := nativeIntegerRegistrySharedGeometry_selected allocations p state.array.entries scratch pool bank.sharedGeometry selected
  have shared := nativeIntegerAddProtectedFrame_shared_fields allocations result.allocations heap after p state.array.entries scratch frame sharedBefore bank.threadFields bank.boolFields
  have afterType : NativeIntegerRegistryTypeGeometry result.allocations next result.state.array.entries scratch pool :=
    ⟨typeFrame.1, bank.typeGeometry.objectSeparate,
      nativeSetCurrentTableGeometry_view_disjoint allocations p.object p.table state.array.entries.length result tableGeometry _ bank.typeGeometry.owned bank.typeGeometry.objectSeparate bank.typeGeometry.tableSeparate,
      bank.typeGeometry.scratchSeparate, bank.typeGeometry.counters⟩
  have afterShared : NativeIntegerRegistrySharedGeometry result.allocations next result.state.array.entries scratch pool := by
    intro buffer member
    have beforeMember : buffer ∈ nativeIntegerSharedFieldBuffers p := member
    obtain ⟨kept, owned, objectSeparate, tableSeparate, scratchSeparate, lower, upper, counters⟩ := bank.sharedGeometry buffer beforeMember
    have bytesPositive := nativeIntegerSharedFieldBuffers_positive p buffer beforeMember
    have retained := frame kept owned (by omega) (counters p.queryPointer selected) objectSeparate tableSeparate scratchSeparate
    exact ⟨kept, retained.1, objectSeparate,
      nativeSetCurrentTableGeometry_view_disjoint allocations p.object p.table state.array.entries.length result tableGeometry kept owned objectSeparate tableSeparate,
      scratchSeparate, lower, upper, counters⟩
  have currentRich (pointer : Nat) (present : pool pointer) : NativeLongDispatchFields result.allocations after pointer pointer p.intType p.longRichCompareSymbol p.flags := by
    have geometry := nativeIntegerRegistryBank_hash_geometry allocations heap p state.array.entries scratch longHashSymbol pool bank selected pointer present
    have tail := frame _ geometry.1.owned (by change 0 < 2 + ((p.sizes pointer).natAbs + 1) / 2; omega)
      geometry.1.querySeparate geometry.1.objectSeparate geometry.1.tableSeparate geometry.1.scratchSeparate
    exact nativeLongDispatchFields_live_frame allocations result.allocations heap after pointer pointer p.intType p.longRichCompareSymbol p.flags
      (p.sizes pointer) (p.sizes pointer) (bank.rich pointer present) tail.1 tail.2 tail.1 tail.2 typeFrame.1 typeFrame.2
  refine ⟨⟨(fun pointer present => (clients pointer present).1), (fun pointer present => (clients pointer present).2.1), currentRich,
    currentReference, currentPayload, bank.pairs, bank.geometry, bank.protectedRanges, bank.currentSeparate, bank.interpreterSeparate, afterType, afterShared,
    shared.1, shared.2, bank.room, bank.limitBound, bank.nonUnicode, ?_⟩, clients⟩
  intro slot inside value pointer cached active
  have present : PythonSetProbeEntry.active value pointer cached ∈ result.state.array.entries := by
    rw [← active]; exact sourceSetProbeArray_inside_mem _ slot inside
  rcases sourceSetStoredAdd_active_origin hash malloc _ p.queryPointer state result.state outcome cost source allocation value pointer cached present with inserted | old
  · rw [inserted.2.1]; exact selected
  · obtain ⟨oldSlot, oldInside, oldActive⟩ := old
    exact bank.active oldSlot oldInside value pointer cached oldActive

end LNF.Reducible
