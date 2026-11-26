module

import LNF.NativeByteWordFrames
import LNF.NativeSetValueFrames
public import LNF.Reducible.SourceNativeIntegerPopulationHistoryWork
import LNF.Reducible.SourceNativeSetRegistry

public section

/-! The actual integer reference-counter and set/resize writes retain every
separated peer receiver's initialized fields and whole table owner. Current
peer decoding uses the same preserved active integer values, rather than a
desired after representation or globally assumed decoder equality. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

structure NativeIntegerPeerReceiverGeometry (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (scratch otherObject otherTable otherSlots : Nat) : Prop where
  separated : NativeSetOtherReceiverSeparated p.object p.table entries.length scratch otherObject otherTable otherSlots
  queryObject : NativeByteBuffersDisjoint ⟨p.queryPointer, 8⟩ ⟨(nativeSetObjectBuffer otherObject).base, 8 * (nativeSetObjectBuffer otherObject).words⟩
  queryTable : NativeByteBuffersDisjoint ⟨p.queryPointer, 8⟩ ⟨(nativeSetTableBuffer otherTable otherSlots).base, 8 * (nativeSetTableBuffer otherTable otherSlots).words⟩

theorem nativeIntegerPeerReceiverGeometry_of_payload (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (scratch otherObject otherTable otherSlots : Nat)
    (separated : NativeSetOtherReceiverSeparated p.object p.table entries.length scratch otherObject otherTable otherSlots)
    (objectSeparate : NativeWordBuffersDisjoint (nativeSetObjectBuffer otherObject) (nativeLongPayloadBuffer p.queryPointer (p.sizes p.queryPointer)))
    (tableSeparate : NativeWordBuffersDisjoint (nativeSetTableBuffer otherTable otherSlots) (nativeLongPayloadBuffer p.queryPointer (p.sizes p.queryPointer))) :
    NativeIntegerPeerReceiverGeometry p entries scratch otherObject otherTable otherSlots := by
  have object := nativeWordSubview_disjoint (nativeReferenceCountBuffer p.queryPointer) (nativeSetObjectBuffer otherObject)
    (nativeLongPayloadBuffer p.queryPointer (p.sizes p.queryPointer)) (nativeSetObjectBuffer otherObject)
    (nativeLongPayload_reference_subview _ _) (nativeWordSubview_refl _) objectSeparate.symm
  have table := nativeWordSubview_disjoint (nativeReferenceCountBuffer p.queryPointer) (nativeSetTableBuffer otherTable otherSlots)
    (nativeLongPayloadBuffer p.queryPointer (p.sizes p.queryPointer)) (nativeSetTableBuffer otherTable otherSlots)
    (nativeLongPayload_reference_subview _ _) (nativeWordSubview_refl _) tableSeparate.symm
  refine ⟨separated, ?_, ?_⟩
  · change p.queryPointer + 8 * 1 ≤ otherObject ∨ otherObject + 8 * 25 ≤ p.queryPointer at object
    change p.queryPointer + 8 ≤ otherObject ∨ otherObject + 8 * 25 ≤ p.queryPointer
    omega
  · change p.queryPointer + 8 * 1 ≤ otherTable ∨ otherTable + 8 * (2 * otherSlots) ≤ p.queryPointer at table
    change p.queryPointer + 8 ≤ otherTable ∨ otherTable + 8 * (2 * otherSlots) ≤ p.queryPointer
    omega

theorem nativeIntegerStoredAdd_peer_ready (allocations : List NativeWordBuffer) (heap after : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (scratch : Nat) (pool : Nat → Prop)
    (otherObject otherTable : Nat) (otherState : SourceSetStoredState Int)
    (before : NativeSetReceiverReady p.dummy (nativeLongDecodedValue heap) otherObject scratch ⟨allocations, nativeAlignedByteWordHeap heap, otherTable, otherState⟩)
    (geometry : NativeIntegerPeerReceiverGeometry p entries scratch otherObject otherTable otherState.array.entries.length)
    (registered : ∀ slot, slot < otherState.array.entries.length → ∀ value pointer cached,
      sourceSetProbeArray otherState.array.entries slot = .active value pointer cached → pool pointer)
    (values : ∀ pointer, pool pointer → nativeLongDecodedValue after pointer = nativeLongDecodedValue heap pointer)
    (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int) (count : Nat)
    (post : NativePinnedIntegerStoredAddCurrentPost heap after p scratch count outcome result)
    (frame : NativeIntegerAddProtectedFrame allocations result.allocations heap after p entries scratch)
    (retained : NativeIntegerRetainedOwners allocations result.allocations p entries)
    (destination : NativeSetCurrentTableGeometry allocations p.object p.table entries.length result) :
    NativeSetReceiverReady p.dummy (nativeLongDecodedValue after) otherObject scratch ⟨result.allocations, nativeAlignedByteWordHeap after, otherTable, otherState⟩ ∧
      NativeSetOtherReceiverSeparated p.object result.destination result.state.array.entries.length scratch otherObject otherTable otherState.array.entries.length := by
  have objectFrame := frame (nativeSetObjectBuffer otherObject) before.storage.1 (by change 0 < 25; decide) geometry.queryObject
    geometry.separated.1.1 geometry.separated.1.2.1 geometry.separated.1.2.2
  have tablePositive : 0 < (nativeSetTableBuffer otherTable otherState.array.entries.length).words := by
    have positive : 0 < otherState.array.entries.length := by rw [before.allocation.1]; exact Nat.two_pow_pos _
    change 0 < 2 * otherState.array.entries.length; omega
  have tableFrame := frame (nativeSetTableBuffer otherTable otherState.array.entries.length) before.storage.2.1 tablePositive geometry.queryTable
    geometry.separated.2.1 geometry.separated.2.2.1 geometry.separated.2.2.2
  have oldWords := nativeSetStoredWords_client_frame (nativeAlignedByteWordHeap heap) (nativeAlignedByteWordHeap after) p.dummy (nativeLongDecodedValue heap)
    otherObject otherTable otherState before.represented
    (nativeAlignedByteWordHeap_byte_frame heap after _ objectFrame.2) (nativeAlignedByteWordHeap_byte_frame heap after _ tableFrame.2)
  have currentTable := nativeSetTableWords_value_transport (nativeAlignedByteWordHeap after) p.dummy (nativeLongDecodedValue heap) (nativeLongDecodedValue after)
    otherTable otherState.array.entries oldWords.2.2.2.2.1
    (fun slot inside value pointer cached active => values pointer (registered slot inside value pointer cached active))
  have currentWords : NativeSetStoredWords (nativeAlignedByteWordHeap after) p.dummy (nativeLongDecodedValue after) otherObject otherTable otherState :=
    ⟨oldWords.1, oldWords.2.1, oldWords.2.2.1, oldWords.2.2.2.1, currentTable, oldWords.2.2.2.2.2⟩
  have ranges : NativeSetCallReady result.allocations otherObject otherTable otherState.array.entries.length scratch := by
    refine ⟨?_, post.ready.2.1, before.ranges.2.2.1, before.ranges.2.2.2⟩
    intro external
    exact ⟨retained _ (before.ranges.1 external).1 tablePositive geometry.separated.2.2.1.symm, (before.ranges.1 external).2⟩
  exact ⟨⟨post.allocationsValid, nativeAlignedByteWordHeap_valid after post.byteValid, currentWords,
    ⟨objectFrame.1, tableFrame.1, before.storage.2.2⟩, before.countMatch, before.allocation, before.metadata, ranges⟩,
    nativeSetCurrentTableGeometry_peer_separated allocations p.object p.table entries.length scratch result destination otherObject otherTable otherState.array.entries.length
      before.storage.1 before.storage.2.1 geometry.separated⟩

end LNF.Reducible
