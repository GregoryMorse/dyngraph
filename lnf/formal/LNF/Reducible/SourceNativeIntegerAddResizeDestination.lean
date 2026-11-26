module

public import LNF.Reducible.SourceNativeSetResizeByteDestination
public import LNF.Reducible.SourceNativeIntegerAddCurrentTerminal
public import LNF.Reducible.SourceNativeIntegerAddProtectedFrame

public section

/-! The SAME ordinary resize construction now exposes arbitrary protected
live-view bytes and ownership on its actual result. Existing decoder, query
count and exact active-entry origin are preserved in that SAME packet. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerAddVirginResize_destination_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap prefixHeap : NativeByteHeap) (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int) (count index scratch : Nat)
    (fields : NativeIntegerProbeTableFields allocations heap p state.array.entries) (queryGeometry : NativeIntegerAddQueryGeometry p state.array.entries)
    (geometry : NativeIntegerAddResizeGeometry allocations p state.array.entries scratch)
    (prefixPost : NativeIntegerAddVirginCurrentPost allocations heap prefixHeap p state count index) (inside : index < state.array.entries.length)
    (dummyPositive : 0 < p.dummy) (dummyBound : p.dummy < 2 ^ 64)
    (signed : sourceSetStoredMinimum state < 2 ^ 63) (malloc : Nat → Option Nat) (provenance : NativeSetMallocProvenance allocations malloc)
    (ready : NativeSetCallReady allocations p.object p.table state.array.entries.length scratch) :
    ∃ choice result after events, NativePinnedIntegerAddResizeCurrentPost allocations heap prefixHeap after p state count index scratch malloc choice result events ∧
      NativeIntegerResizeProtectedFrame allocations result.allocations prefixHeap after p state.array.entries scratch ∧
      result.destination = nativeSetResizeExpectedDestination p.object p.table choice := by
  let written := sourceSetStoredAdded state (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash index
  have length : written.array.entries.length = state.array.entries.length := sourceSetProbeWrite_length _ _ _
  have readyWritten : NativeSetCallReady allocations p.object p.table written.array.entries.length scratch := by rw [length]; exact ready
  have request : written.metadata.used ≤ sourceSetStoredMinimum state := (pythonSetAddMinimum_bounds (state.metadata.used + 1)).1
  obtain ⟨choice, result, after, events, selected, path, post, destination, afterReady, matching, packet, afterValid, frames, integerFrames⟩ :=
    nativeSetResizeDriver_byte_destination_exists allocations valid prefixHeap prefixPost.byteValid p.dummy
      dummyPositive dummyBound
      (nativeLongDecodedValue prefixHeap) p.object p.table scratch (sourceSetStoredMinimum state) signed malloc provenance written
      prefixPost.represented prefixPost.storage prefixPost.allocation prefixPost.counts request readyWritten
  have mutationGeometry := nativeIntegerAddResizeGeometry_mutation allocations p state.array.entries scratch geometry
  have originalCurrent := nativeIntegerAddVirgin_current_fields allocations heap prefixHeap p state.array.entries fields queryGeometry mutationGeometry count index inside prefixPost.writes
  have keyProfile (slot : Nat) (slotInside : slot < written.array.entries.length) (value : Int) (pointer : Nat) (hash : Int)
      (active : sourceSetProbeArray written.array.entries slot = .active value pointer hash) :
      NativeLongFields allocations prefixHeap pointer (p.sizes pointer) (p.digits pointer) ∧
        NativeWordOwns allocations (nativeLongPayloadBuffer pointer (p.sizes pointer)) ∧
        NativeWordBuffersDisjoint (nativeSetObjectBuffer p.object) (nativeLongPayloadBuffer pointer (p.sizes pointer)) ∧
        NativeWordBuffersDisjoint (nativeSetTableBuffer p.table written.array.entries.length) (nativeLongPayloadBuffer pointer (p.sizes pointer)) ∧
        NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) (nativeLongPayloadBuffer pointer (p.sizes pointer)) := by
    rw [length]
    rw [length] at slotInside
    change sourceSetProbeArray (sourceSetProbeWrite state.array.entries index (.active (nativeLongDecodedValue heap p.queryPointer) p.queryPointer p.hash)) slot = .active value pointer hash at active
    by_cases same : index = slot
    · subst slot
      rw [sourceSetProbeWrite_self _ _ _ inside] at active
      cases active
      exact ⟨prefixPost.queryFields, geometry.query⟩
    · rw [sourceSetProbeWrite_other _ _ _ _ same] at active
      exact ⟨originalCurrent.2 slot slotInside value pointer hash active, geometry.keys slot slotInside value pointer hash active⟩
  have currentStored := nativeIntegerStored_value_change result.heap p.dummy (nativeLongDecodedValue prefixHeap) (nativeLongDecodedValue after)
    p.object result.destination result.state post.2.2.1 (by
      intro slot slotInside value pointer hash active
      obtain ⟨oldSlot, oldInside, oldActive⟩ := nativeSetResizeDriverPost_active_origin allocations (nativeAlignedByteWordHeap prefixHeap) p.dummy
        (nativeLongDecodedValue prefixHeap) p.object p.table _ malloc written choice result post slot slotInside value pointer hash active
      have key := keyProfile oldSlot oldInside value pointer hash oldActive
      have current := integerFrames pointer (p.sizes pointer) (p.digits pointer) key.1 key.2.1 key.2.2.1 key.2.2.2.1 key.2.2.2.2
      obtain ⟨rawPointer, cached, keyRead, hashRead, decoded⟩ := nativeSetTableWords_read_entry allocations (nativeAlignedByteWordHeap prefixHeap) p.dummy
        (nativeLongDecodedValue prefixHeap) p.table written.array.entries prefixPost.represented.2.2.2.2.1 prefixPost.storage.2.1 oldSlot oldInside
      rw [oldActive] at decoded
      exact current.2.2.trans (nativeIntegerEntryDecode_active_value p.dummy rawPointer cached (nativeLongDecodedValue prefixHeap) value pointer hash decoded))
  have queryFinal := integerFrames p.queryPointer _ _ prefixPost.queryFields geometry.query.1 geometry.query.2.1
    (by rw [length]; exact geometry.query.2.2.1) geometry.query.2.2.2
  have queryFrames := frames (nativeLongPayloadBuffer p.queryPointer (p.sizes p.queryPointer)) geometry.query.1
    (by change 0 < 3 + ((p.sizes p.queryPointer).natAbs + 1) / 2; omega) geometry.query.2.1
    (by rw [length]; exact geometry.query.2.2.1) geometry.query.2.2.2
  have counterSubview : NativeWordSubview (nativeReferenceCountBuffer p.queryPointer) (nativeLongPayloadBuffer p.queryPointer (p.sizes p.queryPointer)) :=
    ⟨0, by simp [nativeReferenceCountBuffer, nativeLongPayloadBuffer], by change 0 + 1 ≤ 3 + ((p.sizes p.queryPointer).natAbs + 1) / 2; omega⟩
  have aligned := (nativeWordOwns_valid allocations valid (nativeLongPayloadBuffer p.queryPointer (p.sizes p.queryPointer)) geometry.query.1).2.1
  change p.queryPointer % 8 = 0 at aligned
  have counterSame : nativeByteLoadLE after p.queryPointer 8 = nativeByteLoadLE prefixHeap p.queryPointer 8 := by
    apply nativeByteLoadLE_frame
    intro byte lower upper
    exact queryFrames.2 byte ⟨lower, by change byte < p.queryPointer + 8 * (3 + ((p.sizes p.queryPointer).natAbs + 1) / 2); omega⟩
  have protectedFrame : NativeIntegerResizeProtectedFrame allocations result.allocations prefixHeap after p state.array.entries scratch := by
    intro kept owned positive objectSeparate tableSeparate scratchSeparate
    exact frames kept owned positive objectSeparate (by rw [length]; exact tableSeparate) scratchSeparate
  refine ⟨choice, result, after, events, ⟨selected, ?_, post, afterReady, matching, packet, afterValid, ?_, queryFinal.1,
    queryFinal.2.2.trans prefixPost.queryValue, ?_, nativeWordOwns_subview result.allocations _ _ queryFrames.1 counterSubview⟩, protectedFrame, destination⟩
  · rw [length] at path; exact path
  · rw [matching]; exact currentStored
  · rw [nativeAlignedByteWordHeap_at after p.queryPointer aligned, counterSame, ← nativeAlignedByteWordHeap_at prefixHeap p.queryPointer aligned]
    exact prefixPost.retained

end LNF.Reducible
