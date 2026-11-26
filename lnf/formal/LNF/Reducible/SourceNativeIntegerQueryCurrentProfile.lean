module

public import LNF.Reducible.SourceNativeIntegerNextGeometry

public section

/-! Actual query INCREF uses the current pinned add profile, whose rich keys
exclude the query itself. All active normalized integer fields separately
support byte decoding; no unused query-rich reference/geometry is demanded. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerQuery_current_profile_frame (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (fields : NativeIntegerAddCurrentFields allocations heap p entries) (geometry : NativeIntegerAddQueryGeometry p entries) (value : Nat)
    (queryOwned : NativeWordOwns allocations (nativeReferenceCountBuffer p.queryPointer))
    (integers : ∀ slot, slot < entries.length → ∀ decoded pointer cached, sourceSetProbeArray entries slot = .active decoded pointer cached →
      NativeLongFields allocations heap pointer (p.sizes pointer) (p.digits pointer)) :
    NativeIntegerAddCurrentFields allocations (nativeByteStoreLE heap p.queryPointer 8 value) p entries := by
  have tableSeparate : NativeByteBuffersDisjoint ⟨p.queryPointer, 8⟩ ⟨(nativeSetTableBuffer p.table entries.length).base, 8 * (nativeSetTableBuffer p.table entries.length).words⟩ := by
    have original := geometry.table
    change p.queryPointer + 8 ≤ p.table ∨ p.table + 16 * entries.length ≤ p.queryPointer at original
    change p.queryPointer + 8 ≤ p.table ∨ p.table + 8 * (2 * entries.length) ≤ p.queryPointer
    omega
  have physical := nativeSetTableWords_frame (nativeAlignedByteWordHeap heap) (nativeAlignedByteWordHeap (nativeByteStoreLE heap p.queryPointer 8 value)) p.dummy (nativeLongDecodedValue heap) p.table entries fields.represented
    (nativeIntegerQuery_word_frame heap p value (nativeSetTableBuffer p.table entries.length) tableSeparate)
  have represented := nativeIntegerTable_value_change _ p.dummy (nativeLongDecodedValue heap) (nativeLongDecodedValue (nativeByteStoreLE heap p.queryPointer 8 value)) p.table entries physical (by
    intro index inside decoded pointer hash active
    have key := integers index inside decoded pointer hash active
    have geometryKey := geometry.keys index inside decoded pointer hash active
    have same := nativeLongDecodedValue_store_frame allocations heap pointer _ _ key p.queryPointer 8 value geometryKey.2
    obtain ⟨rawPointer, cached, keyRead, hashRead, decodedEntry⟩ := nativeSetTableWords_read_entry allocations (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.table entries fields.represented fields.tableOwned index inside
    rw [active] at decodedEntry
    have originalValue := nativeIntegerEntryDecode_active_value p.dummy rawPointer cached (nativeLongDecodedValue heap) decoded pointer hash decodedEntry
    exact same.2.trans originalValue)
  exact ⟨nativeIntegerQuery_common_frame allocations heap p entries fields.common geometry value, fields.capacity, fields.tableOwned, represented, by
    intro index inside decoded pointer hash active matching different
    have key := fields.richKeys index inside decoded pointer hash active matching different
    have regions := geometry.keys index inside decoded pointer hash active
    exact nativeIntegerQuery_key_frame allocations valid heap p entries geometry pointer value key different queryOwned regions.1 regions.2⟩


theorem nativeIntegerAddQueryProbeRun_current_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (fields : NativeIntegerAddCurrentFields allocations heap p entries) (geometry : NativeIntegerAddQueryGeometry p entries)
    (signed : p.tableBits ≤ 63) (space : pythonSetFilledSlots (entries.map sourceSetProbeSlot) < entries.length) (count : Nat)
    (queryRead : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) (nativeReferenceCountBuffer p.queryPointer) 0 count)
    (positive : 0 < count) (bounded : count + 1 < 2 ^ 63)
    (integers : ∀ slot, slot < entries.length → ∀ decoded pointer cached, sourceSetProbeArray entries slot = .active decoded pointer cached →
      NativeLongFields allocations heap pointer (p.sizes pointer) (p.digits pointer)) :
    ∃ answer positions rounds comparisons events,
      NativeIntegerAddQueryProbeRun allocations heap p entries count answer positions rounds comparisons events ∧
      NativeAtomicByteRun allocations heap events allocations (nativeIntegerAddHeldHeap heap p count) ∧
      events.length ≤ 3 + rounds + nativeIntegerProbePositionsWeight p entries positions ∧
      rounds ≤ 13 + entries.length ∧ positions.length ≤ 10 * (13 + entries.length) ∧ comparisons ≤ positions.length := by
  have read := nativeOwnedWordRead_byte allocations valid heap _ _ _ queryRead
  have acquire := NativeByteCountRun.increase count (Or.inr rfl) read bounded
  have first := nativeByteCountRun_memory allocations heap p.queryPointer 8 acquire
  have heldValid := nativeOwnedByteRun_valid allocations first.1 heapValid
  have current := nativeIntegerQuery_current_profile_frame allocations valid heap p entries fields geometry (count + 1) queryRead.owned integers
  obtain ⟨answer, positions, rounds, comparisons, events, probe, memory, payloadBound, bounds⟩ := nativePinnedIntegerAddProbeRun_exists allocations valid (nativeIntegerAddHeldHeap heap p count) heldValid p entries current signed space
  have actual := NativeIntegerAddQueryProbeRun.acquired positive acquire probe
  have composed := nativeIntegerAddQueryProbeRun_memory allocations valid heap p entries count actual
  exact ⟨answer, positions, rounds, comparisons, _, actual, composed.1, composed.2, bounds.1, bounds.2.1, bounds.2.2.1⟩

end LNF.Reducible
