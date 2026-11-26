module

public import LNF.NativeByteLibraryRangeFrame
public import LNF.Reducible.SourceNativeIntegerAddQueryTerminal

public section

/-! Current integer decoding through the SAME six-event virgin mutation.
Initial physical payload ranges derive size/digit frames. These ranges are
ordinary layout data, not a completed mutation or post-write certificate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

structure NativeIntegerAddMutationGeometry (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) : Prop where
  queryHeader : NativeByteBuffersDisjoint ⟨p.object, 64⟩ ⟨p.queryPointer + 16, 8 + 4 * (p.sizes p.queryPointer).natAbs⟩
  queryTable : NativeByteBuffersDisjoint ⟨p.table, 16 * entries.length⟩ ⟨p.queryPointer + 16, 8 + 4 * (p.sizes p.queryPointer).natAbs⟩
  keys : ∀ index, index < entries.length → ∀ value pointer hash, sourceSetProbeArray entries index = .active value pointer hash →
    NativeByteBuffersDisjoint ⟨p.object, 64⟩ ⟨pointer + 16, 8 + 4 * (p.sizes pointer).natAbs⟩ ∧
    NativeByteBuffersDisjoint ⟨p.table, 16 * entries.length⟩ ⟨pointer + 16, 8 + 4 * (p.sizes pointer).natAbs⟩

theorem nativeSetAddPrefix_library_range_safe (heap : NativeWordHeap) (object table slots index identity : Nat) (hash : Int)
    (inside : index < slots) (kept : NativeByteBuffer)
    (header : NativeByteBuffersDisjoint ⟨object, 64⟩ kept) (tableSeparate : NativeByteBuffersDisjoint ⟨table, 16 * slots⟩ kept) :
    ∀ event, event ∈ (nativeSetAddPrefix_events heap object table slots index identity hash).map nativeWordMemoryEventBytes →
      NativeByteLibraryRangeSafe event kept := by
  have fill := nativeByteBuffersDisjoint_subrange ⟨object, 64⟩ kept (object + 16) 8 header (by dsimp; omega) (by dsimp; omega)
  have used := nativeByteBuffersDisjoint_subrange ⟨object, 64⟩ kept (object + 24) 8 header (by dsimp; omega) (by dsimp; omega)
  have key := nativeByteBuffersDisjoint_subrange ⟨table, 16 * slots⟩ kept (table + 8 * (2 * index)) 8 tableSeparate (by dsimp; omega) (by dsimp; omega)
  have cache := nativeByteBuffersDisjoint_subrange ⟨table, 16 * slots⟩ kept (table + 8 * (2 * index + 1)) 8 tableSeparate (by dsimp; omega) (by dsimp; omega)
  intro event member
  simp only [nativeSetAddPrefix_events, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · exact fill
  · trivial
  · exact used
  · exact key
  · exact cache

theorem nativeIntegerAddVirgin_current_fields (allocations : List NativeWordBuffer) (heap after : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (fields : NativeIntegerProbeTableFields allocations heap p entries) (queryGeometry : NativeIntegerAddQueryGeometry p entries)
    (geometry : NativeIntegerAddMutationGeometry p entries) (count index : Nat) (inside : index < entries.length)
    (run : NativeOwnedByteLibraryRun allocations
      ((nativeSetAddPrefix_events (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.object p.table entries.length index p.queryPointer p.hash).map nativeWordMemoryEventBytes)
      (nativeIntegerAddHeldHeap heap p count) after) :
    NativeLongFields allocations after p.queryPointer (p.sizes p.queryPointer) (p.digits p.queryPointer) ∧
      ∀ slot, slot < entries.length → ∀ value pointer hash, sourceSetProbeArray entries slot = .active value pointer hash →
        NativeLongFields allocations after pointer (p.sizes pointer) (p.digits pointer) := by
  have heldQuery := nativeLongFields_storeLE_frame allocations heap p.queryPointer _ _ fields.common.queryFields p.queryPointer 8 (count + 1)
    (Or.inl (by change p.queryPointer + 8 ≤ p.queryPointer + 16; omega))
  refine ⟨nativeLongFields_library_range_frame allocations run p.queryPointer _ _ heldQuery
    (nativeSetAddPrefix_library_range_safe _ p.object p.table entries.length index p.queryPointer p.hash inside _ geometry.queryHeader geometry.queryTable), ?_⟩
  intro slot slotInside value pointer hash active
  have keyFields := fields.keys slot slotInside value pointer hash active
  have querySeparate := (queryGeometry.keys slot slotInside value pointer hash active).2
  have mutationSeparate := geometry.keys slot slotInside value pointer hash active
  have heldKey := nativeLongFields_storeLE_frame allocations heap pointer _ _ keyFields.integerFields p.queryPointer 8 (count + 1) querySeparate
  exact nativeLongFields_library_range_frame allocations run pointer _ _ heldKey
    (nativeSetAddPrefix_library_range_safe _ p.object p.table entries.length index p.queryPointer p.hash inside _ mutationSeparate.1 mutationSeparate.2)

theorem nativeIntegerAddVirgin_current_values (allocations : List NativeWordBuffer) (heap after : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int))
    (fields : NativeIntegerProbeTableFields allocations heap p entries) (queryGeometry : NativeIntegerAddQueryGeometry p entries)
    (geometry : NativeIntegerAddMutationGeometry p entries) (count index : Nat) (inside : index < entries.length)
    (run : NativeOwnedByteLibraryRun allocations
      ((nativeSetAddPrefix_events (nativeAlignedByteWordHeap (nativeIntegerAddHeldHeap heap p count)) p.object p.table entries.length index p.queryPointer p.hash).map nativeWordMemoryEventBytes)
      (nativeIntegerAddHeldHeap heap p count) after) :
    nativeLongObjectValue after p.queryPointer = nativeLongObjectValue heap p.queryPointer ∧
      nativeLongDecodedValue after p.queryPointer = nativeLongDecodedValue heap p.queryPointer ∧
      ∀ slot, slot < entries.length → ∀ value pointer hash, sourceSetProbeArray entries slot = .active value pointer hash →
        nativeLongObjectValue after pointer = some value ∧ nativeLongDecodedValue after pointer = value := by
  have current := nativeIntegerAddVirgin_current_fields allocations heap after p entries fields queryGeometry geometry count index inside run
  refine ⟨(nativeLongObjectValue_fields allocations after _ _ _ current.1).trans
    (nativeLongObjectValue_fields allocations heap _ _ _ fields.common.queryFields).symm,
    (nativeLongDecodedValue_fields allocations after _ _ _ current.1).trans
    (nativeLongDecodedValue_fields allocations heap _ _ _ fields.common.queryFields).symm, ?_⟩
  intro slot slotInside value pointer hash active
  have oldFields := (fields.keys slot slotInside value pointer hash active).integerFields
  have newFields := current.2 slot slotInside value pointer hash active
  obtain ⟨rawPointer, cached, keyRead, hashRead, decoded⟩ := nativeSetTableWords_read_entry allocations (nativeAlignedByteWordHeap heap)
    p.dummy (nativeLongDecodedValue heap) p.table entries fields.represented fields.tableOwned slot slotInside
  rw [active] at decoded
  have oldValue := nativeIntegerEntryDecode_active_value p.dummy rawPointer cached (nativeLongDecodedValue heap) value pointer hash decoded
  have numeric : pythonLongValue (p.sizes pointer) (p.digits pointer) = value :=
    (nativeLongDecodedValue_fields allocations heap _ _ _ oldFields).symm.trans oldValue
  exact ⟨(nativeLongObjectValue_fields allocations after _ _ _ newFields).trans (congrArg some numeric),
    (nativeLongDecodedValue_fields allocations after _ _ _ newFields).trans numeric⟩

theorem nativeIntegerStored_value_change (heap : NativeWordHeap) (dummy : Nat) (oldValue newValue : Nat → Int)
    (object table : Nat) (state : SourceSetStoredState Int) (represented : NativeSetStoredWords heap dummy oldValue object table state)
    (same : ∀ index, index < state.array.entries.length → ∀ value pointer hash,
      sourceSetProbeArray state.array.entries index = .active value pointer hash → newValue pointer = value) :
    NativeSetStoredWords heap dummy newValue object table state :=
  ⟨represented.1, represented.2.1, represented.2.2.1, represented.2.2.2.1,
    nativeIntegerTable_value_change heap dummy oldValue newValue table state.array.entries represented.2.2.2.2.1 same,
    represented.2.2.2.2.2⟩

end LNF.Reducible
