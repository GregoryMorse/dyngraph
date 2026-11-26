module

public import LNF.Reducible.SourceNativeIntegerAddCurrent

public section

/-! The actual query counter store preserves initial scalar/atomic/dispatch/
integer/table fields through ordinary physical interval separation. Only
nonidentity matched keys require held temporary-count room; counts on other
keys remain unchanged. No post-acquisition field/frame/output is an input. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

structure NativeIntegerAddQueryGeometry (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) : Prop where
  header : NativeByteBuffersDisjoint ⟨p.queryPointer, 8⟩ ⟨p.object, 64⟩
  table : NativeByteBuffersDisjoint ⟨p.queryPointer, 8⟩ ⟨p.table, 16 * entries.length⟩
  common : ∀ buffer, buffer ∈ nativeSetLongRichProtectedBuffers p.queryPointer p.intType p.trueObject p.falseObject
    (nativeThreadRecursionDepthAddress p.tstate) (nativeInterpreterRecursionLimitAddress p.layout p.interpreter) (p.sizes p.queryPointer) → NativeByteBuffersDisjoint ⟨p.queryPointer, 8⟩ buffer
  current : NativeByteBuffersDisjoint ⟨p.queryPointer, 8⟩ ⟨nativeRuntimeCurrentAddress p.layout, 8⟩
  interpreter : NativeByteBuffersDisjoint ⟨p.queryPointer, 8⟩ ⟨nativeThreadInterpreterAddress p.tstate, 8⟩
  keys : ∀ index, index < entries.length → ∀ value pointer hash, sourceSetProbeArray entries index = .active value pointer hash →
    NativeByteBuffersDisjoint ⟨p.queryPointer, 8⟩ ⟨pointer + 8, 8⟩ ∧ NativeByteBuffersDisjoint ⟨p.queryPointer, 8⟩ ⟨pointer + 16, 8 + 4 * (p.sizes pointer).natAbs⟩

theorem nativeIntegerQuery_word_frame (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (value : Nat) (buffer : NativeWordBuffer)
    (separate : NativeByteBuffersDisjoint ⟨p.queryPointer, 8⟩ ⟨buffer.base, 8 * buffer.words⟩) (address : Nat) (member : NativeWordMember buffer address) :
    nativeAlignedByteWordHeap (nativeByteStoreLE heap p.queryPointer 8 value) address = nativeAlignedByteWordHeap heap address := by
  unfold nativeAlignedByteWordHeap
  split
  · exact nativeByteStoreLE_word_frame heap p.queryPointer 8 value buffer separate address member
  · rfl

theorem nativeIntegerQuery_word_read (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters) (value : Nat) (buffer : NativeWordBuffer) (index observed : Nat)
    (read : NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) buffer index observed)
    (separate : NativeByteBuffersDisjoint ⟨p.queryPointer, 8⟩ ⟨buffer.base, 8 * buffer.words⟩) :
    NativeOwnedWordRead allocations (nativeAlignedByteWordHeap (nativeByteStoreLE heap p.queryPointer 8 value)) buffer index observed :=
  nativeOwnedWordRead_frame allocations _ _ buffer index observed read (nativeIntegerQuery_word_frame heap p value buffer separate)

theorem nativeIntegerQuery_common_frame (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (fields : NativeIntegerProbeCommonFields allocations heap p) (geometry : NativeIntegerAddQueryGeometry p entries) (value : Nat) :
    NativeIntegerProbeCommonFields allocations (nativeByteStoreLE heap p.queryPointer 8 value) p := by
  have depth := geometry.common ⟨nativeThreadRecursionDepthAddress p.tstate, 4⟩ (by simp [nativeSetLongRichProtectedBuffers])
  have limit := geometry.common ⟨nativeInterpreterRecursionLimitAddress p.layout p.interpreter, 4⟩ (by simp [nativeSetLongRichProtectedBuffers])
  have trueHeader := geometry.common ⟨p.trueObject, 16⟩ (by simp [nativeSetLongRichProtectedBuffers])
  have falseHeader := geometry.common ⟨p.falseObject, 16⟩ (by simp [nativeSetLongRichProtectedBuffers])
  exact { fields with
    tableRead := nativeIntegerQuery_word_read allocations heap p value _ 5 p.table fields.tableRead geometry.header
    maskRead := nativeIntegerQuery_word_read allocations heap p value _ 4 (nativeIntegerProbeMask p) fields.maskRead geometry.header
    threadFields := nativeThreadRecursionFields_store_frame allocations heap p.layout p.tstate p.interpreter p.depth p.limit fields.threadFields p.queryPointer 8 value geometry.current geometry.interpreter depth limit
    queryFields := nativeLongFields_storeLE_frame allocations heap p.queryPointer _ _ fields.queryFields p.queryPointer 8 value (Or.inl (by change p.queryPointer + 8 ≤ p.queryPointer + 16; omega))
    boolFields := nativeBooleanSingletonFields_store_frame allocations heap p.trueObject p.falseObject p.boolType p.notImplemented p.trueCount p.falseCount fields.boolFields p.queryPointer 8 value trueHeader falseHeader }

theorem nativeIntegerQuery_key_frame (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (geometry : NativeIntegerAddQueryGeometry p entries) (pointer value : Nat)
    (fields : NativeIntegerProbeKeyFields allocations heap p pointer) (different : pointer ≠ p.queryPointer)
    (queryOwned : NativeWordOwns allocations (nativeReferenceCountBuffer p.queryPointer))
    (typeSeparate : NativeByteBuffersDisjoint ⟨p.queryPointer, 8⟩ ⟨pointer + 8, 8⟩)
    (digitsSeparate : NativeByteBuffersDisjoint ⟨p.queryPointer, 8⟩ ⟨pointer + 16, 8 + 4 * (p.sizes pointer).natAbs⟩) :
    NativeIntegerProbeKeyFields allocations (nativeByteStoreLE heap p.queryPointer 8 value) p pointer := by
  have keyAligned := (nativeWordOwns_valid allocations valid (nativeObjectHeaderBuffer pointer) fields.headerOwned).2.1
  have queryAligned := (nativeWordOwns_valid allocations valid (nativeReferenceCountBuffer p.queryPointer) queryOwned).2.1
  change pointer % 8 = 0 at keyAligned
  change p.queryPointer % 8 = 0 at queryAligned
  have countSeparate : NativeByteBuffersDisjoint ⟨p.queryPointer, 8⟩ ⟨pointer, 8⟩ := by change p.queryPointer + 8 ≤ pointer ∨ pointer + 8 ≤ p.queryPointer; omega
  have countFrame := nativeIntegerQuery_word_frame heap p value (nativeReferenceCountBuffer pointer) countSeparate pointer (by simpa only [nativeReferenceCountBuffer, nativeWordAddress, Nat.mul_zero, Nat.add_zero] using nativeWordAddress_member (nativeReferenceCountBuffer pointer) 0 (by change 0 < 1; decide))
  have rightType := geometry.common ⟨p.queryPointer + 8, 8⟩ (by simp [nativeSetLongRichProtectedBuffers])
  have slot := geometry.common ⟨p.intType + 200, 8⟩ (by simp [nativeSetLongRichProtectedBuffers])
  have flags := geometry.common ⟨p.intType + 168, 8⟩ (by simp [nativeSetLongRichProtectedBuffers])
  exact { fields with
    countRead := countFrame.trans fields.countRead
    integerFields := nativeLongFields_storeLE_frame allocations heap pointer _ _ fields.integerFields p.queryPointer 8 value digitsSeparate
    dispatchFields := nativeLongDispatchFields_store_frame allocations heap pointer p.queryPointer p.intType p.longRichCompareSymbol p.flags fields.dispatchFields p.queryPointer 8 value typeSeparate rightType slot flags }

theorem nativeIntegerEntryDecode_value_change (dummy pointer cached : Nat) (oldValue newValue : Nat → Int) (entry : PythonSetProbeEntry Int)
    (decoded : nativeSetEntryDecode dummy oldValue pointer cached = some entry)
    (same : ∀ value identity hash, entry = .active value identity hash → newValue identity = value) :
    nativeSetEntryDecode dummy newValue pointer cached = some entry := by
  unfold nativeSetEntryDecode at decoded ⊢
  split at decoded
  · rename_i zero; rw [ite_eq_left zero]; exact decoded
  · rename_i nonzero; rw [ite_eq_right nonzero]
    split at decoded
    · rename_i isDummy; rw [ite_eq_left isDummy]; exact decoded
    · rename_i notDummy; rw [ite_eq_right notDummy]
      split at decoded
      · rename_i sentinel; rw [ite_eq_left sentinel]; exact decoded
      · rename_i notSentinel; rw [ite_eq_right notSentinel]
        cases decoded
        rw [same _ pointer _ rfl]

theorem nativeIntegerTable_value_change (heap : NativeWordHeap) (dummy : Nat) (oldValue newValue : Nat → Int) (table : Nat) (entries : List (PythonSetProbeEntry Int))
    (represented : NativeSetTableWords heap dummy oldValue table entries)
    (same : ∀ index, index < entries.length → ∀ value pointer hash, sourceSetProbeArray entries index = .active value pointer hash → newValue pointer = value) :
    NativeSetTableWords heap dummy newValue table entries := by
  intro index inside
  have decoded := represented index inside
  unfold nativeSetLoadEntry at decoded ⊢
  cases key : heap (nativeSetKeyAddress table index) with
  | none => simp only [key, Option.bind_none] at decoded; cases decoded
  | some pointer =>
    cases cache : heap (nativeSetHashAddress table index) with
    | none => simp only [key, cache, Option.bind_some, Option.bind_none] at decoded; cases decoded
    | some cached =>
      simp only [key, cache, Option.bind_some] at decoded ⊢
      exact nativeIntegerEntryDecode_value_change dummy pointer cached oldValue newValue _ decoded (same index inside)

theorem nativeIntegerEntryDecode_active_value (dummy pointer cached : Nat) (objectValue : Nat → Int) (value : Int) (identity : Nat) (hash : Int)
    (decoded : nativeSetEntryDecode dummy objectValue pointer cached = some (.active value identity hash)) : objectValue identity = value := by
  unfold nativeSetEntryDecode at decoded
  split at decoded
  · split at decoded <;> cases decoded
  · split at decoded
    · split at decoded <;> cases decoded
    · split at decoded <;> cases decoded
      rfl

theorem nativeIntegerQuery_table_frame (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations) (heap : NativeByteHeap) (p : NativeIntegerProbeParameters)
    (entries : List (PythonSetProbeEntry Int)) (fields : NativeIntegerProbeTableFields allocations heap p entries) (geometry : NativeIntegerAddQueryGeometry p entries) (value : Nat)
    (queryOwned : NativeWordOwns allocations (nativeReferenceCountBuffer p.queryPointer)) :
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
    have key := fields.keys index inside decoded pointer hash active
    have geometryKey := geometry.keys index inside decoded pointer hash active
    have same := nativeLongDecodedValue_store_frame allocations heap pointer _ _ key.integerFields p.queryPointer 8 value geometryKey.2
    obtain ⟨rawPointer, cached, keyRead, hashRead, decodedEntry⟩ := nativeSetTableWords_read_entry allocations (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.table entries fields.represented fields.tableOwned index inside
    rw [active] at decodedEntry
    have originalValue := nativeIntegerEntryDecode_active_value p.dummy rawPointer cached (nativeLongDecodedValue heap) decoded pointer hash decodedEntry
    exact same.2.trans originalValue)
  exact ⟨nativeIntegerQuery_common_frame allocations heap p entries fields.common geometry value, fields.capacity, fields.tableOwned, represented, by
    intro index inside decoded pointer hash active matching different
    have key := fields.keys index inside decoded pointer hash active
    have regions := geometry.keys index inside decoded pointer hash active
    exact nativeIntegerQuery_key_frame allocations valid heap p entries geometry pointer value key different queryOwned regions.1 regions.2⟩

end LNF.Reducible
