module

public import LNF.Reducible.SourceNativeIntegerRegistryBankFrame

public section

/-! A fixed registry's ordinary current observations derive the complete
integer probe and acquisition/resize profiles for any selected query. Hashes
are decoded internally. Temporary signed increment room is a current scalar
premise; neither an after profile nor future room is an input. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

theorem nativeIntegerRegistryBank_query (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (bank : NativeIntegerRegistryBank allocations heap p entries scratch longHashSymbol pool) (query : Nat) :
    NativeIntegerRegistryBank allocations heap (nativeIntegerHashClientParameters p query) entries scratch longHashSymbol pool :=
  ⟨bank.integers, bank.hashes, bank.rich, bank.references, bank.payloads, bank.pairs, bank.geometry, bank.protectedRanges,
    bank.currentSeparate, bank.interpreterSeparate,
    ⟨bank.typeGeometry.owned, bank.typeGeometry.objectSeparate, bank.typeGeometry.tableSeparate, bank.typeGeometry.scratchSeparate, bank.typeGeometry.counters⟩,
    bank.sharedGeometry, bank.threadFields, bank.boolFields, bank.room, bank.limitBound, bank.nonUnicode, bank.active⟩

theorem nativeIntegerRegistryBank_hashed (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (bank : NativeIntegerRegistryBank allocations heap p entries scratch longHashSymbol pool) :
    NativeIntegerRegistryBank allocations heap (nativeIntegerHashedParameters heap p) entries scratch longHashSymbol pool :=
  ⟨bank.integers, bank.hashes, bank.rich, bank.references, bank.payloads, bank.pairs, bank.geometry, bank.protectedRanges,
    bank.currentSeparate, bank.interpreterSeparate,
    ⟨bank.typeGeometry.owned, bank.typeGeometry.objectSeparate, bank.typeGeometry.tableSeparate, bank.typeGeometry.scratchSeparate, bank.typeGeometry.counters⟩,
    bank.sharedGeometry, bank.threadFields, bank.boolFields, bank.room, bank.limitBound, bank.nonUnicode, bank.active⟩

theorem nativeIntegerRegistryBank_key_fields (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (bank : NativeIntegerRegistryBank allocations heap p entries scratch longHashSymbol pool) (selected : pool p.queryPointer)
    (pointer : Nat) (present : pool pointer) (room : p.counts pointer + 1 < 2 ^ 63) :
    NativeIntegerProbeKeyFields allocations heap p pointer := by
  have references := bank.references pointer present
  have dispatch := bank.rich pointer present
  have ranges : NativeByteBuffersDisjoint ⟨pointer, 8⟩ ⟨p.queryPointer + 8, 8⟩ ∧
      NativeByteBuffersDisjoint ⟨pointer, 8⟩ ⟨p.queryPointer + 16, 8 + 4 * (p.sizes p.queryPointer).natAbs⟩ := by
    by_cases same : pointer = p.queryPointer
    · subst pointer
      exact ⟨Or.inl (by change p.queryPointer + 8 ≤ p.queryPointer + 8; omega),
        Or.inl (by change p.queryPointer + 8 ≤ p.queryPointer + 16; omega)⟩
    · exact nativeLongPayload_reference_fields_separate _ _ _ _ (bank.pairs pointer present p.queryPointer selected same)
  exact ⟨references.headerOwned, references.countRead, references.positive, room, bank.integers pointer present,
    ⟨dispatch.leftType, (bank.hashes p.queryPointer selected).objectType, dispatch.richSlot, dispatch.typeFlags,
      dispatch.typeNonzero, dispatch.symbolNonzero, dispatch.longSubclass⟩,
    nativeLongRichCompareGeometry_retarget _ _ _ _ _ _ _ _ _ _ _ (bank.geometry pointer present) (bank.geometry p.queryPointer selected),
    nativeIntegerProtectedRanges_retarget (nativeIntegerHashClientParameters p pointer) pointer p.queryPointer
      (bank.protectedRanges pointer present) ranges.1 ranges.2,
    bank.currentSeparate pointer present, bank.interpreterSeparate pointer present⟩

theorem nativeIntegerRegistryBank_probe_fields (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (state : SourceSetStoredState Int) (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (bank : NativeIntegerRegistryBank allocations heap p state.array.entries scratch longHashSymbol pool) (selected : pool p.queryPointer)
    (room : ∀ pointer, pool pointer → p.counts pointer + 1 < 2 ^ 63)
    (represented : NativeSetStoredWords (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.object p.table state)
    (storage : NativeSetStorage allocations p.object p.table state.array.entries.length)
    (counts : SourceSetStoredMatches state) (allocation : SourceSetArrayAllocationValid 16 state.array)
    (bits : p.tableBits = state.array.tableBits) :
    NativeIntegerProbeTableFields allocations heap (nativeIntegerHashedParameters heap p) state.array.entries := by
  let hashed := nativeIntegerHashedParameters heap p
  have current := nativeIntegerRegistryBank_hashed allocations heap p state.array.entries scratch longHashSymbol pool bank
  have capacity : state.array.entries.length = nativeIntegerProbeCapacity hashed := by
    change state.array.entries.length = 2 ^ p.tableBits
    rw [bits]; exact allocation.1
  have metadataCapacity : state.metadata.capacity = nativeIntegerProbeCapacity hashed := by
    rw [counts]; exact capacity
  have tableRead := nativeSetStoredWords_read_table allocations (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.object p.table state represented storage
  have maskRead := nativeSetStoredWords_read_mask allocations (nativeAlignedByteWordHeap heap) p.dummy (nativeLongDecodedValue heap) p.object p.table state represented storage
  rw [metadataCapacity] at maskRead
  have hashRange := pythonLongHash_signed64 (nativeLongDecodedValue heap p.queryPointer)
  refine ⟨⟨hashRange.1, hashRange.2, (bank.hashes p.queryPointer selected).objectNonzero, bank.nonUnicode,
    tableRead, maskRead, bank.threadFields, bank.room, bank.limitBound, bank.integers p.queryPointer selected, bank.boolFields⟩,
    capacity, storage.2.1, represented.2.2.2.2.1, ?_⟩
  intro slot inside value pointer cached active
  have present := bank.active slot inside value pointer cached active
  exact nativeIntegerRegistryBank_key_fields allocations heap hashed state.array.entries scratch longHashSymbol pool current selected pointer present (room pointer present)

theorem nativeIntegerRegistryBank_call_geometry (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (entries : List (PythonSetProbeEntry Int)) (scratch longHashSymbol : Nat) (pool : Nat → Prop)
    (bank : NativeIntegerRegistryBank allocations heap p entries scratch longHashSymbol pool) (selected : pool p.queryPointer) :
    NativeIntegerAddQueryGeometry p entries ∧ NativeIntegerAddResizeGeometry allocations p entries scratch := by
  have payload := bank.payloads p.queryPointer selected
  have header := nativeWordSubview_disjoint (nativeReferenceCountBuffer p.queryPointer) (nativeSetHeaderBuffer p.object)
    (nativeLongPayloadBuffer p.queryPointer (p.sizes p.queryPointer)) (nativeSetObjectBuffer p.object)
    (nativeLongPayload_reference_subview _ _) (nativeSetHeader_subview _) payload.2.1.symm
  have table := nativeWordSubview_disjoint (nativeReferenceCountBuffer p.queryPointer) (nativeSetTableBuffer p.table entries.length)
    (nativeLongPayloadBuffer p.queryPointer (p.sizes p.queryPointer)) (nativeSetTableBuffer p.table entries.length)
    (nativeLongPayload_reference_subview _ _) (nativeWordSubview_refl _) payload.2.2.1.symm
  refine ⟨⟨?_, ?_, bank.protectedRanges p.queryPointer selected, bank.currentSeparate p.queryPointer selected,
    bank.interpreterSeparate p.queryPointer selected, ?_⟩,
    ⟨payload, fun slot inside value pointer cached active => bank.payloads pointer (bank.active slot inside value pointer cached active)⟩⟩
  · change p.queryPointer + 8 * 1 ≤ p.object ∨ p.object + 8 * 8 ≤ p.queryPointer at header
    change p.queryPointer + 8 ≤ p.object ∨ p.object + 64 ≤ p.queryPointer
    omega
  · change p.queryPointer + 8 * 1 ≤ p.table ∨ p.table + 8 * (2 * entries.length) ≤ p.queryPointer at table
    change p.queryPointer + 8 ≤ p.table ∨ p.table + 16 * entries.length ≤ p.queryPointer
    omega
  · intro slot inside value pointer cached active
    by_cases same : pointer = p.queryPointer
    · subst pointer
      exact ⟨Or.inl (by change p.queryPointer + 8 ≤ p.queryPointer + 8; omega),
        Or.inl (by change p.queryPointer + 8 ≤ p.queryPointer + 16; omega)⟩
    · exact nativeLongPayload_reference_fields_separate _ _ _ _
        (bank.pairs p.queryPointer selected pointer (bank.active slot inside value pointer cached active) (Ne.symm same))

end LNF.Reducible
