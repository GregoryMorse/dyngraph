module

public import LNF.NativeWordAccess
public import LNF.Reducible.SourceNativeSetLayout

public section

/-! Actual initialized native fill/used/mask/table reads and ghost decoding.
Current live ownership and table/header separation are ordinary physical
storage inputs, including the borrowed smalltable. Native counter signedness
is derived from preceding allocation/count invariants, not stipulated output.
Type/hash/equality/callback/refcount/byte/ABI realization remains separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

@[expose] def NativeSetStorage (allocations : List NativeWordBuffer) (object table slots : Nat) : Prop :=
  NativeWordOwns allocations (nativeSetObjectBuffer object) ∧ NativeWordOwns allocations (nativeSetTableBuffer table slots) ∧
    NativeWordBuffersDisjoint (nativeSetTableBuffer table slots) (nativeSetHeaderBuffer object)

theorem nativeSetStorage_small (allocations : List NativeWordBuffer) (object : Nat)
    (owned : NativeWordOwns allocations (nativeSetObjectBuffer object)) : NativeSetStorage allocations object (object + 64) 8 :=
  ⟨owned, nativeWordOwns_subview allocations _ _ owned (nativeSetSmall_subview object), nativeSetSmall_header_disjoint object⟩

theorem nativeSetStorage_external (allocations : List NativeWordBuffer) (object table slots : Nat)
    (owned : NativeWordOwns allocations (nativeSetObjectBuffer object)) (tableOwned : NativeWordOwns allocations (nativeSetTableBuffer table slots))
    (separate : NativeWordBuffersDisjoint (nativeSetTableBuffer table slots) (nativeSetObjectBuffer object)) :
    NativeSetStorage allocations object table slots :=
  ⟨owned, tableOwned, nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) (nativeSetHeader_subview object) separate⟩

@[expose] def nativeSetLoadFields (heap : NativeWordHeap) (object : Nat) : Option (PythonSetMetadata × Nat) :=
  (heap (object + 16)).bind fun filled => (heap (object + 24)).bind fun used =>
    (heap (object + 32)).bind fun mask => (heap (object + 40)).map fun table => (⟨mask + 1, used, filled⟩, table)

theorem nativeSetLoadFields_stored (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (object table : Nat)
    (state : SourceSetStoredState V) (represented : NativeSetStoredWords heap dummy objectValue object table state)
    (capacityPositive : 0 < state.metadata.capacity) : nativeSetLoadFields heap object = some (state.metadata, table) := by
  unfold nativeSetLoadFields
  rw [represented.1, represented.2.1, represented.2.2.1, represented.2.2.2.1]
  simp only [Option.bind_some, Option.map_some]
  have cap : state.metadata.capacity - 1 + 1 = state.metadata.capacity := by omega
  rw [cap]

theorem nativeSetStoredWords_read_fill (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat)
    (objectValue : Nat → V) (object table : Nat) (state : SourceSetStoredState V)
    (represented : NativeSetStoredWords heap dummy objectValue object table state)
    (storage : NativeSetStorage allocations object table state.array.entries.length) :
    NativeOwnedWordRead allocations heap (nativeSetHeaderBuffer object) 2 state.metadata.filled :=
  ⟨nativeWordOwns_subview allocations _ _ storage.1 (nativeSetHeader_subview object), by change 2 < 8; decide, represented.1⟩

theorem nativeSetStoredWords_read_used (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat)
    (objectValue : Nat → V) (object table : Nat) (state : SourceSetStoredState V)
    (represented : NativeSetStoredWords heap dummy objectValue object table state)
    (storage : NativeSetStorage allocations object table state.array.entries.length) :
    NativeOwnedWordRead allocations heap (nativeSetHeaderBuffer object) 3 state.metadata.used :=
  ⟨nativeWordOwns_subview allocations _ _ storage.1 (nativeSetHeader_subview object), by change 3 < 8; decide, represented.2.1⟩

theorem nativeSetStoredWords_read_mask (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat)
    (objectValue : Nat → V) (object table : Nat) (state : SourceSetStoredState V)
    (represented : NativeSetStoredWords heap dummy objectValue object table state)
    (storage : NativeSetStorage allocations object table state.array.entries.length) :
    NativeOwnedWordRead allocations heap (nativeSetHeaderBuffer object) 4 (state.metadata.capacity - 1) :=
  ⟨nativeWordOwns_subview allocations _ _ storage.1 (nativeSetHeader_subview object), by change 4 < 8; decide, represented.2.2.1⟩

theorem nativeSetStoredWords_read_table (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat)
    (objectValue : Nat → V) (object table : Nat) (state : SourceSetStoredState V)
    (represented : NativeSetStoredWords heap dummy objectValue object table state)
    (storage : NativeSetStorage allocations object table state.array.entries.length) :
    NativeOwnedWordRead allocations heap (nativeSetHeaderBuffer object) 5 table :=
  ⟨nativeWordOwns_subview allocations _ _ storage.1 (nativeSetHeader_subview object), by change 5 < 8; decide, represented.2.2.2.1⟩

theorem nativeSetStored_counter_bounds (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (state : SourceSetStoredState V) (countMatch : SourceSetStoredMatches state)
    (allocation : SourceSetArrayAllocationValid elementBytes state.array)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.array.entries)) :
    0 < state.metadata.capacity ∧ state.metadata.used + 1 < 2 ^ 63 ∧ state.metadata.filled + 1 < 2 ^ 63 := by
  have increments := sourceSetArrayAllocationValid_increment elementBytes pointerBytes state.array allocation metadata
  have positive : 0 < state.array.entries.length := by rw [allocation.1]; exact Nat.two_pow_pos _
  rw [countMatch]
  exact ⟨positive, increments.1, increments.2⟩

theorem nativeSetSigned64Decode_nonnegative (value : Nat) (bounded : value < 2 ^ 63) : nativeSigned64Decode value = (value : Int) := by
  simp [nativeSigned64Decode, bounded]

theorem nativeSetLoadEntry_words (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (table index : Nat)
    (entry : PythonSetProbeEntry V) (loaded : nativeSetLoadEntry heap dummy objectValue table index = some entry) :
    ∃ pointer cached, heap (nativeSetKeyAddress table index) = some pointer ∧ heap (nativeSetHashAddress table index) = some cached ∧
      nativeSetEntryDecode dummy objectValue pointer cached = some entry := by
  unfold nativeSetLoadEntry at loaded
  cases key : heap (nativeSetKeyAddress table index) with
  | none => simp [key] at loaded
  | some pointer =>
    cases cache : heap (nativeSetHashAddress table index) with
    | none => simp [key, cache] at loaded
    | some cached => exact ⟨pointer, cached, rfl, rfl, by simpa only [key, cache, Option.bind_some] using loaded⟩

theorem nativeSetTableWords_entries_valid (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap) (dummy : Nat)
    (objectValue : Nat → V) (table : Nat) (entries : List (PythonSetProbeEntry V))
    (represented : NativeSetTableWords heap dummy objectValue table entries) (index : Nat) (inside : index < entries.length) :
    NativeSetEntryValid dummy objectValue (sourceSetProbeArray entries index) := by
  obtain ⟨pointer, cached, key, cache, decoded⟩ := nativeSetLoadEntry_words heap dummy objectValue table index _ (represented index inside)
  exact nativeSetEntryDecode_valid dummy objectValue pointer cached (heapValid _ pointer key) (heapValid _ cached cache) _ decoded

theorem nativeSetTableWords_read_entry (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat)
    (objectValue : Nat → V) (table : Nat) (entries : List (PythonSetProbeEntry V))
    (represented : NativeSetTableWords heap dummy objectValue table entries)
    (owned : NativeWordOwns allocations (nativeSetTableBuffer table entries.length)) (index : Nat) (inside : index < entries.length) :
    ∃ pointer cached, NativeOwnedWordRead allocations heap (nativeSetTableBuffer table entries.length) (2 * index) pointer ∧
      NativeOwnedWordRead allocations heap (nativeSetTableBuffer table entries.length) (2 * index + 1) cached ∧
      nativeSetEntryDecode dummy objectValue pointer cached = some (sourceSetProbeArray entries index) := by
  obtain ⟨pointer, cached, key, cache, decoded⟩ := nativeSetLoadEntry_words heap dummy objectValue table index _ (represented index inside)
  refine ⟨pointer, cached, ⟨owned, by change 2 * index < 2 * entries.length; omega, ?_⟩,
    ⟨owned, by change 2 * index + 1 < 2 * entries.length; omega, ?_⟩, decoded⟩
  · rwa [← nativeSetKeyAddress_word table entries.length index]
  · rwa [← nativeSetHashAddress_word table entries.length index]

end LNF.Reducible
