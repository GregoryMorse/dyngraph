module

public import LNF.Reducible.SourceNativeSetReads

public section

/-! Literal native unused-add and found-discard memory prefixes. Counters
are read from the heap and updated in source order; the returned probe index
selects the SAME entry writes. Initialization, header/table separation and
word bounds derive the stored-state projection and exact frames. Resize,
allocation failure and key DECREF/callback realization remain caller jobs. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

@[expose] def nativeSetAddCounters (heap : NativeWordHeap) (object : Nat) : NativeWordHeap :=
  let filled := nativeWordStore heap (object + 16) ((heap (object + 16)).getD 0 + 1)
  nativeWordStore filled (object + 24) ((filled (object + 24)).getD 0 + 1)

@[expose] def nativeSetAddPrefix (heap : NativeWordHeap) (dummy object table index : Nat) (query : V) (identity : Nat) (hash : Int) : NativeWordHeap :=
  nativeSetStoreEntry (nativeSetAddCounters heap object) dummy table index (.active query identity hash)

@[expose] def nativeSetDiscardPrefix (heap : NativeWordHeap) (dummy object table index : Nat) : NativeWordHeap :=
  let written := nativeSetStoreEntry (V := V) heap dummy table index .dummy
  nativeWordStore written (object + 24) ((written (object + 24)).getD 0 - 1)

theorem nativeSetAddCounters_fields (heap : NativeWordHeap) (object filled used : Nat)
    (filledField : heap (object + 16) = some filled) (usedField : heap (object + 24) = some used)
    (filledBound : filled + 1 < 2 ^ 64) (usedBound : used + 1 < 2 ^ 64) :
    nativeSetAddCounters heap object (object + 16) = some (filled + 1) ∧
    nativeSetAddCounters heap object (object + 24) = some (used + 1) := by
  simp [nativeSetAddCounters, nativeWordStore, filledField, usedField, Nat.mod_eq_of_lt filledBound, Nat.mod_eq_of_lt usedBound]

theorem nativeSetAddCounters_other (heap : NativeWordHeap) (object address : Nat)
    (notFill : address ≠ object + 16) (notUsed : address ≠ object + 24) :
    nativeSetAddCounters heap object address = heap address := by
  unfold nativeSetAddCounters
  rw [nativeWordStore_other _ _ _ _ notUsed, nativeWordStore_other _ _ _ _ notFill]

theorem nativeSetAddCounters_frame (heap : NativeWordHeap) (object : Nat) (kept : NativeWordBuffer)
    (separate : NativeWordBuffersDisjoint (nativeSetHeaderBuffer object) kept) (address : Nat) (member : NativeWordMember kept address) :
    nativeSetAddCounters heap object address = heap address := by
  unfold nativeSetAddCounters
  rw [show object + 24 = nativeWordAddress (nativeSetHeaderBuffer object) 3 from rfl,
    nativeWordStore_frame _ _ kept separate 3 (by change 3 < 8; decide) _ address member,
    show object + 16 = nativeWordAddress (nativeSetHeaderBuffer object) 2 from rfl,
    nativeWordStore_frame _ _ kept separate 2 (by change 2 < 8; decide) _ address member]

theorem nativeSetAddCounters_table (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (object table : Nat)
    (entries : List (PythonSetProbeEntry V)) (represented : NativeSetTableWords heap dummy objectValue table entries)
    (separate : NativeWordBuffersDisjoint (nativeSetTableBuffer table entries.length) (nativeSetHeaderBuffer object)) :
    NativeSetTableWords (nativeSetAddCounters heap object) dummy objectValue table entries :=
  nativeSetTableWords_frame heap _ dummy objectValue table entries represented
    (nativeSetAddCounters_frame heap object _ separate.symm)

theorem nativeSetStoreEntry_header (heap : NativeWordHeap) (dummy object table slots index : Nat) (entry : PythonSetProbeEntry V)
    (inside : index < slots) (separate : NativeWordBuffersDisjoint (nativeSetTableBuffer table slots) (nativeSetHeaderBuffer object))
    (field : Nat) (fieldInside : field < 8) :
    nativeSetStoreEntry heap dummy table index entry (object + 8 * field) = heap (object + 8 * field) :=
  nativeSetStoreEntry_frame heap dummy table slots index entry inside _ separate _ (nativeWordAddress_member _ field fieldInside)

theorem nativeSetAddPrefix_stored (heap : NativeWordHeap) (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (object table : Nat) (state : SourceSetStoredState V)
    (represented : NativeSetStoredWords heap dummy objectValue object table state)
    (separate : NativeWordBuffersDisjoint (nativeSetTableBuffer table state.array.entries.length) (nativeSetHeaderBuffer object))
    (index : Nat) (inside : index < state.array.entries.length) (query : V) (identity : Nat) (hash : Int)
    (entryValid : NativeSetEntryValid dummy objectValue (.active query identity hash))
    (filledBound : state.metadata.filled + 1 < 2 ^ 64) (usedBound : state.metadata.used + 1 < 2 ^ 64) :
    NativeSetStoredWords (nativeSetAddPrefix heap dummy object table index query identity hash) dummy objectValue object table
      (sourceSetStoredAdded state query identity hash index) := by
  have fields := nativeSetAddCounters_fields heap object state.metadata.filled state.metadata.used represented.1 represented.2.1 filledBound usedBound
  have tableBefore := nativeSetAddCounters_table heap dummy objectValue object table state.array.entries represented.2.2.2.2.1 separate
  have tableAfter := nativeSetStoreEntry_array _ dummy dummyPositive dummyBound objectValue table state.array.entries tableBefore index inside
    (.active query identity hash) entryValid
  change _ = some (state.metadata.filled + 1) ∧ _ = some (state.metadata.used + 1) ∧ _ = some (state.metadata.capacity - 1) ∧
    _ = some table ∧ NativeSetTableWords _ dummy objectValue table (sourceSetProbeWrite state.array.entries index (.active query identity hash)) ∧
    state.array.embedded = decide (table = object + 64)
  refine ⟨?_, ?_, ?_, ?_, tableAfter, represented.2.2.2.2.2⟩
  · rw [nativeSetAddPrefix, show object + 16 = object + 8 * 2 from rfl,
      nativeSetStoreEntry_header _ dummy object table _ index _ inside separate 2 (by decide)]
    exact fields.1
  · rw [nativeSetAddPrefix, show object + 24 = object + 8 * 3 from rfl,
      nativeSetStoreEntry_header _ dummy object table _ index _ inside separate 3 (by decide)]
    exact fields.2
  · rw [nativeSetAddPrefix, show object + 32 = object + 8 * 4 from rfl,
      nativeSetStoreEntry_header _ dummy object table _ index _ inside separate 4 (by decide),
      nativeSetAddCounters_other _ object _ (by omega) (by omega)]
    exact represented.2.2.1
  · rw [nativeSetAddPrefix, show object + 40 = object + 8 * 5 from rfl,
      nativeSetStoreEntry_header _ dummy object table _ index _ inside separate 5 (by decide),
      nativeSetAddCounters_other _ object _ (by omega) (by omega)]
    exact represented.2.2.2.1

theorem nativeSetDiscardPrefix_used (heap : NativeWordHeap) (dummy object table slots index used : Nat)
    (usedField : heap (object + 24) = some used) (usedBound : used < 2 ^ 64) (inside : index < slots)
    (separate : NativeWordBuffersDisjoint (nativeSetTableBuffer table slots) (nativeSetHeaderBuffer object)) :
    nativeSetDiscardPrefix (V := V) heap dummy object table index (object + 24) = some (used - 1) := by
  unfold nativeSetDiscardPrefix
  rw [nativeWordStore_self, show object + 24 = object + 8 * 3 from rfl,
    nativeSetStoreEntry_header heap dummy object table slots index .dummy inside separate 3 (by decide), usedField]
  simp only [Option.getD_some, Nat.mod_eq_of_lt (show used - 1 < 2 ^ 64 by omega)]

theorem nativeSetDiscardPrefix_other_header (heap : NativeWordHeap) (dummy object table slots index field : Nat)
    (inside : index < slots) (separate : NativeWordBuffersDisjoint (nativeSetTableBuffer table slots) (nativeSetHeaderBuffer object))
    (fieldInside : field < 8) (notUsed : field ≠ 3) :
    nativeSetDiscardPrefix (V := V) heap dummy object table index (object + 8 * field) = heap (object + 8 * field) := by
  unfold nativeSetDiscardPrefix
  rw [nativeWordStore_other _ _ _ _ (by omega), nativeSetStoreEntry_header heap dummy object table slots index .dummy inside separate field fieldInside]

theorem nativeSetDiscardPrefix_stored (heap : NativeWordHeap) (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (object table : Nat) (state : SourceSetStoredState V)
    (represented : NativeSetStoredWords heap dummy objectValue object table state)
    (separate : NativeWordBuffersDisjoint (nativeSetTableBuffer table state.array.entries.length) (nativeSetHeaderBuffer object))
    (index : Nat) (inside : index < state.array.entries.length) (usedBound : state.metadata.used < 2 ^ 64) :
    NativeSetStoredWords (nativeSetDiscardPrefix (V := V) heap dummy object table index) dummy objectValue object table (sourceSetStoredDiscarded state index) := by
  have tableAfter := nativeSetStoreEntry_array heap dummy dummyPositive dummyBound objectValue table state.array.entries represented.2.2.2.2.1 index inside .dummy trivial
  change _ = some state.metadata.filled ∧ _ = some (state.metadata.used - 1) ∧ _ = some (state.metadata.capacity - 1) ∧ _ = some table ∧
    NativeSetTableWords _ dummy objectValue table (sourceSetProbeWrite state.array.entries index .dummy) ∧ state.array.embedded = decide (table = object + 64)
  refine ⟨?_, nativeSetDiscardPrefix_used heap dummy object table _ index state.metadata.used represented.2.1 usedBound inside separate,
    ?_, ?_, ?_, represented.2.2.2.2.2⟩
  · rw [show object + 16 = object + 8 * 2 from rfl, nativeSetDiscardPrefix_other_header heap dummy object table _ index 2 inside separate (by decide) (by decide)]
    exact represented.1
  · rw [show object + 32 = object + 8 * 4 from rfl, nativeSetDiscardPrefix_other_header heap dummy object table _ index 4 inside separate (by decide) (by decide)]
    exact represented.2.2.1
  · rw [show object + 40 = object + 8 * 5 from rfl, nativeSetDiscardPrefix_other_header heap dummy object table _ index 5 inside separate (by decide) (by decide)]
    exact represented.2.2.2.1
  · apply nativeSetTableWords_frame (nativeSetStoreEntry (V := V) heap dummy table index .dummy) _ dummy objectValue table
      (sourceSetProbeWrite state.array.entries index .dummy) tableAfter
    intro address member
    rw [sourceSetProbeWrite_length] at member
    unfold nativeSetDiscardPrefix
    rw [show object + 24 = nativeWordAddress (nativeSetHeaderBuffer object) 3 from rfl,
      nativeWordStore_frame _ _ _ separate.symm 3 (by change 3 < 8; decide) _ address member]

theorem nativeSetAddPrefix_frame (heap : NativeWordHeap) (dummy object table slots index : Nat) (query : V) (identity : Nat) (hash : Int)
    (inside : index < slots) (kept : NativeWordBuffer)
    (headerSeparate : NativeWordBuffersDisjoint (nativeSetHeaderBuffer object) kept)
    (tableSeparate : NativeWordBuffersDisjoint (nativeSetTableBuffer table slots) kept) (address : Nat) (member : NativeWordMember kept address) :
    nativeSetAddPrefix heap dummy object table index query identity hash address = heap address := by
  unfold nativeSetAddPrefix
  rw [nativeSetStoreEntry_frame _ dummy table slots index _ inside kept tableSeparate address member,
    nativeSetAddCounters_frame heap object kept headerSeparate address member]

theorem nativeSetDiscardPrefix_frame (heap : NativeWordHeap) (dummy object table slots index : Nat) (inside : index < slots) (kept : NativeWordBuffer)
    (headerSeparate : NativeWordBuffersDisjoint (nativeSetHeaderBuffer object) kept)
    (tableSeparate : NativeWordBuffersDisjoint (nativeSetTableBuffer table slots) kept) (address : Nat) (member : NativeWordMember kept address) :
    nativeSetDiscardPrefix (V := V) heap dummy object table index address = heap address := by
  unfold nativeSetDiscardPrefix
  rw [show object + 24 = nativeWordAddress (nativeSetHeaderBuffer object) 3 from rfl,
    nativeWordStore_frame _ _ kept headerSeparate 3 (by change 3 < 8; decide) _ address member,
    nativeSetStoreEntry_frame heap dummy table slots index _ inside kept tableSeparate address member]

@[expose] def nativeSetReadAddGuard (heap : NativeWordHeap) (object : Nat) : Option Bool :=
  (heap (object + 16)).bind fun filled => (heap (object + 32)).map fun mask => decide ((filled * 5) % 2 ^ 64 < (mask * 3) % 2 ^ 64)

@[expose] def nativeSetReadAddMinimum (heap : NativeWordHeap) (object : Nat) : Option Nat :=
  (heap (object + 24)).map pythonSetAddMinimum

theorem nativeSetReadAddGuard_projection (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (object table : Nat)
    (state : SourceSetStoredState V) (query : V) (identity index : Nat) (hash : Int)
    (represented : NativeSetStoredWords heap dummy objectValue object table (sourceSetStoredAdded state query identity hash index)) :
    nativeSetReadAddGuard heap object = some true ↔ SourceSetStoredGuard state := by
  unfold nativeSetReadAddGuard
  rw [represented.1, represented.2.2.1]
  simp [sourceSetStoredAdded, SourceSetStoredGuard]

theorem nativeSetReadAddMinimum_projection (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (object table : Nat)
    (state : SourceSetStoredState V) (query : V) (identity index : Nat) (hash : Int)
    (represented : NativeSetStoredWords heap dummy objectValue object table (sourceSetStoredAdded state query identity hash index)) :
    nativeSetReadAddMinimum heap object = some (sourceSetStoredMinimum state) := by
  unfold nativeSetReadAddMinimum
  rw [represented.2.1]
  rfl

end LNF.Reducible
