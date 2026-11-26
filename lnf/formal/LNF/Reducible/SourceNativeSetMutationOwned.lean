module

public import LNF.Reducible.SourceNativeSetMutation

public section

/-! Initialized owned reads and stores in the literal mutation-prefix order.
Unused add reads/increments fill, reads/increments used, then writes key/hash.
Found discard retains the old key read, writes dummy/hash, then reads/decrements
used. The old key remains an observation for the later DECREF boundary; this
file does not replace it by a no-op or claim native callback/refcount safety. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

theorem nativeSetInitialized_getD (heap : NativeWordHeap) (address value : Nat) (observed : heap address = some value) :
    heap address = some ((heap address).getD 0) := by rw [observed]; rfl

@[expose] def nativeSetAddPrefix_events (heap : NativeWordHeap) (object table slots index identity : Nat) (hash : Int) : List NativeOwnedMemoryEvent :=
  let filled := (heap (object + 16)).getD 0
  let afterFill := nativeWordStore heap (object + 16) (filled + 1)
  let used := (afterFill (object + 24)).getD 0
  [.read (nativeSetHeaderBuffer object) 2 filled, .write (.store (nativeSetHeaderBuffer object) 2 (filled + 1)),
    .read (nativeSetHeaderBuffer object) 3 used, .write (.store (nativeSetHeaderBuffer object) 3 (used + 1)),
    .write (.store (nativeSetTableBuffer table slots) (2 * index) identity),
    .write (.store (nativeSetTableBuffer table slots) (2 * index + 1) (nativeSigned64Encode hash))]

theorem nativeSetAddPrefix_owned (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V)
    (object table : Nat) (state : SourceSetStoredState V) (represented : NativeSetStoredWords heap dummy objectValue object table state)
    (storage : NativeSetStorage allocations object table state.array.entries.length) (index : Nat) (inside : index < state.array.entries.length)
    (query : V) (identity : Nat) (hash : Int) :
    NativeOwnedMemoryRun allocations (nativeSetAddPrefix_events heap object table state.array.entries.length index identity hash) heap
      (nativeSetAddPrefix heap dummy object table index query identity hash) := by
  have headerOwned := nativeWordOwns_subview allocations _ _ storage.1 (nativeSetHeader_subview object)
  have usedAfter : nativeWordStore heap (object + 16) ((heap (object + 16)).getD 0 + 1) (object + 24) = some state.metadata.used := by
    rw [nativeWordStore_other _ _ _ _ (by omega)]
    exact represented.2.1
  unfold nativeSetAddPrefix_events nativeSetAddPrefix nativeSetAddCounters nativeSetStoreEntry nativeSetEntryWords
  rw [nativeSetKeyAddress_word table state.array.entries.length index, nativeSetHashAddress_word table state.array.entries.length index]
  refine .next (.read ⟨headerOwned, by change 2 < 8; decide, nativeSetInitialized_getD heap _ _ represented.1⟩) ?_
  refine .next (.write (.store _ _ 2 _ headerOwned (by change 2 < 8; decide))) ?_
  refine .next (.read ⟨headerOwned, by change 3 < 8; decide, nativeSetInitialized_getD _ _ _ usedAfter⟩) ?_
  refine .next (.write (.store _ _ 3 _ headerOwned (by change 3 < 8; decide))) ?_
  refine .next (.write (.store _ _ (2 * index) identity storage.2.1 (by change 2 * index < 2 * state.array.entries.length; omega))) ?_
  exact .next (.write (.store _ _ (2 * index + 1) _ storage.2.1 (by change 2 * index + 1 < 2 * state.array.entries.length; omega))) (.done _)

@[expose] def nativeSetDiscardPrefix_events (heap : NativeWordHeap) (dummy object table slots index : Nat) : List NativeOwnedMemoryEvent :=
  let written := nativeSetStoreEntry (V := V) heap dummy table index .dummy
  [.read (nativeSetTableBuffer table slots) (2 * index) ((heap (nativeSetKeyAddress table index)).getD 0),
    .write (.store (nativeSetTableBuffer table slots) (2 * index) dummy),
    .write (.store (nativeSetTableBuffer table slots) (2 * index + 1) (2 ^ 64 - 1)),
    .read (nativeSetHeaderBuffer object) 3 ((written (object + 24)).getD 0),
    .write (.store (nativeSetHeaderBuffer object) 3 ((written (object + 24)).getD 0 - 1))]

theorem nativeSetDiscardPrefix_owned (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V)
    (object table : Nat) (state : SourceSetStoredState V) (represented : NativeSetStoredWords heap dummy objectValue object table state)
    (storage : NativeSetStorage allocations object table state.array.entries.length) (index : Nat) (inside : index < state.array.entries.length) :
    NativeOwnedMemoryRun allocations (nativeSetDiscardPrefix_events (V := V) heap dummy object table state.array.entries.length index) heap
      (nativeSetDiscardPrefix (V := V) heap dummy object table index) := by
  have headerOwned := nativeWordOwns_subview allocations _ _ storage.1 (nativeSetHeader_subview object)
  obtain ⟨pointer, cached, keyRead, cacheRead, decoded⟩ := nativeSetTableWords_read_entry allocations heap dummy objectValue table state.array.entries
    represented.2.2.2.2.1 storage.2.1 index inside
  have usedAfter : nativeSetStoreEntry (V := V) heap dummy table index .dummy (object + 24) = some state.metadata.used := by
    rw [show object + 24 = object + 8 * 3 from rfl, nativeSetStoreEntry_header heap dummy object table _ index .dummy inside storage.2.2 3 (by decide)]
    exact represented.2.1
  unfold nativeSetDiscardPrefix_events nativeSetDiscardPrefix nativeSetStoreEntry nativeSetEntryWords
  rw [nativeSetKeyAddress_word table state.array.entries.length index, nativeSetHashAddress_word table state.array.entries.length index]
  unfold nativeSetStoreEntry nativeSetEntryWords at usedAfter
  rw [nativeSetKeyAddress_word table state.array.entries.length index, nativeSetHashAddress_word table state.array.entries.length index] at usedAfter
  refine .next (.read ⟨storage.2.1, by change 2 * index < 2 * state.array.entries.length; omega,
    nativeSetInitialized_getD _ _ pointer keyRead.observed⟩) ?_
  refine .next (.write (.store _ _ (2 * index) dummy storage.2.1 (by change 2 * index < 2 * state.array.entries.length; omega))) ?_
  refine .next (.write (.store _ _ (2 * index + 1) _ storage.2.1 (by change 2 * index + 1 < 2 * state.array.entries.length; omega))) ?_
  refine .next (.read ⟨headerOwned, by change 3 < 8; decide, nativeSetInitialized_getD _ _ _ usedAfter⟩) ?_
  exact .next (.write (.store _ _ 3 _ headerOwned (by change 3 < 8; decide))) (.done _)

theorem nativeSetAddPrefix_heap_valid (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
    (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap) (dummy : Nat) (objectValue : Nat → V) (object table : Nat)
    (state : SourceSetStoredState V) (represented : NativeSetStoredWords heap dummy objectValue object table state)
    (storage : NativeSetStorage allocations object table state.array.entries.length) (index : Nat) (inside : index < state.array.entries.length)
    (query : V) (identity : Nat) (hash : Int) : NativeWordHeapValid (nativeSetAddPrefix heap dummy object table index query identity hash) :=
  nativeOwnedMemoryRun_heap_valid allocations allocationsValid (nativeSetAddPrefix_owned allocations heap dummy objectValue object table state represented storage index inside query identity hash) heapValid

theorem nativeSetDiscardPrefix_heap_valid (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
    (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap) (dummy : Nat) (objectValue : Nat → V) (object table : Nat)
    (state : SourceSetStoredState V) (represented : NativeSetStoredWords heap dummy objectValue object table state)
    (storage : NativeSetStorage allocations object table state.array.entries.length) (index : Nat) (inside : index < state.array.entries.length) :
    NativeWordHeapValid (nativeSetDiscardPrefix (V := V) heap dummy object table index) :=
  nativeOwnedMemoryRun_heap_valid allocations allocationsValid (nativeSetDiscardPrefix_owned allocations heap dummy objectValue object table state represented storage index inside) heapValid

end LNF.Reducible
