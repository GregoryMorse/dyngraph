module

public import LNF.Reducible.SourceNativeSetResizeBody
import LNF.Reducible.SourceNativeSetSmallCopy

public section

/-! The actual embedded eight-slot dummy-purge branch saves old words in
live disjoint scratch BEFORE clearing the aliased smalltable. Copied source
and object fields are derived frames, then the SAME complete resize body
constructs final native/stored matching. The old-malloc flag is captured from
the original table pointer and is false here, so scratch is not passed to free.
Large-table free/refcount/allocator/vendor realization remains separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def nativeSetReadOldTableMalloced (heap : NativeWordHeap) (object : Nat) : Option Bool :=
  (heap (object + 40)).map fun table => decide (table ≠ object + 64)

theorem nativeSetReadOldTableMalloced_small (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (object : Nat)
    (state : SourceSetStoredState V) (represented : NativeSetStoredWords heap dummy objectValue object (object + 64) state) :
    nativeSetReadOldTableMalloced heap object = some false := by
  simp [nativeSetReadOldTableMalloced, represented.2.2.2.1]

theorem nativeSetSmallCopy_stored_frame (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (object scratch : Nat)
    (state : SourceSetStoredState V) (size : state.array.entries.length = 8)
    (represented : NativeSetStoredWords heap dummy objectValue object (object + 64) state)
    (separate : NativeWordBuffersDisjoint (nativeSetObjectBuffer object) (nativeSetTableBuffer scratch 8)) :
    NativeSetStoredWords (nativeWordMemcpy heap (nativeSetSmallBuffer object) (nativeSetTableBuffer scratch 8)) dummy objectValue object (object + 64) state := by
  have frame : ∀ index, index < 25 → nativeWordMemcpy heap (nativeSetSmallBuffer object) (nativeSetTableBuffer scratch 8) (object + 8 * index) =
      heap (object + 8 * index) := by
    intro index inside
    exact nativeWordMemcpy_frame heap _ _ _ separate.symm _ (nativeWordAddress_member _ index inside)
  refine ⟨(frame 2 (by decide)).trans represented.1, (frame 3 (by decide)).trans represented.2.1,
    (frame 4 (by decide)).trans represented.2.2.1, (frame 5 (by decide)).trans represented.2.2.2.1, ?_, represented.2.2.2.2.2⟩
  apply nativeSetTableWords_frame heap _ dummy objectValue (object + 64) state.array.entries represented.2.2.2.2.1
  intro address member
  rw [size] at member
  have inObject := nativeWordSubview_member _ _ (nativeSetSmall_subview object) address member
  exact nativeWordMemcpy_frame heap _ _ _ separate.symm address inObject

theorem nativeSetResizeSmallBody_exists (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
    (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap) (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (object scratch minimum : Nat) (signed : minimum < 2 ^ 63)
    (state : SourceSetStoredState V) (size : state.array.entries.length = 8)
    (represented : NativeSetStoredWords heap dummy objectValue object (object + 64) state) (countMatch : SourceSetStoredMatches state)
    (request : state.metadata.used ≤ minimum) (newSize : (pythonSetAllocationSize minimum).1 = 8)
    (purge : state.metadata.filled ≠ state.metadata.used)
    (objectOwned : NativeWordOwns allocations (nativeSetObjectBuffer object))
    (scratchOwned : NativeWordOwns allocations (nativeSetTableBuffer scratch 8))
    (separate : NativeWordBuffersDisjoint (nativeSetObjectBuffer object) (nativeSetTableBuffer scratch 8)) :
    nativeSetReadOldTableMalloced heap object = some false ∧
    ∃ entries scans slots rounds finalHeap events,
      SourceSetResizeRun minimum state.array.embedded nativeSetHashWord64 state.array.entries entries scans slots rounds ∧
      NativeOwnedMemoryRun allocations events heap finalHeap ∧
      NativeSetStoredWords finalHeap dummy objectValue object (object + 64) (nativeSetResizeBodyState minimum state entries) ∧
      SourceSetStoredMatches (nativeSetResizeBodyState minimum state entries) ∧
      (sourceSetProbeKeys entries).Perm (sourceSetProbeKeys state.array.entries) ∧
      scans = 8 ∧ rounds ≤ state.metadata.used * 21 ∧ slots ≤ state.metadata.used * 210 := by
  have smallOwned := nativeWordOwns_subview allocations _ _ objectOwned (nativeSetSmall_subview object)
  have copyMemory : NativeOwnedMemoryRun allocations [.write (.memcpy (nativeSetSmallBuffer object) (nativeSetTableBuffer scratch 8))] heap
      (nativeWordMemcpy heap (nativeSetSmallBuffer object) (nativeSetTableBuffer scratch 8)) :=
    .next (.write (.memcpy heap _ _ smallOwned scratchOwned rfl (nativeSetSmallCopy_disjoint object scratch separate))) (.done _)
  have copiedValid := nativeOwnedMemoryRun_heap_valid allocations allocationsValid copyMemory heapValid
  have objectAfter := nativeSetSmallCopy_stored_frame heap dummy objectValue object scratch state size represented separate
  have scratchAfter := nativeSetTableWords_copy heap dummy objectValue (object + 64) scratch state.array.entries represented.2.2.2.2.1
  rw [size] at scratchAfter
  have sourceOwned : NativeWordOwns allocations (nativeSetTableBuffer scratch state.array.entries.length) := by rw [size]; exact scratchOwned
  have target : NativeSetResizeTarget allocations object (object + 64) (pythonSetAllocationSize minimum).1 := by rw [newSize]; exact .small objectOwned
  have tableSeparate : NativeWordBuffersDisjoint (nativeSetTableBuffer (object + 64) (pythonSetAllocationSize minimum).1) (nativeSetTableBuffer scratch state.array.entries.length) := by
    rw [newSize, size]
    exact nativeSetSmallCopy_disjoint object scratch separate
  have headerSeparate : NativeWordBuffersDisjoint (nativeSetHeaderBuffer object) (nativeSetTableBuffer scratch state.array.entries.length) := by
    rw [size]
    exact nativeWordSubview_disjoint _ _ _ _ (nativeSetHeader_subview object) (nativeWordSubview_refl _) separate
  have currentStorage : NativeSetStorage allocations object (object + 64) state.array.entries.length := by
    rw [size]
    exact nativeSetStorage_small allocations object objectOwned
  obtain ⟨entries, scans, slots, rounds, finalHeap, events, kernel, native, memory, finalWords, finalMatch, keys, scanCount, cost⟩ :=
    nativeSetResizeBody_exists allocations allocationsValid _ copiedValid dummy dummyPositive dummyBound objectValue object (object + 64) scratch (object + 64) minimum signed
      state objectAfter currentStorage (by rw [size]; decide) countMatch request (fun impossible => purge impossible.2.2)
      (by simpa [nativeSetSmallBuffer] using scratchAfter) sourceOwned target tableSeparate headerSeparate
  refine ⟨nativeSetReadOldTableMalloced_small heap dummy objectValue object state represented, entries, scans, slots, rounds, finalHeap, _, kernel,
    nativeOwnedMemoryRun_append allocations copyMemory memory, finalWords, finalMatch, keys, scanCount.trans size, ?_⟩
  simpa only [newSize, Nat.reduceAdd, Nat.reduceMul] using cost

end LNF.Reducible
