module

public import LNF.Reducible.SourceNativeSetLifetimeFrame
import LNF.Reducible.SourceNativeSetSmallCopy

public section

/-! Embedded alias rebuild saves actual scratch words before clearing;
its exact memory events derive an object/scratch write footprint and frames
for every disjoint client buffer. Scratch is never the original heap owner. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeSetResizeSmallBody_footprint_exists (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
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
      NativeMemoryWritesWithin events [nativeSetObjectBuffer object, nativeSetTableBuffer scratch 8] ∧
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
  obtain ⟨entries, scans, slots, rounds, finalHeap, events, kernel, native, memory, footprint, finalWords, finalMatch, keys, scanCount, cost⟩ :=
    nativeSetResizeBody_footprint_exists allocations allocationsValid _ copiedValid dummy dummyPositive dummyBound objectValue object (object + 64) scratch (object + 64) minimum signed
      state objectAfter currentStorage (by rw [size]; decide) countMatch request (fun impossible => purge impossible.2.2)
      (by simpa [nativeSetSmallBuffer] using scratchAfter) sourceOwned target tableSeparate headerSeparate
  have copyFootprint : NativeMemoryWritesWithin [.write (.memcpy (nativeSetSmallBuffer object) (nativeSetTableBuffer scratch 8))]
      [nativeSetObjectBuffer object, nativeSetTableBuffer scratch 8] := by
    apply nativeMemoryWritesWithin_subviews (nativeOwnedMemoryRun_footprint allocations copyMemory)
    intro buffer present
    simp [nativeMemoryWriteTargets, nativeWordPrimitiveWriteTarget] at present
    subst buffer
    exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, nativeWordSubview_refl _⟩
  have bodyFootprint : NativeMemoryWritesWithin events [nativeSetObjectBuffer object, nativeSetTableBuffer scratch 8] := by
    apply nativeMemoryWritesWithin_subviews footprint
    intro buffer present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with header | table
    · subst buffer
      exact ⟨_, List.mem_cons_self, nativeSetHeader_subview object⟩
    · subst buffer
      rw [newSize]
      exact ⟨_, List.mem_cons_self, nativeSetSmall_subview object⟩
  refine ⟨nativeSetReadOldTableMalloced_small heap dummy objectValue object state represented, entries, scans, slots, rounds, finalHeap, _, kernel,
    nativeOwnedMemoryRun_append allocations copyMemory memory, nativeMemoryWritesWithin_append copyFootprint bodyFootprint, finalWords, finalMatch, keys, scanCount.trans size, ?_⟩
  simpa only [newSize, Nat.reduceAdd, Nat.reduceMul] using cost

end LNF.Reducible
