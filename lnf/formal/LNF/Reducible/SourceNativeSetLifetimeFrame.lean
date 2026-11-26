module

public import LNF.Reducible.SourceNativeSetBodyFrame

public section

/-! SAME ordinary native rebuild/allocation/old-pointer retirement with
arbitrary protected client lease and word frames derived from actual writes.
Actual guarded malloc frames all old live views; no desired final frame is
an existence premise. Installed allocator/refcount/GC/runtime stays open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeSetResizeLifetime_frame_exists (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
    (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap) (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (object original destination minimum : Nat) (signed : minimum < 2 ^ 63)
    (state : SourceSetStoredState V) (represented : NativeSetStoredWords heap dummy objectValue object original state)
    (currentStorage : NativeSetStorage allocations object original state.array.entries.length)
    (allocation : SourceSetArrayAllocationValid 16 state.array) (countMatch : SourceSetStoredMatches state) (request : state.metadata.used ≤ minimum)
    (rebuild : ¬ ((pythonSetAllocationSize minimum).1 = 8 ∧ state.array.embedded = true ∧ state.metadata.filled = state.metadata.used))
    (target : NativeSetResizeTarget allocations object destination (pythonSetAllocationSize minimum).1)
    (tableSeparate : NativeWordBuffersDisjoint (nativeSetTableBuffer destination (pythonSetAllocationSize minimum).1) (nativeSetTableBuffer original state.array.entries.length))
    (owner : original ≠ object + 64 → nativeSetTableBuffer original state.array.entries.length ∈ allocations)
    (oldSeparate : original ≠ object + 64 → NativeWordBuffersDisjoint (nativeSetTableBuffer original state.array.entries.length) (nativeSetObjectBuffer object)) :
    ∃ entries scans slots rounds bodyHeap finalHeap finalAllocations events,
      SourceSetResizeRun minimum state.array.embedded nativeSetHashWord64 state.array.entries entries scans slots rounds ∧
      NativeOwnedMemoryRun allocations events heap bodyHeap ∧
      NativeMemoryWritesWithin events [nativeSetHeaderBuffer object, nativeSetTableBuffer destination (pythonSetAllocationSize minimum).1] ∧
      NativeSetResizeExitStep object original state.array.entries.length allocations bodyHeap finalAllocations finalHeap ∧
      NativeWordAllocationsValid finalAllocations ∧ NativeWordHeapValid finalHeap ∧
      NativeSetStoredWords finalHeap dummy objectValue object destination (nativeSetResizeBodyState minimum state entries) ∧
      NativeSetStorage finalAllocations object destination entries.length ∧
      SourceSetStoredMatches (nativeSetResizeBodyState minimum state entries) ∧
      (sourceSetProbeKeys entries).Perm (sourceSetProbeKeys state.array.entries) ∧
      (original ≠ object + 64 → ¬ NativeWordOwns finalAllocations (nativeSetTableBuffer original state.array.entries.length)) ∧
      scans = state.array.entries.length ∧ rounds ≤ state.metadata.used * (13 + (pythonSetAllocationSize minimum).1) ∧
      slots ≤ state.metadata.used * (10 * (13 + (pythonSetAllocationSize minimum).1)) ∧
      ∀ kept, NativeWordOwns allocations kept → 0 < kept.words → NativeWordBuffersDisjoint (nativeSetHeaderBuffer object) kept →
        NativeWordBuffersDisjoint (nativeSetTableBuffer destination (pythonSetAllocationSize minimum).1) kept →
        NativeWordBuffersDisjoint (nativeSetTableBuffer original state.array.entries.length) kept →
        NativeWordOwns finalAllocations kept ∧ ∀ address, NativeWordMember kept address → finalHeap address = heap address := by
  have positive : 0 < state.array.entries.length := by rw [allocation.1]; exact Nat.two_pow_pos _
  obtain ⟨entries, scans, slots, rounds, bodyHeap, events, kernel, native, memory, footprint, bodyWords, countAfter, keys, scanCount, costs⟩ :=
    nativeSetResizeBody_footprint_exists allocations allocationsValid heap heapValid dummy dummyPositive dummyBound objectValue object original original destination minimum signed
      state represented currentStorage positive countMatch request rebuild represented.2.2.2.2.1 currentStorage.2.1 target tableSeparate currentStorage.2.2.symm
  have length := sourceSetResizeRun_capacity minimum state.array.embedded nativeSetHashWord64 kernel allocation.2.1
  have finalPositive : 0 < entries.length := by rw [length, pythonSetAllocationSize_power minimum]; exact Nat.two_pow_pos _
  have bodyStorage : NativeSetStorage allocations object destination entries.length := by
    rw [length]
    exact nativeSetResizeTarget_storage allocations object destination _ target
  have separate : original ≠ object + 64 → NativeWordBuffersDisjoint (nativeSetTableBuffer original state.array.entries.length) (nativeSetObjectBuffer object) ∧
      NativeWordBuffersDisjoint (nativeSetTableBuffer original state.array.entries.length) (nativeSetTableBuffer destination entries.length) := by
    intro large
    refine ⟨oldSeparate large, ?_⟩
    rw [length]
    exact tableSeparate.symm
  have exitStep := nativeSetResizeExitStep_exists allocations bodyHeap object original state.array.entries.length owner
  have exitValid := nativeSetResizeExitStep_valid object original state.array.entries.length exitStep allocationsValid
    (nativeOwnedMemoryRun_heap_valid allocations allocationsValid memory heapValid)
  refine ⟨entries, scans, slots, rounds, bodyHeap, _, _, events, kernel, memory, footprint, exitStep, exitValid.1, exitValid.2,
    nativeSetResizeExitStep_stored_frame object original _ exitStep dummy objectValue destination _ bodyWords separate,
    nativeSetResizeExitStep_storage object original _ exitStep destination _ finalPositive bodyStorage separate, countAfter, keys,
    fun large => nativeSetResizeExitStep_retired object original _ exitStep allocationsValid large positive, scanCount, costs.1, costs.2, ?_⟩
  intro kept owned keptPositive headerFrame tableFrame oldFrame
  refine ⟨nativeSetResizeExitStep_keeps_view object original _ exitStep kept owned keptPositive oldFrame, ?_⟩
  intro address member
  have before := nativeOwnedMemoryRun_disjoint_frame allocations memory _ footprint kept (fun region present => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with header | table
    · subst region; exact headerFrame
    · subst region; exact tableFrame) address member
  exact (nativeSetResizeExitStep_view_frame object original _ exitStep kept oldFrame address member).trans before

theorem nativeSetMallocResizeLifetime_frame_exists (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
    (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap) (malloc : Nat → Option Nat)
    (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64) (objectValue : Nat → V) (object original minimum pointer : Nat)
    (signed : minimum < 2 ^ 63) (large : (pythonSetAllocationSize minimum).1 ≠ 8)
    {allocatedAllocations : List NativeWordBuffer} {allocatedHeap : NativeWordHeap}
    (allocationStep : NativeSetTableMallocStep malloc (pythonSetAllocationSize minimum).1 allocations heap (some pointer) allocatedAllocations allocatedHeap)
    (state : SourceSetStoredState V) (represented : NativeSetStoredWords heap dummy objectValue object original state)
    (currentStorage : NativeSetStorage allocations object original state.array.entries.length)
    (allocation : SourceSetArrayAllocationValid 16 state.array) (countMatch : SourceSetStoredMatches state) (request : state.metadata.used ≤ minimum)
    (owner : original ≠ object + 64 → nativeSetTableBuffer original state.array.entries.length ∈ allocations)
    (oldSeparate : original ≠ object + 64 → NativeWordBuffersDisjoint (nativeSetTableBuffer original state.array.entries.length) (nativeSetObjectBuffer object)) :
    ∃ entries scans slots rounds bodyHeap finalHeap finalAllocations events,
      SourceSetResizeRun minimum state.array.embedded nativeSetHashWord64 state.array.entries entries scans slots rounds ∧
      NativeOwnedMemoryRun allocatedAllocations events allocatedHeap bodyHeap ∧
      NativeSetResizeExitStep object original state.array.entries.length allocatedAllocations bodyHeap finalAllocations finalHeap ∧
      NativeWordAllocationsValid finalAllocations ∧ NativeWordHeapValid finalHeap ∧
      NativeSetStoredWords finalHeap dummy objectValue object pointer (nativeSetResizeBodyState minimum state entries) ∧
      NativeSetStorage finalAllocations object pointer entries.length ∧
      SourceSetStoredMatches (nativeSetResizeBodyState minimum state entries) ∧
      (sourceSetProbeKeys entries).Perm (sourceSetProbeKeys state.array.entries) ∧
      (original ≠ object + 64 → ¬ NativeWordOwns finalAllocations (nativeSetTableBuffer original state.array.entries.length)) ∧
      scans = state.array.entries.length ∧ rounds ≤ state.metadata.used * (13 + (pythonSetAllocationSize minimum).1) ∧
      slots ≤ state.metadata.used * (10 * (13 + (pythonSetAllocationSize minimum).1)) ∧
      ∀ kept, NativeWordOwns allocations kept → 0 < kept.words → NativeWordBuffersDisjoint (nativeSetHeaderBuffer object) kept →
        NativeWordBuffersDisjoint (nativeSetTableBuffer original state.array.entries.length) kept →
        NativeWordOwns finalAllocations kept ∧ ∀ address, NativeWordMember kept address → finalHeap address = heap address := by
  have afterValid := nativeSetTableMallocStep_valid malloc _ allocationStep allocationsValid heapValid
  obtain ⟨entries, scans, slots, rounds, bodyHeap, finalHeap, finalAllocations, events, kernel, memory, footprint, exitStep, finalValid, heapAfter,
    words, storageAfter, countMatchAfter, keys, retired, scanCount, roundsBound, slotsBound, frames⟩ :=
    nativeSetResizeLifetime_frame_exists allocatedAllocations afterValid.1 allocatedHeap afterValid.2 dummy dummyPositive dummyBound objectValue object original pointer minimum signed
      state (nativeSetTableMallocStep_stored_frame malloc _ allocationStep dummy objectValue object original state represented currentStorage)
      (nativeSetTableMallocStep_storage malloc _ allocationStep object original _ currentStorage) allocation countMatch request (fun impossible => large impossible.1)
      (nativeSetTableMallocStep_target malloc _ large allocationStep object currentStorage.1)
      (nativeSetTableMallocStep_separate malloc _ allocationStep _ currentStorage.2.1)
      (fun notSmall => nativeSetTableMallocStep_owner malloc _ allocationStep _ (owner notSmall)) oldSeparate
  refine ⟨entries, scans, slots, rounds, bodyHeap, finalHeap, finalAllocations, events, kernel, memory, exitStep, finalValid, heapAfter,
    words, storageAfter, countMatchAfter, keys, retired, scanCount, roundsBound, slotsBound, ?_⟩
  intro kept owned positive headerSeparate oldFrame
  have after := frames kept (nativeSetTableMallocStep_owns malloc _ allocationStep kept owned) positive headerSeparate
    (nativeSetTableMallocStep_separate malloc _ allocationStep kept owned) oldFrame
  exact ⟨after.1, fun address member => (after.2 address member).trans (nativeSetTableMallocStep_frame malloc _ allocationStep kept owned address member)⟩

end LNF.Reducible
