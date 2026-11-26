module

public import LNF.Reducible.SourceNativeSetResizeNoop

public section

/-! SAME successful native rebuild followed by its original-pointer release
branch. Current object/new table ownership and stored/count matching survive;
the old heap table loses its live lease. Ordinary actual allocation-owner
provenance is required, not a supplied completed call or retained-frame result.
These are client memory/lifetime effects, not installed allocator/refcount/GC. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeSetResizeLifetime_exists (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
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
      NativeSetResizeExitStep object original state.array.entries.length allocations bodyHeap finalAllocations finalHeap ∧
      NativeWordAllocationsValid finalAllocations ∧ NativeWordHeapValid finalHeap ∧
      NativeSetStoredWords finalHeap dummy objectValue object destination (nativeSetResizeBodyState minimum state entries) ∧
      NativeSetStorage finalAllocations object destination entries.length ∧
      SourceSetStoredMatches (nativeSetResizeBodyState minimum state entries) ∧
      (sourceSetProbeKeys entries).Perm (sourceSetProbeKeys state.array.entries) ∧
      (original ≠ object + 64 → ¬ NativeWordOwns finalAllocations (nativeSetTableBuffer original state.array.entries.length)) ∧
      scans = state.array.entries.length ∧ rounds ≤ state.metadata.used * (13 + (pythonSetAllocationSize minimum).1) ∧
      slots ≤ state.metadata.used * (10 * (13 + (pythonSetAllocationSize minimum).1)) := by
  have positive : 0 < state.array.entries.length := by rw [allocation.1]; exact Nat.two_pow_pos _
  obtain ⟨entries, scans, slots, rounds, bodyHeap, events, kernel, native, memory, bodyWords, countAfter, keys, scanCount, costs⟩ :=
    nativeSetResizeBody_exists allocations allocationsValid heap heapValid dummy dummyPositive dummyBound objectValue object original original destination minimum signed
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
  exact ⟨entries, scans, slots, rounds, bodyHeap, _, _, events, kernel, memory, exitStep, exitValid.1, exitValid.2,
    nativeSetResizeExitStep_stored_frame object original _ exitStep dummy objectValue destination _ bodyWords separate,
    nativeSetResizeExitStep_storage object original _ exitStep destination _ finalPositive bodyStorage separate, countAfter, keys,
    fun large => nativeSetResizeExitStep_retired object original _ exitStep allocationsValid large positive, scanCount, costs⟩

theorem nativeSetTableMallocStep_storage (malloc : Nat → Option Nat) (slots : Nat)
    {allocations resultAllocations : List NativeWordBuffer} {heap resultHeap : NativeWordHeap} {outcome : Option Nat}
    (step : NativeSetTableMallocStep malloc slots allocations heap outcome resultAllocations resultHeap) (object original count : Nat)
    (storage : NativeSetStorage allocations object original count) : NativeSetStorage resultAllocations object original count :=
  ⟨nativeSetTableMallocStep_owns malloc slots step _ storage.1, nativeSetTableMallocStep_owns malloc slots step _ storage.2.1, storage.2.2⟩

theorem nativeSetTableMallocStep_owner (malloc : Nat → Option Nat) (slots : Nat)
    {allocations resultAllocations : List NativeWordBuffer} {heap resultHeap : NativeWordHeap} {outcome : Option Nat}
    (step : NativeSetTableMallocStep malloc slots allocations heap outcome resultAllocations resultHeap) (owner : NativeWordBuffer) (live : owner ∈ allocations) :
    owner ∈ resultAllocations := by
  cases step with
  | error => exact live
  | success => exact List.mem_cons_of_mem _ live

theorem nativeSetTableMallocStep_separate (malloc : Nat → Option Nat) (slots : Nat)
    {allocations resultAllocations : List NativeWordBuffer} {heap resultHeap : NativeWordHeap} {pointer : Nat}
    (step : NativeSetTableMallocStep malloc slots allocations heap (some pointer) resultAllocations resultHeap)
    (view : NativeWordBuffer) (owned : NativeWordOwns allocations view) : NativeWordBuffersDisjoint (nativeSetTableBuffer pointer slots) view := by
  cases step with
  | success pointer returned allocation =>
    cases allocation with
    | allocate valid separate =>
      obtain ⟨owner, live, subview⟩ := owned
      exact nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) subview (separate owner live)

theorem nativeSetMallocResizeLifetime_exists (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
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
      slots ≤ state.metadata.used * (10 * (13 + (pythonSetAllocationSize minimum).1)) := by
  have afterValid := nativeSetTableMallocStep_valid malloc _ allocationStep allocationsValid heapValid
  exact nativeSetResizeLifetime_exists allocatedAllocations afterValid.1 allocatedHeap afterValid.2 dummy dummyPositive dummyBound objectValue object original pointer minimum signed
    state (nativeSetTableMallocStep_stored_frame malloc _ allocationStep dummy objectValue object original state represented currentStorage)
    (nativeSetTableMallocStep_storage malloc _ allocationStep object original _ currentStorage) allocation countMatch request (fun impossible => large impossible.1)
    (nativeSetTableMallocStep_target malloc _ large allocationStep object currentStorage.1)
    (nativeSetTableMallocStep_separate malloc _ allocationStep _ currentStorage.2.1)
    (fun notSmall => nativeSetTableMallocStep_owner malloc _ allocationStep _ (owner notSmall)) oldSeparate

end LNF.Reducible
