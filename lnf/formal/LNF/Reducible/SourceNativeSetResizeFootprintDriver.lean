module

public import LNF.Reducible.SourceNativeSetResizeByteFrames

public section

/-! Every computed resize choice internally constructs a path carrying its
actual phased write footprints. It refines the preserved client path; these
extra facts describe executed destinations, not desired output frames. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive NativeSetResizeFootprintPath (object original oldSlots scratch minimum : Nat) (malloc : Nat → Option Nat) :
    NativeSetResizeChoice → List NativeWordBuffer → NativeWordHeap → List NativeWordBuffer → NativeWordHeap → Prop where
  | noop {allocations : List NativeWordBuffer} {heap : NativeWordHeap} {events : List NativeOwnedMemoryEvent} :
      NativeOwnedMemoryRun allocations events heap heap → NativeMemoryWritesWithin events [] →
      NativeSetResizeFootprintPath object original oldSlots scratch minimum malloc .noop allocations heap allocations heap
  | memoryError {allocations : List NativeWordBuffer} {heap : NativeWordHeap} :
      NativeSetTableMallocStep malloc (pythonSetAllocationSize minimum).1 allocations heap none allocations heap →
      NativeSetResizeFootprintPath object original oldSlots scratch minimum malloc .memoryError allocations heap allocations heap
  | smallCopy {allocations resultAllocations : List NativeWordBuffer} {heap bodyHeap resultHeap : NativeWordHeap} {events : List NativeOwnedMemoryEvent} :
      NativeOwnedMemoryRun allocations events heap bodyHeap →
      NativeMemoryWritesWithin events [nativeSetObjectBuffer object, nativeSetTableBuffer scratch 8] →
      NativeSetResizeExitStep object original oldSlots allocations bodyHeap resultAllocations resultHeap →
      NativeSetResizeFootprintPath object original oldSlots scratch minimum malloc .smallCopy allocations heap resultAllocations resultHeap
  | shrink {allocations resultAllocations : List NativeWordBuffer} {heap bodyHeap resultHeap : NativeWordHeap} {events : List NativeOwnedMemoryEvent} :
      NativeOwnedMemoryRun allocations events heap bodyHeap →
      NativeMemoryWritesWithin events [nativeSetHeaderBuffer object, nativeSetSmallBuffer object] →
      NativeSetResizeExitStep object original oldSlots allocations bodyHeap resultAllocations resultHeap →
      NativeSetResizeFootprintPath object original oldSlots scratch minimum malloc .shrink allocations heap resultAllocations resultHeap
  | allocated {pointer : Nat} {allocations allocatedAllocations resultAllocations : List NativeWordBuffer}
      {heap allocatedHeap bodyHeap resultHeap : NativeWordHeap} {events : List NativeOwnedMemoryEvent} :
      NativeSetTableMallocStep malloc (pythonSetAllocationSize minimum).1 allocations heap (some pointer) allocatedAllocations allocatedHeap →
      NativeOwnedMemoryRun allocatedAllocations events allocatedHeap bodyHeap →
      NativeMemoryWritesWithin events [nativeSetHeaderBuffer object, nativeSetTableBuffer pointer (pythonSetAllocationSize minimum).1] →
      NativeSetResizeExitStep object original oldSlots allocatedAllocations bodyHeap resultAllocations resultHeap →
      NativeSetResizeFootprintPath object original oldSlots scratch minimum malloc (.allocated pointer) allocations heap resultAllocations resultHeap

omit [DecidableEq V] in
theorem nativeSetResizeFootprintPath_project (object original oldSlots scratch minimum : Nat) (malloc : Nat → Option Nat)
    {choice : NativeSetResizeChoice} {allocations afterAllocations : List NativeWordBuffer} {heap after : NativeWordHeap}
    (path : NativeSetResizeFootprintPath object original oldSlots scratch minimum malloc choice allocations heap afterAllocations after) :
    NativeSetResizeClientPath object original oldSlots minimum malloc choice allocations heap afterAllocations after := by
  cases path with
  | noop memory footprint => exact .noop memory
  | memoryError allocation => exact .memoryError allocation
  | smallCopy memory footprint exit => exact .smallCopy memory exit
  | shrink memory footprint exit => exact .shrink memory exit
  | allocated allocation memory footprint exit => exact .allocated allocation memory exit

omit [DecidableEq V] in
theorem nativeSetResizeNoop_footprint (object : Nat) (metadata : PythonSetMetadata) :
    NativeMemoryWritesWithin (nativeSetResizeNoop_events object metadata) [] := by
  intro event present address writes
  simp only [nativeSetResizeNoop_events, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with rfl | rfl | rfl | rfl <;> cases writes

theorem nativeSetMallocResizeLifetime_footprint_exists (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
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
      NativeMemoryWritesWithin events [nativeSetHeaderBuffer object, nativeSetTableBuffer pointer (pythonSetAllocationSize minimum).1] ∧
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
  refine ⟨entries, scans, slots, rounds, bodyHeap, finalHeap, finalAllocations, events, kernel, memory, footprint, exitStep, finalValid, heapAfter,
    words, storageAfter, countMatchAfter, keys, retired, scanCount, roundsBound, slotsBound, ?_⟩
  intro kept owned positive headerSeparate oldFrame
  have after := frames kept (nativeSetTableMallocStep_owns malloc _ allocationStep kept owned) positive headerSeparate
    (nativeSetTableMallocStep_separate malloc _ allocationStep kept owned) oldFrame
  exact ⟨after.1, fun address member => (after.2 address member).trans (nativeSetTableMallocStep_frame malloc _ allocationStep kept owned address member)⟩

theorem nativeSetResizeFootprintDriver_exists (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
    (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap) (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (object original scratch minimum : Nat) (signed : minimum < 2 ^ 63) (malloc : Nat → Option Nat)
    (provenance : NativeSetMallocProvenance allocations malloc) (state : SourceSetStoredState V)
    (represented : NativeSetStoredWords heap dummy objectValue object original state)
    (storage : NativeSetStorage allocations object original state.array.entries.length) (allocation : SourceSetArrayAllocationValid 16 state.array)
    (countMatch : SourceSetStoredMatches state) (request : state.metadata.used ≤ minimum)
    (owner : original ≠ object + 64 → nativeSetTableBuffer original state.array.entries.length ∈ allocations)
    (oldSeparate : original ≠ object + 64 → NativeWordBuffersDisjoint (nativeSetTableBuffer original state.array.entries.length) (nativeSetObjectBuffer object))
    (scratchOwned : NativeWordOwns allocations (nativeSetTableBuffer scratch 8))
    (scratchSeparate : NativeWordBuffersDisjoint (nativeSetObjectBuffer object) (nativeSetTableBuffer scratch 8)) :
    ∃ choice result, nativeSetResizeChoice heap object minimum malloc = some choice ∧
      NativeSetResizeFootprintPath object original state.array.entries.length scratch minimum malloc choice allocations heap result.allocations result.heap ∧
      NativeSetResizeDriverPost allocations heap dummy objectValue object original minimum malloc state choice result ∧
      result.destination = nativeSetResizeExpectedDestination object original choice ∧
      ∀ kept, NativeWordOwns allocations kept → 0 < kept.words → NativeWordBuffersDisjoint (nativeSetObjectBuffer object) kept →
        NativeWordBuffersDisjoint (nativeSetTableBuffer original state.array.entries.length) kept → NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) kept →
        NativeWordOwns result.allocations kept ∧ ∀ address, NativeWordMember kept address → result.heap address = heap address := by
  have positive : 0 < state.metadata.capacity := by rw [countMatch]; change 0 < state.array.entries.length; rw [allocation.1]; exact Nat.two_pow_pos _
  have selected := nativeSetResizeChoice_stored heap dummy objectValue object original minimum malloc state represented positive
  by_cases smallSize : (pythonSetAllocationSize minimum).1 = 8
  · by_cases embedded : original = object + 64
    · subst original
      have small : state.array.embedded = true := by simpa using represented.2.2.2.2.2
      have oldSize := allocation.2.1 small
      by_cases equal : state.metadata.filled = state.metadata.used
      · have noOp := nativeSetResizeNoop_run allocations heap dummy objectValue object minimum state represented storage countMatch smallSize equal
        refine ⟨.noop, ⟨object + 64, state, allocations, heap, 0, 0, 0⟩, ?_, .noop noOp.2.1 (nativeSetResizeNoop_footprint object state.metadata), ?_, rfl, ?_⟩
        · simpa [nativeSetResizeChoiceFields, smallSize, equal] using selected
        · exact ⟨allocationsValid, heapValid, represented, storage, countMatch, List.Perm.refl _, fun _ => noOp.1,
            fun _ => nativeSetResizeNoop_state minimum state allocation countMatch small smallSize equal,
            (fun impossible => by cases impossible), Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
        · intro kept owned positive objectFrame oldFrame scratchFrame
          exact ⟨owned, fun _ _ => rfl⟩
      · obtain ⟨flag, entries, scans, slots, rounds, finalHeap, events, kernel, memory, footprint, finalWords, finalMatch, keys, scanCount, costs⟩ :=
          nativeSetResizeSmallBody_footprint_exists allocations allocationsValid heap heapValid dummy dummyPositive dummyBound objectValue object scratch minimum signed
            state oldSize represented countMatch request smallSize equal storage.1 scratchOwned scratchSeparate
        have length := sourceSetResizeRun_capacity minimum state.array.embedded nativeSetHashWord64 kernel allocation.2.1
        have finalStorage : NativeSetStorage allocations object (object + 64) entries.length := by
          rw [length, smallSize]; exact nativeSetStorage_small allocations object storage.1
        refine ⟨.smallCopy, ⟨object + 64, nativeSetResizeBodyState minimum state entries, allocations, finalHeap, scans, slots, rounds⟩, ?_,
          .smallCopy memory footprint (.embedded allocations finalHeap rfl), ?_, rfl, ?_⟩
        · simpa [nativeSetResizeChoiceFields, smallSize, equal] using selected
        · refine ⟨allocationsValid, nativeOwnedMemoryRun_heap_valid allocations allocationsValid memory heapValid, finalWords, finalStorage, finalMatch, keys,
            fun _ => kernel, (fun _ => rfl), (fun impossible => by cases impossible), ?_, ?_⟩
          · exact Nat.le_of_eq (scanCount.trans oldSize.symm)
          · simpa only [smallSize, Nat.reduceAdd, Nat.reduceMul] using costs
        · intro kept owned positive objectFrame oldFrame scratchFrame
          exact ⟨owned, nativeOwnedMemoryRun_disjoint_frame allocations memory _ footprint kept (fun region present => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at present
            rcases present with objectRegion | scratchRegion
            · subst region; exact objectFrame
            · subst region; exact scratchFrame)⟩
    · have target : NativeSetResizeTarget allocations object (object + 64) (pythonSetAllocationSize minimum).1 := by rw [smallSize]; exact .small storage.1
      have separate : NativeWordBuffersDisjoint (nativeSetTableBuffer (object + 64) (pythonSetAllocationSize minimum).1)
          (nativeSetTableBuffer original state.array.entries.length) := by
        rw [smallSize]
        exact nativeWordSubview_disjoint _ _ _ _ (nativeSetSmall_subview object) (nativeWordSubview_refl _) (oldSeparate embedded).symm
      have notEmbedded : state.array.embedded ≠ true := by
        rw [represented.2.2.2.2.2]
        simp [embedded]
      obtain ⟨entries, scans, slots, rounds, bodyHeap, finalHeap, finalAllocations, events, kernel, memory, footprint, exitStep, validAfter, heapAfter,
        finalWords, finalStorage, finalMatch, keys, retired, scanCount, roundsBound, slotsBound, frames⟩ := nativeSetResizeLifetime_frame_exists allocations allocationsValid heap heapValid dummy
          dummyPositive dummyBound objectValue object original (object + 64) minimum signed state represented storage allocation countMatch request
          (fun impossible => notEmbedded impossible.2.1) target separate owner oldSeparate
      have costs := And.intro roundsBound slotsBound
      refine ⟨.shrink, ⟨object + 64, nativeSetResizeBodyState minimum state entries, finalAllocations, finalHeap, scans, slots, rounds⟩, ?_, .shrink memory (by simpa only [smallSize, nativeSetSmallBuffer] using footprint) exitStep, ?_, rfl, ?_⟩
      · simpa [nativeSetResizeChoiceFields, smallSize, embedded] using selected
      · exact ⟨validAfter, heapAfter, finalWords, finalStorage, finalMatch, keys, fun _ => kernel, (fun _ => rfl),
          (fun impossible => by cases impossible), Nat.le_of_eq scanCount, costs⟩
      · intro kept owned positive objectFrame oldFrame scratchFrame
        apply frames kept owned positive
        · exact nativeWordSubview_disjoint _ _ _ _ (nativeSetHeader_subview object) (nativeWordSubview_refl _) objectFrame
        · rw [smallSize]
          exact nativeWordSubview_disjoint _ _ _ _ (nativeSetSmall_subview object) (nativeWordSubview_refl _) objectFrame
        · exact oldFrame
  · cases returned : pythonMemoryNew64 malloc 16 (pythonSetAllocationSize minimum).1 with
    | none =>
      refine ⟨.memoryError, ⟨original, state, allocations, heap, 0, 0, 0⟩, ?_, .memoryError (.error allocations heap returned), ?_, rfl, ?_⟩
      · simpa [nativeSetResizeChoiceFields, smallSize, returned] using selected
      · exact ⟨allocationsValid, heapValid, represented, storage, countMatch, List.Perm.refl _,
          (fun impossible => False.elim (impossible rfl)), (fun impossible => False.elim (impossible rfl)),
          (fun _ => ⟨smallSize, returned, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩),
          Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
      · intro kept owned positive objectFrame oldFrame scratchFrame
        exact ⟨owned, fun _ _ => rfl⟩
    | some pointer =>
      have range := provenance _ pointer returned
      have allocated : NativeSetTableMallocStep malloc (pythonSetAllocationSize minimum).1 allocations heap (some pointer)
          (nativeSetTableBuffer pointer (pythonSetAllocationSize minimum).1 :: allocations)
          (nativeWordAllocateHeap heap (nativeSetTableBuffer pointer (pythonSetAllocationSize minimum).1)) :=
        .success allocations heap pointer returned (.allocate allocations heap _ range.1 range.2)
      obtain ⟨entries, scans, slots, rounds, bodyHeap, finalHeap, finalAllocations, events, kernel, memory, footprint, exitStep, validAfter, heapAfter,
        finalWords, finalStorage, finalMatch, keys, retired, scanCount, roundsBound, slotsBound, frames⟩ := nativeSetMallocResizeLifetime_footprint_exists allocations allocationsValid heap heapValid
          malloc dummy dummyPositive dummyBound objectValue object original minimum pointer signed smallSize allocated state represented storage allocation countMatch request owner oldSeparate
      have costs := And.intro roundsBound slotsBound
      refine ⟨.allocated pointer, ⟨pointer, nativeSetResizeBodyState minimum state entries, finalAllocations, finalHeap, scans, slots, rounds⟩, ?_, .allocated allocated memory footprint exitStep, ?_, rfl, ?_⟩
      · simpa [nativeSetResizeChoiceFields, smallSize, returned] using selected
      · exact ⟨validAfter, heapAfter, finalWords, finalStorage, finalMatch, keys, fun _ => kernel, (fun _ => rfl),
          (fun impossible => by cases impossible), Nat.le_of_eq scanCount, costs⟩

      · intro kept owned positive objectFrame oldFrame scratchFrame
        exact frames kept owned positive
          (nativeWordSubview_disjoint _ _ _ _ (nativeSetHeader_subview object) (nativeWordSubview_refl _) objectFrame) oldFrame

end LNF.Reducible
