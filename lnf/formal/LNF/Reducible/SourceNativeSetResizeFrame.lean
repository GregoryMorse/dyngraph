module

public import LNF.Reducible.SourceNativeSetSmallBodyFrame

public section

/-! Every actual computed resize choice constructs SAME fields/costs,
its original/new pointer identity, and arbitrary protected client word/lease
frames through exact body footprints and actual allocation/retirement.
This conditional client effect scope excludes refcount/callback/GC/library. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def nativeSetResizeExpectedDestination (object original : Nat) : NativeSetResizeChoice → Nat
  | .allocated pointer => pointer
  | .memoryError => original
  | .noop | .smallCopy | .shrink => object + 64

theorem nativeSetResizeDriver_frame_exists (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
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
      NativeSetResizeClientPath object original state.array.entries.length minimum malloc choice allocations heap result.allocations result.heap ∧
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
        refine ⟨.noop, ⟨object + 64, state, allocations, heap, 0, 0, 0⟩, ?_, .noop noOp.2.1, ?_, rfl, ?_⟩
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
          .smallCopy memory (.embedded allocations finalHeap rfl), ?_, rfl, ?_⟩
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
      refine ⟨.shrink, ⟨object + 64, nativeSetResizeBodyState minimum state entries, finalAllocations, finalHeap, scans, slots, rounds⟩, ?_, .shrink memory exitStep, ?_, rfl, ?_⟩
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
      obtain ⟨entries, scans, slots, rounds, bodyHeap, finalHeap, finalAllocations, events, kernel, memory, exitStep, validAfter, heapAfter,
        finalWords, finalStorage, finalMatch, keys, retired, scanCount, roundsBound, slotsBound, frames⟩ := nativeSetMallocResizeLifetime_frame_exists allocations allocationsValid heap heapValid
          malloc dummy dummyPositive dummyBound objectValue object original minimum pointer signed smallSize allocated state represented storage allocation countMatch request owner oldSeparate
      have costs := And.intro roundsBound slotsBound
      refine ⟨.allocated pointer, ⟨pointer, nativeSetResizeBodyState minimum state entries, finalAllocations, finalHeap, scans, slots, rounds⟩, ?_, .allocated allocated memory exitStep, ?_, rfl, ?_⟩
      · simpa [nativeSetResizeChoiceFields, smallSize, returned] using selected
      · exact ⟨validAfter, heapAfter, finalWords, finalStorage, finalMatch, keys, fun _ => kernel, (fun _ => rfl),
          (fun impossible => by cases impossible), Nat.le_of_eq scanCount, costs⟩

      · intro kept owned positive objectFrame oldFrame scratchFrame
        exact frames kept owned positive
          (nativeWordSubview_disjoint _ _ _ _ (nativeSetHeader_subview object) (nativeWordSubview_refl _) objectFrame) oldFrame

theorem nativeSetResizeClientPath_allocated_ranges (object original oldSlots minimum : Nat) (malloc : Nat → Option Nat)
    {allocations resultAllocations : List NativeWordBuffer} {heap resultHeap : NativeWordHeap} {pointer : Nat}
    (path : NativeSetResizeClientPath object original oldSlots minimum malloc (.allocated pointer) allocations heap resultAllocations resultHeap)
    (storage : NativeSetStorage allocations object original oldSlots) (scratch : Nat) (ready : NativeSetCallReady allocations object original oldSlots scratch) :
    nativeSetTableBuffer pointer (pythonSetAllocationSize minimum).1 ∈ resultAllocations ∧
      NativeWordBuffersDisjoint (nativeSetTableBuffer pointer (pythonSetAllocationSize minimum).1) (nativeSetObjectBuffer object) ∧
      NativeWordOwns resultAllocations (nativeSetTableBuffer scratch 8) ∧
      NativeWordBuffersDisjoint (nativeSetTableBuffer pointer (pythonSetAllocationSize minimum).1) (nativeSetTableBuffer scratch 8) := by
  cases path with
  | allocated allocated memory exitStep =>
    have positive : 0 < (nativeSetTableBuffer pointer (pythonSetAllocationSize minimum).1).words := by
      have bound := (pythonSetAllocationSize_bounds minimum).1
      change 0 < 2 * (pythonSetAllocationSize minimum).1
      omega
    exact ⟨nativeSetResizeExitStep_keeps_owner object original oldSlots exitStep _ (nativeSetTableMallocStep_new_owner malloc _ allocated) positive
        (nativeSetTableMallocStep_separate malloc _ allocated _ storage.2.1),
      nativeSetTableMallocStep_separate malloc _ allocated _ storage.1,
      nativeSetResizeExitStep_keeps_view object original oldSlots exitStep _ (nativeSetTableMallocStep_owns malloc _ allocated _ ready.2.1)
        (by change 0 < 16; decide) ready.2.2.2,
      nativeSetTableMallocStep_separate malloc _ allocated _ ready.2.1⟩

omit [DecidableEq V] in
theorem nativeSetResizeDriver_destination_ready (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V)
    (object original scratch minimum : Nat) (malloc : Nat → Option Nat) (state : SourceSetStoredState V)
    (represented : NativeSetStoredWords heap dummy objectValue object original state)
    (storage : NativeSetStorage allocations object original state.array.entries.length)
    (allocation : SourceSetArrayAllocationValid 16 state.array) (countMatch : SourceSetStoredMatches state)
    (ready : NativeSetCallReady allocations object original state.array.entries.length scratch) (choice : NativeSetResizeChoice) (result : NativeSetResizeDriverResult V)
    (selected : nativeSetResizeChoice heap object minimum malloc = some choice)
    (path : NativeSetResizeClientPath object original state.array.entries.length minimum malloc choice allocations heap result.allocations result.heap)
    (post : NativeSetResizeDriverPost allocations heap dummy objectValue object original minimum malloc state choice result)
    (destination : result.destination = nativeSetResizeExpectedDestination object original choice) :
    NativeSetCallReady result.allocations object result.destination result.state.array.entries.length scratch := by
  by_cases error : choice = .memoryError
  · have failure := post.2.2.2.2.2.2.2.2.1 error
    rw [failure.2.2.1, failure.2.2.2.2.1, failure.2.2.2.2.2.1]
    exact ready
  · by_cases small : (pythonSetAllocationSize minimum).1 = 8
    · exact nativeSetResizeDriver_small_ready allocations heap dummy objectValue object original scratch minimum malloc state allocation ready choice result error small path post
    · have positive : 0 < state.metadata.capacity := by rw [countMatch]; change 0 < state.array.entries.length; rw [allocation.1]; exact Nat.two_pow_pos _
      obtain smallSize | ⟨pointer, returned⟩ := nativeSetResizeChoice_returned heap dummy objectValue object original minimum malloc state represented positive choice selected error
      · exact False.elim (small smallSize)
      · have fields := nativeSetResizeChoice_stored heap dummy objectValue object original minimum malloc state represented positive
        rw [fields] at selected
        have chosen : choice = .allocated pointer := by simpa [nativeSetResizeChoiceFields, small, returned] using (Option.some.inj selected).symm
        subst choice
        have pointerMatch : result.destination = pointer := destination
        have kernel := post.2.2.2.2.2.2.1 error
        have length := sourceSetResizeRun_capacity minimum state.array.embedded nativeSetHashWord64 kernel allocation.2.1
        have ranges := nativeSetResizeClientPath_allocated_ranges object original state.array.entries.length minimum malloc path storage scratch ready
        rw [pointerMatch, length]
        exact ⟨(fun _ => ⟨ranges.1, ranges.2.1⟩), ranges.2.2.1, ready.2.2.1, ranges.2.2.2⟩

theorem nativeSetResizeDriver_ready_frame_exists (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
    (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap) (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (object original scratch minimum : Nat) (signed : minimum < 2 ^ 63) (malloc : Nat → Option Nat)
    (provenance : NativeSetMallocProvenance allocations malloc) (state : SourceSetStoredState V)
    (represented : NativeSetStoredWords heap dummy objectValue object original state)
    (storage : NativeSetStorage allocations object original state.array.entries.length) (allocation : SourceSetArrayAllocationValid 16 state.array)
    (countMatch : SourceSetStoredMatches state) (request : state.metadata.used ≤ minimum)
    (ready : NativeSetCallReady allocations object original state.array.entries.length scratch) :
    ∃ choice result, nativeSetResizeChoice heap object minimum malloc = some choice ∧
      NativeSetResizeClientPath object original state.array.entries.length minimum malloc choice allocations heap result.allocations result.heap ∧
      NativeSetResizeDriverPost allocations heap dummy objectValue object original minimum malloc state choice result ∧
      NativeSetCallReady result.allocations object result.destination result.state.array.entries.length scratch ∧
      ∀ kept, NativeWordOwns allocations kept → 0 < kept.words → NativeWordBuffersDisjoint (nativeSetObjectBuffer object) kept →
        NativeWordBuffersDisjoint (nativeSetTableBuffer original state.array.entries.length) kept → NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) kept →
        NativeWordOwns result.allocations kept ∧ ∀ address, NativeWordMember kept address → result.heap address = heap address := by
  obtain ⟨choice, result, selected, path, post, destination, frames⟩ := nativeSetResizeDriver_frame_exists allocations allocationsValid heap heapValid dummy dummyPositive dummyBound
    objectValue object original scratch minimum signed malloc provenance state represented storage allocation countMatch request
    (fun external => (ready.1 external).1) (fun external => (ready.1 external).2) ready.2.1 ready.2.2.1
  exact ⟨choice, result, selected, path, post,
    nativeSetResizeDriver_destination_ready allocations heap dummy objectValue object original scratch minimum malloc state represented storage allocation countMatch ready choice result selected path post destination,
    frames⟩

end LNF.Reducible
