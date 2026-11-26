module

public import LNF.Reducible.SourceNativeSetResizeChoice

public section

/-! One ordinary-input client resize driver covers every literal choice.
Result data/phase traces and native stored/count/ownership matching are all
constructed together, never supplied as a completed output certificate.
Primitive allocator/lifetime, stable values and ABI remain explicit boundaries;
installed library/byte/refcount/GC/machine completion is not asserted. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

structure NativeSetResizeDriverResult (V : Type u) where
  destination : Nat
  state : SourceSetStoredState V
  allocations : List NativeWordBuffer
  heap : NativeWordHeap
  scans : Nat
  slots : Nat
  rounds : Nat

omit [DecidableEq V] in
theorem nativeSetResizeNoop_state (minimum : Nat) (state : SourceSetStoredState V)
    (allocation : SourceSetArrayAllocationValid 16 state.array) (countMatch : SourceSetStoredMatches state)
    (small : state.array.embedded = true) (size : (pythonSetAllocationSize minimum).1 = 8)
    (equal : state.metadata.filled = state.metadata.used) :
    state = nativeSetResizeBodyState minimum state state.array.entries := by
  have length := allocation.2.1 small
  have powers : 2 ^ state.array.tableBits = 2 ^ sourceSetResizeBits minimum :=
    allocation.1.symm.trans (length.trans (size.symm.trans (pythonSetAllocationSize_power minimum)))
  have bits := (Nat.pow_right_inj (by decide : 1 < 2)).mp powers
  have capacity : state.metadata.capacity = 8 := by rw [countMatch]; exact length
  rcases state with ⟨⟨entries, oldBits, embedded⟩, ⟨oldCapacity, used, filled⟩⟩
  simp only at bits capacity equal small
  simp [nativeSetResizeBodyState, sourceSetArrayResizeState, bits, small, capacity, equal, size]

inductive NativeSetResizeClientPath (object original oldSlots minimum : Nat) (malloc : Nat → Option Nat) :
    NativeSetResizeChoice → List NativeWordBuffer → NativeWordHeap → List NativeWordBuffer → NativeWordHeap → Prop where
  | noop {allocations : List NativeWordBuffer} {heap : NativeWordHeap} {events : List NativeOwnedMemoryEvent} :
      NativeOwnedMemoryRun allocations events heap heap → NativeSetResizeClientPath object original oldSlots minimum malloc .noop allocations heap allocations heap
  | memoryError {allocations : List NativeWordBuffer} {heap : NativeWordHeap} :
      NativeSetTableMallocStep malloc (pythonSetAllocationSize minimum).1 allocations heap none allocations heap →
      NativeSetResizeClientPath object original oldSlots minimum malloc .memoryError allocations heap allocations heap
  | smallCopy {allocations resultAllocations : List NativeWordBuffer} {heap bodyHeap resultHeap : NativeWordHeap} {events : List NativeOwnedMemoryEvent} :
      NativeOwnedMemoryRun allocations events heap bodyHeap → NativeSetResizeExitStep object original oldSlots allocations bodyHeap resultAllocations resultHeap →
      NativeSetResizeClientPath object original oldSlots minimum malloc .smallCopy allocations heap resultAllocations resultHeap
  | shrink {allocations resultAllocations : List NativeWordBuffer} {heap bodyHeap resultHeap : NativeWordHeap} {events : List NativeOwnedMemoryEvent} :
      NativeOwnedMemoryRun allocations events heap bodyHeap → NativeSetResizeExitStep object original oldSlots allocations bodyHeap resultAllocations resultHeap →
      NativeSetResizeClientPath object original oldSlots minimum malloc .shrink allocations heap resultAllocations resultHeap
  | allocated {pointer : Nat} {allocations allocatedAllocations resultAllocations : List NativeWordBuffer}
      {heap allocatedHeap bodyHeap resultHeap : NativeWordHeap} {events : List NativeOwnedMemoryEvent} :
      NativeSetTableMallocStep malloc (pythonSetAllocationSize minimum).1 allocations heap (some pointer) allocatedAllocations allocatedHeap →
      NativeOwnedMemoryRun allocatedAllocations events allocatedHeap bodyHeap →
      NativeSetResizeExitStep object original oldSlots allocatedAllocations bodyHeap resultAllocations resultHeap →
      NativeSetResizeClientPath object original oldSlots minimum malloc (.allocated pointer) allocations heap resultAllocations resultHeap

@[expose] def NativeSetResizeDriverPost (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V)
    (object original minimum : Nat) (malloc : Nat → Option Nat) (state : SourceSetStoredState V)
    (choice : NativeSetResizeChoice) (result : NativeSetResizeDriverResult V) : Prop :=
  NativeWordAllocationsValid result.allocations ∧ NativeWordHeapValid result.heap ∧
    NativeSetStoredWords result.heap dummy objectValue object result.destination result.state ∧
    NativeSetStorage result.allocations object result.destination result.state.array.entries.length ∧ SourceSetStoredMatches result.state ∧
    (sourceSetProbeKeys result.state.array.entries).Perm (sourceSetProbeKeys state.array.entries) ∧
    (choice ≠ .memoryError → SourceSetResizeRun minimum state.array.embedded nativeSetHashWord64 state.array.entries result.state.array.entries result.scans result.slots result.rounds) ∧
    (choice ≠ .memoryError → result.state = nativeSetResizeBodyState minimum state result.state.array.entries) ∧
    (choice = .memoryError → (pythonSetAllocationSize minimum).1 ≠ 8 ∧ pythonMemoryNew64 malloc 16 (pythonSetAllocationSize minimum).1 = none ∧
      result.allocations = allocations ∧ result.heap = heap ∧ result.destination = original ∧ result.state = state ∧ result.scans = 0 ∧ result.slots = 0 ∧ result.rounds = 0) ∧
    result.scans ≤ state.array.entries.length ∧ result.rounds ≤ state.metadata.used * (13 + (pythonSetAllocationSize minimum).1) ∧
    result.slots ≤ state.metadata.used * (10 * (13 + (pythonSetAllocationSize minimum).1))

theorem nativeSetResizeDriver_exists (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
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
      NativeSetResizeDriverPost allocations heap dummy objectValue object original minimum malloc state choice result := by
  have positive : 0 < state.metadata.capacity := by rw [countMatch]; change 0 < state.array.entries.length; rw [allocation.1]; exact Nat.two_pow_pos _
  have selected := nativeSetResizeChoice_stored heap dummy objectValue object original minimum malloc state represented positive
  by_cases smallSize : (pythonSetAllocationSize minimum).1 = 8
  · by_cases embedded : original = object + 64
    · subst original
      have small : state.array.embedded = true := by simpa using represented.2.2.2.2.2
      have oldSize := allocation.2.1 small
      by_cases equal : state.metadata.filled = state.metadata.used
      · have noOp := nativeSetResizeNoop_run allocations heap dummy objectValue object minimum state represented storage countMatch smallSize equal
        refine ⟨.noop, ⟨object + 64, state, allocations, heap, 0, 0, 0⟩, ?_, .noop noOp.2.1, ?_⟩
        · simpa [nativeSetResizeChoiceFields, smallSize, equal] using selected
        · exact ⟨allocationsValid, heapValid, represented, storage, countMatch, List.Perm.refl _, fun _ => noOp.1,
            fun _ => nativeSetResizeNoop_state minimum state allocation countMatch small smallSize equal,
            (fun impossible => by cases impossible), Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
      · obtain ⟨flag, entries, scans, slots, rounds, finalHeap, events, kernel, memory, finalWords, finalMatch, keys, scanCount, costs⟩ :=
          nativeSetResizeSmallBody_exists allocations allocationsValid heap heapValid dummy dummyPositive dummyBound objectValue object scratch minimum signed
            state oldSize represented countMatch request smallSize equal storage.1 scratchOwned scratchSeparate
        have length := sourceSetResizeRun_capacity minimum state.array.embedded nativeSetHashWord64 kernel allocation.2.1
        have finalStorage : NativeSetStorage allocations object (object + 64) entries.length := by
          rw [length, smallSize]; exact nativeSetStorage_small allocations object storage.1
        refine ⟨.smallCopy, ⟨object + 64, nativeSetResizeBodyState minimum state entries, allocations, finalHeap, scans, slots, rounds⟩, ?_,
          .smallCopy memory (.embedded allocations finalHeap rfl), ?_⟩
        · simpa [nativeSetResizeChoiceFields, smallSize, equal] using selected
        · refine ⟨allocationsValid, nativeOwnedMemoryRun_heap_valid allocations allocationsValid memory heapValid, finalWords, finalStorage, finalMatch, keys,
            fun _ => kernel, (fun _ => rfl), (fun impossible => by cases impossible), ?_, ?_⟩
          · exact Nat.le_of_eq (scanCount.trans oldSize.symm)
          · simpa only [smallSize, Nat.reduceAdd, Nat.reduceMul] using costs
    · have target : NativeSetResizeTarget allocations object (object + 64) (pythonSetAllocationSize minimum).1 := by rw [smallSize]; exact .small storage.1
      have separate : NativeWordBuffersDisjoint (nativeSetTableBuffer (object + 64) (pythonSetAllocationSize minimum).1)
          (nativeSetTableBuffer original state.array.entries.length) := by
        rw [smallSize]
        exact nativeWordSubview_disjoint _ _ _ _ (nativeSetSmall_subview object) (nativeWordSubview_refl _) (oldSeparate embedded).symm
      have notEmbedded : state.array.embedded ≠ true := by
        rw [represented.2.2.2.2.2]
        simp [embedded]
      obtain ⟨entries, scans, slots, rounds, bodyHeap, finalHeap, finalAllocations, events, kernel, memory, exitStep, validAfter, heapAfter,
        finalWords, finalStorage, finalMatch, keys, retired, scanCount, costs⟩ := nativeSetResizeLifetime_exists allocations allocationsValid heap heapValid dummy
          dummyPositive dummyBound objectValue object original (object + 64) minimum signed state represented storage allocation countMatch request
          (fun impossible => notEmbedded impossible.2.1) target separate owner oldSeparate
      refine ⟨.shrink, ⟨object + 64, nativeSetResizeBodyState minimum state entries, finalAllocations, finalHeap, scans, slots, rounds⟩, ?_, .shrink memory exitStep, ?_⟩
      · simpa [nativeSetResizeChoiceFields, smallSize, embedded] using selected
      · exact ⟨validAfter, heapAfter, finalWords, finalStorage, finalMatch, keys, fun _ => kernel, (fun _ => rfl),
          (fun impossible => by cases impossible), Nat.le_of_eq scanCount, costs⟩
  · cases returned : pythonMemoryNew64 malloc 16 (pythonSetAllocationSize minimum).1 with
    | none =>
      refine ⟨.memoryError, ⟨original, state, allocations, heap, 0, 0, 0⟩, ?_, .memoryError (.error allocations heap returned), ?_⟩
      · simpa [nativeSetResizeChoiceFields, smallSize, returned] using selected
      · exact ⟨allocationsValid, heapValid, represented, storage, countMatch, List.Perm.refl _,
          (fun impossible => False.elim (impossible rfl)), (fun impossible => False.elim (impossible rfl)),
          (fun _ => ⟨smallSize, returned, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩),
          Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    | some pointer =>
      have range := provenance _ pointer returned
      have allocated : NativeSetTableMallocStep malloc (pythonSetAllocationSize minimum).1 allocations heap (some pointer)
          (nativeSetTableBuffer pointer (pythonSetAllocationSize minimum).1 :: allocations)
          (nativeWordAllocateHeap heap (nativeSetTableBuffer pointer (pythonSetAllocationSize minimum).1)) :=
        .success allocations heap pointer returned (.allocate allocations heap _ range.1 range.2)
      obtain ⟨entries, scans, slots, rounds, bodyHeap, finalHeap, finalAllocations, events, kernel, memory, exitStep, validAfter, heapAfter,
        finalWords, finalStorage, finalMatch, keys, retired, scanCount, costs⟩ := nativeSetMallocResizeLifetime_exists allocations allocationsValid heap heapValid
          malloc dummy dummyPositive dummyBound objectValue object original minimum pointer signed smallSize allocated state represented storage allocation countMatch request owner oldSeparate
      refine ⟨.allocated pointer, ⟨pointer, nativeSetResizeBodyState minimum state entries, finalAllocations, finalHeap, scans, slots, rounds⟩, ?_, .allocated allocated memory exitStep, ?_⟩
      · simpa [nativeSetResizeChoiceFields, smallSize, returned] using selected
      · exact ⟨validAfter, heapAfter, finalWords, finalStorage, finalMatch, keys, fun _ => kernel, (fun _ => rfl),
          (fun impossible => by cases impossible), Nat.le_of_eq scanCount, costs⟩

end LNF.Reducible
