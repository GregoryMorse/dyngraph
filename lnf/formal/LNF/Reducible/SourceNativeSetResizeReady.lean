module

public import LNF.Reducible.SourceNativeSetStoredCall

public section

/-! Native client readiness is derived through allocation and old-table
retirement. Initial scratch/table separation is an ordinary live-range input,
not an assumed final lease. Actual fresh whole owners survive original-pointer
release; embedded current storage needs no independent allocation owner.
Allocator/refcount/GC/byte/runtime implementation remains an explicit boundary. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

@[expose] def NativeSetCallReady (allocations : List NativeWordBuffer) (object table slots scratch : Nat) : Prop :=
  (table ≠ object + 64 → nativeSetTableBuffer table slots ∈ allocations ∧
    NativeWordBuffersDisjoint (nativeSetTableBuffer table slots) (nativeSetObjectBuffer object)) ∧
  NativeWordOwns allocations (nativeSetTableBuffer scratch 8) ∧
  NativeWordBuffersDisjoint (nativeSetObjectBuffer object) (nativeSetTableBuffer scratch 8) ∧
  NativeWordBuffersDisjoint (nativeSetTableBuffer table slots) (nativeSetTableBuffer scratch 8)

theorem nativeSetResizeExitStep_keeps_view (object original slots : Nat)
    {allocations resultAllocations : List NativeWordBuffer} {heap resultHeap : NativeWordHeap}
    (step : NativeSetResizeExitStep object original slots allocations heap resultAllocations resultHeap)
    (view : NativeWordBuffer) (owned : NativeWordOwns allocations view) (positive : 0 < view.words)
    (separate : NativeWordBuffersDisjoint (nativeSetTableBuffer original slots) view) : NativeWordOwns resultAllocations view := by
  cases step with
  | embedded => exact owned
  | malloced external release =>
    cases release
    exact nativeWordRetireAllocations_owns allocations _ view owned positive separate

theorem nativeSetResizeExitStep_keeps_owner (object original slots : Nat)
    {allocations resultAllocations : List NativeWordBuffer} {heap resultHeap : NativeWordHeap}
    (step : NativeSetResizeExitStep object original slots allocations heap resultAllocations resultHeap)
    (owner : NativeWordBuffer) (live : owner ∈ allocations) (positive : 0 < owner.words)
    (separate : NativeWordBuffersDisjoint owner (nativeSetTableBuffer original slots)) : owner ∈ resultAllocations := by
  cases step with
  | embedded => exact live
  | malloced external release =>
    cases release
    apply nativeWordRetireAllocations_owner allocations _ owner live
    intro equal
    have member := nativeWordAddress_member owner 0 positive
    have oldMember : NativeWordMember (nativeSetTableBuffer original slots) (nativeWordAddress owner 0) := by rw [← equal]; exact member
    exact nativeWordBuffersDisjoint_member owner _ separate _ member oldMember

theorem nativeSetTableMallocStep_new_owner (malloc : Nat → Option Nat) (slots : Nat)
    {allocations resultAllocations : List NativeWordBuffer} {heap resultHeap : NativeWordHeap} {pointer : Nat}
    (step : NativeSetTableMallocStep malloc slots allocations heap (some pointer) resultAllocations resultHeap) :
    nativeSetTableBuffer pointer slots ∈ resultAllocations := by
  cases step
  exact List.mem_cons_self

theorem nativeSetResizeClientPath_keeps_view (object original slots minimum : Nat) (malloc : Nat → Option Nat)
    {choice : NativeSetResizeChoice} {allocations resultAllocations : List NativeWordBuffer} {heap resultHeap : NativeWordHeap}
    (path : NativeSetResizeClientPath object original slots minimum malloc choice allocations heap resultAllocations resultHeap)
    (view : NativeWordBuffer) (owned : NativeWordOwns allocations view) (positive : 0 < view.words)
    (separate : NativeWordBuffersDisjoint (nativeSetTableBuffer original slots) view) : NativeWordOwns resultAllocations view := by
  cases path with
  | noop | memoryError => exact owned
  | smallCopy memory exitStep | shrink memory exitStep => exact nativeSetResizeExitStep_keeps_view object original slots exitStep view owned positive separate
  | allocated allocation memory exitStep =>
    exact nativeSetResizeExitStep_keeps_view object original slots exitStep view
      (nativeSetTableMallocStep_owns malloc _ allocation view owned) positive separate

universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
theorem nativeSetResizeDriver_small_ready (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V)
    (object original scratch minimum : Nat) (malloc : Nat → Option Nat) (state : SourceSetStoredState V)
    (allocation : SourceSetArrayAllocationValid 16 state.array) (ready : NativeSetCallReady allocations object original state.array.entries.length scratch)
    (choice : NativeSetResizeChoice) (result : NativeSetResizeDriverResult V)
    (normal : choice ≠ .memoryError) (small : (pythonSetAllocationSize minimum).1 = 8)
    (path : NativeSetResizeClientPath object original state.array.entries.length minimum malloc choice allocations heap result.allocations result.heap)
    (post : NativeSetResizeDriverPost allocations heap dummy objectValue object original minimum malloc state choice result) :
    NativeSetCallReady result.allocations object result.destination result.state.array.entries.length scratch := by
  rcases post with ⟨valid, heapValid, words, storage, countMatch, keys, kernel, normalized, failed, costs⟩
  have finalEmbedded : result.state.array.embedded = true := by
    rw [normalized normal]
    simp [nativeSetResizeBodyState, sourceSetArrayResizeState, small]
  have destination : result.destination = object + 64 := of_decide_eq_true (words.2.2.2.2.2.symm.trans finalEmbedded)
  have length : result.state.array.entries.length = 8 := (sourceSetResizeRun_capacity minimum state.array.embedded nativeSetHashWord64 (kernel normal) allocation.2.1).trans small
  refine ⟨(fun external => False.elim (external destination)),
    nativeSetResizeClientPath_keeps_view object original _ minimum malloc path _ ready.2.1 (by change 0 < 16; decide) ready.2.2.2,
    ready.2.2.1, ?_⟩
  rw [destination, length]
  exact nativeWordSubview_disjoint _ _ _ _ (nativeSetSmall_subview object) (nativeWordSubview_refl _) ready.2.2.1

theorem nativeSetResizeDriver_ready_exists (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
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
      NativeSetCallReady result.allocations object result.destination result.state.array.entries.length scratch := by
  have owner := fun external => (ready.1 external).1
  have oldSeparate := fun external => (ready.1 external).2
  have positive : 0 < state.metadata.capacity := by rw [countMatch]; change 0 < state.array.entries.length; rw [allocation.1]; exact Nat.two_pow_pos _
  have fields := nativeSetResizeChoice_stored heap dummy objectValue object original minimum malloc state represented positive
  by_cases small : (pythonSetAllocationSize minimum).1 = 8
  · obtain ⟨choice, result, selected, path, post⟩ := nativeSetResizeDriver_exists allocations allocationsValid heap heapValid dummy dummyPositive dummyBound
      objectValue object original scratch minimum signed malloc provenance state represented storage allocation countMatch request owner oldSeparate ready.2.1 ready.2.2.1
    have normal : choice ≠ .memoryError := by
      intro error
      rw [error, fields] at selected
      by_cases embedded : original = object + 64 <;> by_cases equal : state.metadata.filled = state.metadata.used <;>
        simp [nativeSetResizeChoiceFields, small, embedded, equal] at selected
    exact ⟨choice, result, selected, path, post, nativeSetResizeDriver_small_ready allocations heap dummy objectValue object original scratch minimum malloc state allocation ready choice result normal small path post⟩
  · cases returned : pythonMemoryNew64 malloc 16 (pythonSetAllocationSize minimum).1 with
    | none =>
      obtain ⟨choice, result, selected, path, post⟩ := nativeSetResizeDriver_exists allocations allocationsValid heap heapValid dummy dummyPositive dummyBound
        objectValue object original scratch minimum signed malloc provenance state represented storage allocation countMatch request owner oldSeparate ready.2.1 ready.2.2.1
      have error : choice = .memoryError := by
        rw [fields] at selected
        simpa [nativeSetResizeChoiceFields, small, returned] using (Option.some.inj selected).symm
      have failure := post.2.2.2.2.2.2.2.2.1 error
      refine ⟨choice, result, selected, path, post, ?_⟩
      rw [failure.2.2.1, failure.2.2.2.2.1, failure.2.2.2.2.2.1]
      exact ready
    | some pointer =>
      have range := provenance _ pointer returned
      have allocated : NativeSetTableMallocStep malloc (pythonSetAllocationSize minimum).1 allocations heap (some pointer)
          (nativeSetTableBuffer pointer (pythonSetAllocationSize minimum).1 :: allocations)
          (nativeWordAllocateHeap heap (nativeSetTableBuffer pointer (pythonSetAllocationSize minimum).1)) :=
        .success allocations heap pointer returned (.allocate allocations heap _ range.1 range.2)
      obtain ⟨entries, scans, slots, rounds, bodyHeap, finalHeap, finalAllocations, events, kernel, memory, exitStep, validAfter, heapAfter,
        finalWords, finalStorage, finalMatch, keys, retired, scanCount, costs⟩ := nativeSetMallocResizeLifetime_exists allocations allocationsValid heap heapValid
          malloc dummy dummyPositive dummyBound objectValue object original minimum pointer signed small allocated state represented storage allocation countMatch request owner oldSeparate
      have length := sourceSetResizeRun_capacity minimum state.array.embedded nativeSetHashWord64 kernel allocation.2.1
      have tablePositive : 0 < (nativeSetTableBuffer pointer (pythonSetAllocationSize minimum).1).words := by
        have bound := (pythonSetAllocationSize_bounds minimum).1
        change 0 < 2 * (pythonSetAllocationSize minimum).1
        omega
      have newOwner := nativeSetResizeExitStep_keeps_owner object original _ exitStep _
        (nativeSetTableMallocStep_new_owner malloc _ allocated) tablePositive (nativeSetTableMallocStep_separate malloc _ allocated _ storage.2.1)
      have scratchAfter := nativeSetResizeExitStep_keeps_view object original _ exitStep _
        (nativeSetTableMallocStep_owns malloc _ allocated _ ready.2.1) (by change 0 < 16; decide) ready.2.2.2
      refine ⟨.allocated pointer, ⟨pointer, nativeSetResizeBodyState minimum state entries, finalAllocations, finalHeap, scans, slots, rounds⟩, ?_, .allocated allocated memory exitStep, ?_, ?_⟩
      · simpa [nativeSetResizeChoiceFields, small, returned] using fields
      · exact ⟨validAfter, heapAfter, finalWords, finalStorage, finalMatch, keys, fun _ => kernel, (fun _ => rfl),
          (fun impossible => by cases impossible), Nat.le_of_eq scanCount, costs⟩
      · change NativeSetCallReady finalAllocations object pointer entries.length scratch
        rw [length]
        exact ⟨(fun _ => ⟨newOwner, nativeSetTableMallocStep_separate malloc _ allocated _ storage.1⟩), scratchAfter, ready.2.2.1,
          nativeSetTableMallocStep_separate malloc _ allocated _ ready.2.1⟩

end LNF.Reducible
