module

public import LNF.Reducible.SourceNativeSetOtherReceiverFrame

public section

/-! Actual selected destination geometry supports shared registry updates.
Current storage is either the SAME original range, the object's smalltable,
or a fresh payload disjoint from EVERY initially owned view. Geometry is
derived with SAME result/path/fields/costs, never a desired output premise. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def NativeSetCurrentTableGeometry (allocations : List NativeWordBuffer) (object original oldSlots : Nat) (result : NativeSetResizeDriverResult V) : Prop :=
  (result.destination = original ∧ result.state.array.entries.length = oldSlots) ∨
    (result.destination = object + 64 ∧ result.state.array.entries.length = 8) ∨
    (∀ view, NativeWordOwns allocations view → NativeWordBuffersDisjoint (nativeSetTableBuffer result.destination result.state.array.entries.length) view)

theorem nativeSetResizeClientPath_allocated_separate (object original oldSlots minimum : Nat) (malloc : Nat → Option Nat)
    {allocations resultAllocations : List NativeWordBuffer} {heap resultHeap : NativeWordHeap} {pointer : Nat}
    (path : NativeSetResizeClientPath object original oldSlots minimum malloc (.allocated pointer) allocations heap resultAllocations resultHeap) :
    ∀ view, NativeWordOwns allocations view → NativeWordBuffersDisjoint (nativeSetTableBuffer pointer (pythonSetAllocationSize minimum).1) view := by
  cases path with
  | allocated allocated memory exitStep => exact fun view owned => nativeSetTableMallocStep_separate malloc _ allocated view owned

omit [DecidableEq V] in
theorem nativeSetResizeDriver_table_geometry (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V)
    (object original minimum : Nat) (malloc : Nat → Option Nat) (state : SourceSetStoredState V)
    (represented : NativeSetStoredWords heap dummy objectValue object original state)
    (allocation : SourceSetArrayAllocationValid 16 state.array) (countMatch : SourceSetStoredMatches state)
    (choice : NativeSetResizeChoice) (result : NativeSetResizeDriverResult V)
    (selected : nativeSetResizeChoice heap object minimum malloc = some choice)
    (path : NativeSetResizeClientPath object original state.array.entries.length minimum malloc choice allocations heap result.allocations result.heap)
    (post : NativeSetResizeDriverPost allocations heap dummy objectValue object original minimum malloc state choice result)
    (destination : result.destination = nativeSetResizeExpectedDestination object original choice) :
    NativeSetCurrentTableGeometry allocations object original state.array.entries.length result := by
  by_cases error : choice = .memoryError
  · have failed := post.2.2.2.2.2.2.2.2.1 error
    exact Or.inl ⟨failed.2.2.2.2.1, by rw [failed.2.2.2.2.2.1]⟩
  · have kernel := post.2.2.2.2.2.2.1 error
    have length := sourceSetResizeRun_capacity minimum state.array.embedded nativeSetHashWord64 kernel allocation.2.1
    by_cases small : (pythonSetAllocationSize minimum).1 = 8
    · have normalized := post.2.2.2.2.2.2.2.1 error
      have embedded : result.state.array.embedded = true := by rw [normalized]; simp [nativeSetResizeBodyState, sourceSetArrayResizeState, small]
      have pointer : result.destination = object + 64 := of_decide_eq_true (post.2.2.1.2.2.2.2.2.symm.trans embedded)
      exact Or.inr (Or.inl ⟨pointer, length.trans small⟩)
    · have positive : 0 < state.metadata.capacity := by rw [countMatch]; change 0 < state.array.entries.length; rw [allocation.1]; exact Nat.two_pow_pos _
      obtain smallSize | ⟨pointer, returned⟩ := nativeSetResizeChoice_returned heap dummy objectValue object original minimum malloc state represented positive choice selected error
      · exact False.elim (small smallSize)
      · have fields := nativeSetResizeChoice_stored heap dummy objectValue object original minimum malloc state represented positive
        rw [fields] at selected
        have chosen : choice = .allocated pointer := by simpa [nativeSetResizeChoiceFields, small, returned] using (Option.some.inj selected).symm
        subst choice
        have pointerMatch : result.destination = pointer := destination
        apply Or.inr; apply Or.inr
        rw [pointerMatch, length]
        exact nativeSetResizeClientPath_allocated_separate object original _ minimum malloc path

theorem nativeSetResizeDriver_geometry_exists (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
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
      NativeSetCurrentTableGeometry allocations object original state.array.entries.length result ∧
      ∀ kept, NativeWordOwns allocations kept → 0 < kept.words → NativeWordBuffersDisjoint (nativeSetObjectBuffer object) kept →
        NativeWordBuffersDisjoint (nativeSetTableBuffer original state.array.entries.length) kept → NativeWordBuffersDisjoint (nativeSetTableBuffer scratch 8) kept →
        NativeWordOwns result.allocations kept ∧ ∀ address, NativeWordMember kept address → result.heap address = heap address := by
  obtain ⟨choice, result, selected, path, post, destination, frames⟩ := nativeSetResizeDriver_frame_exists allocations allocationsValid heap heapValid dummy dummyPositive dummyBound
    objectValue object original scratch minimum signed malloc provenance state represented storage allocation countMatch request
    (fun external => (ready.1 external).1) (fun external => (ready.1 external).2) ready.2.1 ready.2.2.1
  exact ⟨choice, result, selected, path, post,
    nativeSetResizeDriver_destination_ready allocations heap dummy objectValue object original scratch minimum malloc state represented storage allocation countMatch ready choice result selected path post destination,
    nativeSetResizeDriver_table_geometry allocations heap dummy objectValue object original minimum malloc state represented allocation countMatch choice result selected path post destination,
    frames⟩

end LNF.Reducible
