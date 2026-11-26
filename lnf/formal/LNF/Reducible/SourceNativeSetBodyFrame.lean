module

public import LNF.Reducible.SourceNativeSetFootprint

public section

/-! SAME computed resize body with a derived actual event footprint.
Every arbitrary disjoint client region is framed by executed writes. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeSetResizeBody_footprint_exists (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
    (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap) (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (object original source destination minimum : Nat) (signed : minimum < 2 ^ 63)
    (state : SourceSetStoredState V) (represented : NativeSetStoredWords heap dummy objectValue object original state)
    (currentStorage : NativeSetStorage allocations object original state.array.entries.length) (capacityPositive : 0 < state.array.entries.length)
    (countMatch : SourceSetStoredMatches state) (request : state.metadata.used ≤ minimum)
    (rebuild : ¬ ((pythonSetAllocationSize minimum).1 = 8 ∧ state.array.embedded = true ∧ state.metadata.filled = state.metadata.used))
    (sourceWords : NativeSetTableWords heap dummy objectValue source state.array.entries)
    (sourceOwned : NativeWordOwns allocations (nativeSetTableBuffer source state.array.entries.length))
    (target : NativeSetResizeTarget allocations object destination (pythonSetAllocationSize minimum).1)
    (tableSeparate : NativeWordBuffersDisjoint (nativeSetTableBuffer destination (pythonSetAllocationSize minimum).1) (nativeSetTableBuffer source state.array.entries.length))
    (headerSeparate : NativeWordBuffersDisjoint (nativeSetHeaderBuffer object) (nativeSetTableBuffer source state.array.entries.length)) :
    ∃ entries scans slots rounds finalHeap events,
      SourceSetResizeRun minimum state.array.embedded nativeSetHashWord64 state.array.entries entries scans slots rounds ∧
      NativeSetRehashMemoryRun allocations dummy objectValue source state.array.entries.length destination (sourceSetResizeBits minimum) 0 state.array.entries
        (nativeSetResizeStage heap object destination (pythonSetAllocationSize minimum).1) finalHeap scans slots rounds ∧
      NativeOwnedMemoryRun allocations events heap finalHeap ∧
      NativeMemoryWritesWithin events [nativeSetHeaderBuffer object, nativeSetTableBuffer destination (pythonSetAllocationSize minimum).1] ∧
      NativeSetStoredWords finalHeap dummy objectValue object destination (nativeSetResizeBodyState minimum state entries) ∧
      SourceSetStoredMatches (nativeSetResizeBodyState minimum state entries) ∧
      (sourceSetProbeKeys entries).Perm (sourceSetProbeKeys state.array.entries) ∧
      scans = state.array.entries.length ∧
      rounds ≤ state.metadata.used * (13 + (pythonSetAllocationSize minimum).1) ∧
      slots ≤ state.metadata.used * (10 * (13 + (pythonSetAllocationSize minimum).1)) := by
  obtain ⟨entries, scans, slots, rounds, finalHeap, ignoredEvents, kernel, native, ignoredMemory, words, countMatchAfter, keys, scansExact, costs⟩ :=
    nativeSetResizeBody_exists allocations allocationsValid heap heapValid dummy dummyPositive dummyBound objectValue object original source destination minimum signed
      state represented currentStorage capacityPositive countMatch request rebuild sourceWords sourceOwned target tableSeparate headerSeparate
  obtain ⟨events, memory, footprint⟩ := nativeSetResizeBody_run_footprint allocations heap dummy objectValue object original source destination minimum state represented
    (nativeSetResizeTarget_storage allocations object destination _ target) native
  exact ⟨entries, scans, slots, rounds, finalHeap, events, kernel, native, memory, footprint, words, countMatchAfter, keys, scansExact, costs⟩

theorem nativeSetResizeExitStep_view_frame (object original slots : Nat)
    {allocations resultAllocations : List NativeWordBuffer} {heap resultHeap : NativeWordHeap}
    (step : NativeSetResizeExitStep object original slots allocations heap resultAllocations resultHeap)
    (kept : NativeWordBuffer) (separate : NativeWordBuffersDisjoint (nativeSetTableBuffer original slots) kept)
    (address : Nat) (member : NativeWordMember kept address) : resultHeap address = heap address := by
  cases step with
  | embedded => rfl
  | malloced external release =>
    cases release
    exact nativeWordRetireHeap_frame heap _ kept separate address member

end LNF.Reducible
