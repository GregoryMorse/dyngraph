module

public import LNF.Reducible.SourceNativeSetResizeExit

public section

/-! Computed embedded/no-dummy immediate return. Actual initialized header
observations derive source no-op guards; no clear/allocation/rehash/release
is inserted. Overflow/malloc failure keeps the SAME entry state and heap.
Interpreter exception/allocator/byte/refcount/vendor realization is separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def nativeSetResizeNoop_events (object : Nat) (metadata : PythonSetMetadata) : List NativeOwnedMemoryEvent :=
  [.read (nativeSetHeaderBuffer object) 4 (metadata.capacity - 1), .read (nativeSetHeaderBuffer object) 5 (object + 64),
    .read (nativeSetHeaderBuffer object) 2 metadata.filled, .read (nativeSetHeaderBuffer object) 3 metadata.used]

theorem nativeSetResizeNoop_run (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V)
    (object minimum : Nat) (state : SourceSetStoredState V)
    (represented : NativeSetStoredWords heap dummy objectValue object (object + 64) state)
    (storage : NativeSetStorage allocations object (object + 64) state.array.entries.length)
    (countMatch : SourceSetStoredMatches state) (size : (pythonSetAllocationSize minimum).1 = 8)
    (noDummies : state.metadata.filled = state.metadata.used) :
    SourceSetResizeRun minimum state.array.embedded nativeSetHashWord64 state.array.entries state.array.entries 0 0 0 ∧
    NativeOwnedMemoryRun allocations (nativeSetResizeNoop_events object state.metadata) heap heap ∧
    nativeSetReadOldTableMalloced heap object = some false := by
  have embedded : state.array.embedded = true := by simpa using represented.2.2.2.2.2
  have equal : (sourceSetProbeMetadata state.array.entries).filled = (sourceSetProbeMetadata state.array.entries).used := by rw [← countMatch]; exact noDummies
  refine ⟨.unchanged size embedded equal, ?_, nativeSetReadOldTableMalloced_small heap dummy objectValue object state represented⟩
  exact .next (.read (nativeSetStoredWords_read_mask allocations heap dummy objectValue object (object + 64) state represented storage))
    (.next (.read (nativeSetStoredWords_read_table allocations heap dummy objectValue object (object + 64) state represented storage))
      (.next (.read (nativeSetStoredWords_read_fill allocations heap dummy objectValue object (object + 64) state represented storage))
        (.next (.read (nativeSetStoredWords_read_used allocations heap dummy objectValue object (object + 64) state represented storage)) (.done heap))))

theorem nativeSetResizeMallocError_stored (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (malloc : Nat → Option Nat)
    (minimum : Nat) (large : (pythonSetAllocationSize minimum).1 ≠ 8)
    (failed : pythonMemoryNew64 malloc 16 (pythonSetAllocationSize minimum).1 = none)
    (dummy : Nat) (objectValue : Nat → V) (object original : Nat) (state : SourceSetStoredState V)
    (represented : NativeSetStoredWords heap dummy objectValue object original state) :
    NativeSetTableMallocStep malloc (pythonSetAllocationSize minimum).1 allocations heap none allocations heap ∧
    NativeSetStoredWords heap dummy objectValue object original state ∧
    (¬ PythonMemoryNewGuard 16 (pythonSetAllocationSize minimum).1 ∨ malloc ((pythonSetAllocationSize minimum).1 * 16) = none) :=
  ⟨.error allocations heap failed, represented, (pythonMemoryNew64_failure malloc 16 _ (by decide)).mp failed⟩

theorem nativeSetResizeMallocError_added_prefix (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (malloc : Nat → Option Nat)
    (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64) (objectValue : Nat → V) (object original : Nat)
    (state : SourceSetStoredState V) (represented : NativeSetStoredWords heap dummy objectValue object original state)
    (storage : NativeSetStorage allocations object original state.array.entries.length) (index : Nat) (inside : index < state.array.entries.length)
    (query : V) (identity : Nat) (hash : Int) (valid : NativeSetEntryValid dummy objectValue (.active query identity hash))
    (filledBound : state.metadata.filled + 1 < 2 ^ 64) (usedBound : state.metadata.used + 1 < 2 ^ 64)
    (failed : pythonMemoryNew64 malloc 16 (pythonSetAllocationSize (sourceSetStoredMinimum state)).1 = none) :
    NativeOwnedMemoryRun allocations (nativeSetAddPrefix_events heap object original state.array.entries.length index identity hash) heap
      (nativeSetAddPrefix heap dummy object original index query identity hash) ∧
    NativeSetTableMallocStep malloc (pythonSetAllocationSize (sourceSetStoredMinimum state)).1 allocations
      (nativeSetAddPrefix heap dummy object original index query identity hash) none allocations (nativeSetAddPrefix heap dummy object original index query identity hash) ∧
    NativeSetStoredWords (nativeSetAddPrefix heap dummy object original index query identity hash) dummy objectValue object original
      (sourceSetStoredAdded state query identity hash index) :=
  ⟨nativeSetAddPrefix_owned allocations heap dummy objectValue object original state represented storage index inside query identity hash,
    .error allocations _ failed,
    nativeSetAddPrefix_stored heap dummy dummyPositive dummyBound objectValue object original state represented storage.2.2 index inside query identity hash valid filledBound usedBound⟩

end LNF.Reducible
