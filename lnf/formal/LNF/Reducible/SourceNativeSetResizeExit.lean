module

public import LNF.Reducible.SourceNativeSetMalloc

public section

/-! Literal old-table release decision uses the ORIGINAL captured pointer,
not the new table or stack copy. Embedded old tables are retained; an actual
heap owner is retired only AFTER rebuild. Client-word and current set/storage
frames follow from ordinary live owner/range provenance. This does not prove
installed PyMem/free, allocator metadata, key refcount/GC or machine effects. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

@[expose] def nativeSetResizeExitAllocations (allocations : List NativeWordBuffer) (object original slots : Nat) : List NativeWordBuffer :=
  if original = object + 64 then allocations else nativeWordRetireAllocations allocations (nativeSetTableBuffer original slots)

@[expose] def nativeSetResizeExitHeap (heap : NativeWordHeap) (object original slots : Nat) : NativeWordHeap :=
  if original = object + 64 then heap else nativeWordRetireHeap heap (nativeSetTableBuffer original slots)

inductive NativeSetResizeExitStep (object original slots : Nat) :
    List NativeWordBuffer → NativeWordHeap → List NativeWordBuffer → NativeWordHeap → Prop where
  | embedded (allocations : List NativeWordBuffer) (heap : NativeWordHeap) : original = object + 64 →
      NativeSetResizeExitStep object original slots allocations heap allocations heap
  | malloced {allocations resultAllocations : List NativeWordBuffer} {heap resultHeap : NativeWordHeap} : original ≠ object + 64 →
      NativeWordReleaseStep allocations heap (nativeSetTableBuffer original slots) resultAllocations resultHeap →
      NativeSetResizeExitStep object original slots allocations heap resultAllocations resultHeap

theorem nativeSetResizeExitStep_exists (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object original slots : Nat)
    (owner : original ≠ object + 64 → nativeSetTableBuffer original slots ∈ allocations) :
    NativeSetResizeExitStep object original slots allocations heap (nativeSetResizeExitAllocations allocations object original slots)
      (nativeSetResizeExitHeap heap object original slots) := by
  by_cases embedded : original = object + 64
  · simpa only [nativeSetResizeExitAllocations, nativeSetResizeExitHeap, embedded, ite_true] using NativeSetResizeExitStep.embedded allocations heap embedded
  · simpa only [nativeSetResizeExitAllocations, nativeSetResizeExitHeap, embedded, ite_false] using
      NativeSetResizeExitStep.malloced embedded (NativeWordReleaseStep.release allocations heap _ (owner embedded))

theorem nativeSetResizeExitStep_valid (object original slots : Nat) {allocations resultAllocations : List NativeWordBuffer} {heap resultHeap : NativeWordHeap}
    (step : NativeSetResizeExitStep object original slots allocations heap resultAllocations resultHeap)
    (valid : NativeWordAllocationsValid allocations) (heapValid : NativeWordHeapValid heap) : NativeWordAllocationsValid resultAllocations ∧ NativeWordHeapValid resultHeap := by
  cases step with
  | embedded => exact ⟨valid, heapValid⟩
  | malloced large release => exact nativeWordReleaseStep_valid release valid heapValid

theorem nativeSetResizeExitStep_stored_frame (object original slots : Nat) {allocations resultAllocations : List NativeWordBuffer} {heap resultHeap : NativeWordHeap}
    (step : NativeSetResizeExitStep object original slots allocations heap resultAllocations resultHeap)
    (dummy : Nat) (objectValue : Nat → V) (destination : Nat) (state : SourceSetStoredState V)
    (represented : NativeSetStoredWords heap dummy objectValue object destination state)
    (separate : original ≠ object + 64 → NativeWordBuffersDisjoint (nativeSetTableBuffer original slots) (nativeSetObjectBuffer object) ∧
      NativeWordBuffersDisjoint (nativeSetTableBuffer original slots) (nativeSetTableBuffer destination state.array.entries.length)) :
    NativeSetStoredWords resultHeap dummy objectValue object destination state := by
  cases step with
  | embedded => exact represented
  | malloced large release =>
    cases release
    have ranges := separate large
    have objectFrame : ∀ index, index < 25 → nativeWordRetireHeap heap (nativeSetTableBuffer original slots) (object + 8 * index) = heap (object + 8 * index) := by
      intro index inside
      exact nativeWordRetireHeap_frame heap _ _ ranges.1 _ (nativeWordAddress_member _ index inside)
    exact ⟨(objectFrame 2 (by decide)).trans represented.1, (objectFrame 3 (by decide)).trans represented.2.1,
      (objectFrame 4 (by decide)).trans represented.2.2.1, (objectFrame 5 (by decide)).trans represented.2.2.2.1,
      nativeSetTableWords_frame heap _ dummy objectValue destination state.array.entries represented.2.2.2.2.1 (nativeWordRetireHeap_frame heap _ _ ranges.2),
      represented.2.2.2.2.2⟩

theorem nativeSetResizeExitStep_storage (object original slots : Nat) {allocations resultAllocations : List NativeWordBuffer} {heap resultHeap : NativeWordHeap}
    (step : NativeSetResizeExitStep object original slots allocations heap resultAllocations resultHeap) (destination count : Nat) (positive : 0 < count)
    (storage : NativeSetStorage allocations object destination count)
    (separate : original ≠ object + 64 → NativeWordBuffersDisjoint (nativeSetTableBuffer original slots) (nativeSetObjectBuffer object) ∧
      NativeWordBuffersDisjoint (nativeSetTableBuffer original slots) (nativeSetTableBuffer destination count)) :
    NativeSetStorage resultAllocations object destination count := by
  cases step with
  | embedded => exact storage
  | malloced large release =>
    cases release
    have ranges := separate large
    exact ⟨nativeWordRetireAllocations_owns allocations _ _ storage.1 (by change 0 < 25; decide) ranges.1,
      nativeWordRetireAllocations_owns allocations _ _ storage.2.1 (by change 0 < 2 * count; omega) ranges.2, storage.2.2⟩

theorem nativeSetResizeExitStep_retired (object original slots : Nat) {allocations resultAllocations : List NativeWordBuffer} {heap resultHeap : NativeWordHeap}
    (step : NativeSetResizeExitStep object original slots allocations heap resultAllocations resultHeap) (valid : NativeWordAllocationsValid allocations)
    (large : original ≠ object + 64) (positive : 0 < slots) : ¬ NativeWordOwns resultAllocations (nativeSetTableBuffer original slots) := by
  cases step with
  | embedded _ small => exact False.elim (large small)
  | malloced large release =>
    cases release with
    | release live => exact nativeWordRetireAllocations_not_owns allocations valid _ _ live (nativeWordSubview_refl _) (by change 0 < 2 * slots; omega)

theorem nativeSetReadOldTableMalloced_stored (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (object original : Nat)
    (state : SourceSetStoredState V) (represented : NativeSetStoredWords heap dummy objectValue object original state) :
    nativeSetReadOldTableMalloced heap object = some (decide (original ≠ object + 64)) := by
  unfold nativeSetReadOldTableMalloced
  rw [represented.2.2.2.1]
  rfl

end LNF.Reducible
