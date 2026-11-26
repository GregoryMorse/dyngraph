module

public import LNF.NativeWordAllocation
public import LNF.Reducible.SourceNativeSetResizeSmallBody

public section

/-! Literal sixteen-byte setentry PyMem_NEW overflow/failure/return boundary.
Only an actual primitive return supplies a fresh live range, never a desired
completed resize/call or frame certificate. The fresh-range interface is an
ordinary allocator contract, not a proof of installed malloc/PyMem internals.
Client field/table frames and new target ownership are derived from ranges. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

@[expose] def NativeSetMallocProvenance (allocations : List NativeWordBuffer) (malloc : Nat → Option Nat) : Prop :=
  ∀ slots pointer, pythonMemoryNew64 malloc 16 slots = some pointer →
    NativeWordBufferValid (nativeSetTableBuffer pointer slots) ∧
    ∀ owner, owner ∈ allocations → NativeWordBuffersDisjoint (nativeSetTableBuffer pointer slots) owner

inductive NativeSetTableMallocStep (malloc : Nat → Option Nat) (slots : Nat) :
    List NativeWordBuffer → NativeWordHeap → Option Nat → List NativeWordBuffer → NativeWordHeap → Prop where
  | error (allocations : List NativeWordBuffer) (heap : NativeWordHeap) : pythonMemoryNew64 malloc 16 slots = none →
      NativeSetTableMallocStep malloc slots allocations heap none allocations heap
  | success (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (pointer : Nat) :
      pythonMemoryNew64 malloc 16 slots = some pointer →
      NativeWordAllocateStep allocations heap (nativeSetTableBuffer pointer slots) (nativeSetTableBuffer pointer slots :: allocations)
        (nativeWordAllocateHeap heap (nativeSetTableBuffer pointer slots)) →
      NativeSetTableMallocStep malloc slots allocations heap (some pointer) (nativeSetTableBuffer pointer slots :: allocations)
        (nativeWordAllocateHeap heap (nativeSetTableBuffer pointer slots))

theorem nativeSetTableMallocStep_exists (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (malloc : Nat → Option Nat)
    (provenance : NativeSetMallocProvenance allocations malloc) (slots : Nat) :
    ∃ outcome resultAllocations resultHeap, NativeSetTableMallocStep malloc slots allocations heap outcome resultAllocations resultHeap := by
  cases returned : pythonMemoryNew64 malloc 16 slots with
  | none => exact ⟨none, allocations, heap, .error allocations heap returned⟩
  | some pointer =>
    have range := provenance slots pointer returned
    exact ⟨some pointer, _, _, .success allocations heap pointer returned (.allocate allocations heap _ range.1 range.2)⟩

theorem nativeSetTableMallocStep_valid (malloc : Nat → Option Nat) (slots : Nat)
    {allocations resultAllocations : List NativeWordBuffer} {heap resultHeap : NativeWordHeap} {outcome : Option Nat}
    (step : NativeSetTableMallocStep malloc slots allocations heap outcome resultAllocations resultHeap)
    (valid : NativeWordAllocationsValid allocations) (heapValid : NativeWordHeapValid heap) :
    NativeWordAllocationsValid resultAllocations ∧ NativeWordHeapValid resultHeap := by
  cases step with
  | error => exact ⟨valid, heapValid⟩
  | success pointer returned allocation => exact nativeWordAllocateStep_valid allocation valid heapValid

theorem nativeSetTableMallocStep_failure (malloc : Nat → Option Nat) (slots : Nat)
    {allocations resultAllocations : List NativeWordBuffer} {heap resultHeap : NativeWordHeap}
    (step : NativeSetTableMallocStep malloc slots allocations heap none resultAllocations resultHeap) :
    resultAllocations = allocations ∧ resultHeap = heap ∧
      (¬ PythonMemoryNewGuard 16 slots ∨ malloc (slots * 16) = none) := by
  cases step with
  | error failed => exact ⟨rfl, rfl, (pythonMemoryNew64_failure malloc 16 slots (by decide)).mp failed⟩

theorem nativeSetTableMallocStep_frame (malloc : Nat → Option Nat) (slots : Nat)
    {allocations resultAllocations : List NativeWordBuffer} {heap resultHeap : NativeWordHeap} {outcome : Option Nat}
    (step : NativeSetTableMallocStep malloc slots allocations heap outcome resultAllocations resultHeap)
    (view : NativeWordBuffer) (owned : NativeWordOwns allocations view) (address : Nat) (member : NativeWordMember view address) : resultHeap address = heap address := by
  cases step with
  | error => rfl
  | success pointer returned allocation =>
    cases allocation with
    | allocate freshValid separate => exact nativeWordAllocateHeap_owned_frame _ _ _ view separate owned address member

theorem nativeSetTableMallocStep_owns (malloc : Nat → Option Nat) (slots : Nat)
    {allocations resultAllocations : List NativeWordBuffer} {heap resultHeap : NativeWordHeap} {outcome : Option Nat}
    (step : NativeSetTableMallocStep malloc slots allocations heap outcome resultAllocations resultHeap)
    (view : NativeWordBuffer) (owned : NativeWordOwns allocations view) : NativeWordOwns resultAllocations view := by
  cases step with
  | error => exact owned
  | success => exact nativeWordOwns_cons _ _ _ owned

theorem nativeSetTableMallocStep_target (malloc : Nat → Option Nat) (slots : Nat) (large : slots ≠ 8)
    {allocations resultAllocations : List NativeWordBuffer} {heap resultHeap : NativeWordHeap} {pointer : Nat}
    (step : NativeSetTableMallocStep malloc slots allocations heap (some pointer) resultAllocations resultHeap)
    (object : Nat) (objectOwned : NativeWordOwns allocations (nativeSetObjectBuffer object)) : NativeSetResizeTarget resultAllocations object pointer slots := by
  cases step with
  | success pointer returned allocation =>
    cases allocation with
    | allocate freshValid separate =>
      obtain ⟨owner, live, subview⟩ := objectOwned
      exact .large pointer slots large (nativeWordOwns_cons _ _ _ ⟨owner, live, subview⟩) (nativeWordOwns_fresh _ _)
        (nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _) subview (separate owner live))

theorem nativeSetTableMallocStep_stored_frame (malloc : Nat → Option Nat) (slots : Nat)
    {allocations resultAllocations : List NativeWordBuffer} {heap resultHeap : NativeWordHeap} {outcome : Option Nat}
    (step : NativeSetTableMallocStep malloc slots allocations heap outcome resultAllocations resultHeap)
    (dummy : Nat) (objectValue : Nat → V) (object table : Nat) (state : SourceSetStoredState V)
    (represented : NativeSetStoredWords heap dummy objectValue object table state)
    (storage : NativeSetStorage allocations object table state.array.entries.length) : NativeSetStoredWords resultHeap dummy objectValue object table state := by
  have objectFrame : ∀ index, index < 25 → resultHeap (object + 8 * index) = heap (object + 8 * index) := by
    intro index inside
    exact nativeSetTableMallocStep_frame malloc slots step _ storage.1 _ (nativeWordAddress_member _ index inside)
  exact ⟨(objectFrame 2 (by decide)).trans represented.1, (objectFrame 3 (by decide)).trans represented.2.1,
    (objectFrame 4 (by decide)).trans represented.2.2.1, (objectFrame 5 (by decide)).trans represented.2.2.2.1,
    nativeSetTableWords_frame heap resultHeap dummy objectValue table state.array.entries represented.2.2.2.2.1
      (nativeSetTableMallocStep_frame malloc slots step _ storage.2.1), represented.2.2.2.2.2⟩

end LNF.Reducible
