module

public import LNF.Reducible.SourceNativeSetResizeLifetime

public section

/-! Literal resize coordinator choice from initialized native fields and
the actual guarded allocator response. Small alias/no-op decisions use the
original table pointer, and capacity is the computed doubling-loop result.
Choice is derived, never supplied as an accepted completed call/output. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

inductive NativeSetResizeChoice where
  | noop
  | smallCopy
  | shrink
  | memoryError
  | allocated (pointer : Nat)

@[expose] def nativeSetResizeChoiceFields (metadata : PythonSetMetadata) (object original minimum : Nat) (malloc : Nat → Option Nat) : NativeSetResizeChoice :=
  if (pythonSetAllocationSize minimum).1 = 8 then
    if original = object + 64 then if metadata.filled = metadata.used then .noop else .smallCopy else .shrink
  else match pythonMemoryNew64 malloc 16 (pythonSetAllocationSize minimum).1 with
    | none => .memoryError
    | some pointer => .allocated pointer

@[expose] def nativeSetResizeChoice (heap : NativeWordHeap) (object minimum : Nat) (malloc : Nat → Option Nat) : Option NativeSetResizeChoice :=
  (nativeSetLoadFields heap object).map fun fields => nativeSetResizeChoiceFields fields.1 object fields.2 minimum malloc

theorem nativeSetResizeChoice_stored (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (object original minimum : Nat)
    (malloc : Nat → Option Nat) (state : SourceSetStoredState V)
    (represented : NativeSetStoredWords heap dummy objectValue object original state) (positive : 0 < state.metadata.capacity) :
    nativeSetResizeChoice heap object minimum malloc = some (nativeSetResizeChoiceFields state.metadata object original minimum malloc) := by
  unfold nativeSetResizeChoice
  rw [nativeSetLoadFields_stored heap dummy objectValue object original state represented positive]
  rfl

theorem nativeSetResizeChoice_returned (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (object original minimum : Nat)
    (malloc : Nat → Option Nat) (state : SourceSetStoredState V)
    (represented : NativeSetStoredWords heap dummy objectValue object original state) (positive : 0 < state.metadata.capacity)
    (choice : NativeSetResizeChoice) (selected : nativeSetResizeChoice heap object minimum malloc = some choice)
    (normal : choice ≠ .memoryError) :
    (pythonSetAllocationSize minimum).1 = 8 ∨ ∃ pointer, pythonMemoryNew64 malloc 16 (pythonSetAllocationSize minimum).1 = some pointer := by
  rw [nativeSetResizeChoice_stored heap dummy objectValue object original minimum malloc state represented positive] at selected
  have chosen := Option.some.inj selected
  by_cases small : (pythonSetAllocationSize minimum).1 = 8
  · exact Or.inl small
  · cases returned : pythonMemoryNew64 malloc 16 (pythonSetAllocationSize minimum).1 with
    | none =>
      have error : choice = .memoryError := by simpa [nativeSetResizeChoiceFields, small, returned] using chosen.symm
      exact False.elim (normal error)
    | some pointer => exact Or.inr ⟨pointer, rfl⟩

end LNF.Reducible
