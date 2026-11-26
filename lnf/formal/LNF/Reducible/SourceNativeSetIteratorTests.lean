module

public import LNF.Reducible.SourceNativeSetNextKey

public section

/-! Split the literal key tests from the final returned-key read. Cursor and
len stores occur between these phases in setiter_iternext. The old scan body
supplies the SAME physical key tests and payload; no alternate table is used. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

inductive NativeSetIteratorKeyTests (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy table slots : Nat) :
    Nat → Option Nat → List NativeOwnedMemoryEvent → Nat → Prop where
  | exhausted (position : Nat) : slots ≤ position → NativeSetIteratorKeyTests allocations heap dummy table slots position none [] 0
  | null {position : Nat} {pointer : Option Nat} {events : List NativeOwnedMemoryEvent} {inspected : Nat} :
      NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * position) 0 →
      NativeSetIteratorKeyTests allocations heap dummy table slots (position + 1) pointer events inspected →
      NativeSetIteratorKeyTests allocations heap dummy table slots position pointer (.read (nativeSetTableBuffer table slots) (2 * position) 0 :: events) (inspected + 1)
  | dummy {position : Nat} {pointer : Option Nat} {events : List NativeOwnedMemoryEvent} {inspected : Nat} :
      0 < dummy → NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * position) dummy →
      NativeSetIteratorKeyTests allocations heap dummy table slots (position + 1) pointer events inspected →
      NativeSetIteratorKeyTests allocations heap dummy table slots position pointer
        (.read (nativeSetTableBuffer table slots) (2 * position) dummy :: .read (nativeSetTableBuffer table slots) (2 * position) dummy :: events) (inspected + 1)
  | active (position pointer : Nat) : 0 < pointer → pointer ≠ dummy → NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * position) pointer →
      NativeSetIteratorKeyTests allocations heap dummy table slots position (some pointer)
        [.read (nativeSetTableBuffer table slots) (2 * position) pointer, .read (nativeSetTableBuffer table slots) (2 * position) pointer] 1

theorem nativeSetIteratorKeyTests_of_loop (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat)
    (objectValue : Nat → V) (table slots : Nat) {position : Nat} {key : Option V} {events : List NativeOwnedMemoryEvent} {inspected : Nat}
    (run : NativeSetNextKeyLoop allocations heap dummy objectValue table slots position key events inspected) :
    ∃ pointer tests, NativeSetIteratorKeyTests allocations heap dummy table slots position pointer tests inspected ∧ pointer.map objectValue = key := by
  induction run with
  | exhausted position ending => exact ⟨none, [], .exhausted position ending, rfl⟩
  | null read tail ih =>
    obtain ⟨pointer, tests, scanned, value⟩ := ih
    exact ⟨pointer, _ :: tests, .null read scanned, value⟩
  | dummy positive read tail ih =>
    obtain ⟨pointer, tests, scanned, value⟩ := ih
    exact ⟨pointer, _ :: _ :: tests, .dummy positive read scanned, value⟩
  | active position pointer positive different read => exact ⟨some pointer, _, .active position pointer positive different read, rfl⟩

theorem nativeSetIteratorKeyTests_memory (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy table slots : Nat)
    {position : Nat} {pointer : Option Nat} {events : List NativeOwnedMemoryEvent} {inspected : Nat}
    (run : NativeSetIteratorKeyTests allocations heap dummy table slots position pointer events inspected) :
    NativeOwnedMemoryRun allocations events heap heap := by
  induction run with
  | exhausted => exact .done _
  | null read tail ih => exact .next (.read read) ih
  | dummy positive read tail ih => exact .next (.read read) (.next (.read read) ih)
  | active position pointer positive different read => exact .next (.read read) (.next (.read read) (.done _))

theorem nativeSetIteratorKeyTests_read_count (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy table slots : Nat)
    {position : Nat} {pointer : Option Nat} {events : List NativeOwnedMemoryEvent} {inspected : Nat}
    (run : NativeSetIteratorKeyTests allocations heap dummy table slots position pointer events inspected) : events.length ≤ 2 * inspected := by
  induction run with
  | exhausted | active => simp
  | null read tail ih => simp only [List.length_cons]; omega
  | dummy positive read tail ih => simp only [List.length_cons]; omega

theorem nativeSetIteratorKeyTests_bound (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy table slots : Nat)
    {position : Nat} {pointer : Option Nat} {events : List NativeOwnedMemoryEvent} {inspected : Nat}
    (run : NativeSetIteratorKeyTests allocations heap dummy table slots position pointer events inspected) : position ≤ slots → position + inspected ≤ slots := by
  induction run with
  | exhausted position ending => intro before; omega
  | active position pointer positive different read => intro before; have inside := read.inside; change 2 * position < 2 * slots at inside; omega
  | null read tail ih | dummy positive read tail ih =>
    intro before
    have inside := read.inside
    change 2 * _ < 2 * slots at inside
    have bound := ih (by omega)
    omega

theorem nativeSetIteratorKeyTests_return_read (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy table slots : Nat)
    {position pointer inspected : Nat} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorKeyTests allocations heap dummy table slots position (some pointer) events inspected) :
    ∃ terminal, terminal + 1 = position + inspected ∧ NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * terminal) pointer := by
  generalize answer : some pointer = result at run
  induction run with
  | exhausted => cases answer
  | active position observed positive different read => cases answer; exact ⟨position, rfl, read⟩
  | null read tail ih | dummy positive read tail ih =>
    obtain ⟨terminal, stopped, value⟩ := ih answer
    exact ⟨terminal, by omega, value⟩

end LNF.Reducible
