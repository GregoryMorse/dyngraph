module

public import LNF.NativeWordAccess

public section

/-! Literal ordinary (non-debug/non-trace-header) CPython reference-counter
word body. Increment/decrement read the current owned word before storing its
signed-safe result. Zero decrement exposes a deallocator handoff; the type
callback/GC/free is not replaced by a no-op or certified by this primitive. -/

set_option autoImplicit false
namespace LNF

@[expose] def nativeReferenceCountBuffer (object : Nat) : NativeWordBuffer := ⟨object, 1⟩

@[expose] def nativeReferenceCountResult (adding : Bool) (count : Nat) : Nat :=
  if adding then count + 1 else count - 1

inductive NativeReferenceCountRun (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object : Nat) :
    Bool → Nat → NativeWordHeap → Bool → List NativeOwnedMemoryEvent → Prop where
  | incref (count : Nat) : NativeOwnedWordRead allocations heap (nativeReferenceCountBuffer object) 0 count →
      0 < count → count + 1 < 2 ^ 63 →
      NativeReferenceCountRun allocations heap object true count (nativeWordStore heap object (count + 1)) false
        [.read (nativeReferenceCountBuffer object) 0 count, .write (.store (nativeReferenceCountBuffer object) 0 (count + 1))]
  | decref (count : Nat) : NativeOwnedWordRead allocations heap (nativeReferenceCountBuffer object) 0 count →
      0 < count → count < 2 ^ 63 →
      NativeReferenceCountRun allocations heap object false count (nativeWordStore heap object (count - 1)) (decide (count = 1))
        [.read (nativeReferenceCountBuffer object) 0 count, .write (.store (nativeReferenceCountBuffer object) 0 (count - 1))]

theorem nativeReferenceCountRun_exists (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object count : Nat)
    (owned : NativeWordOwns allocations (nativeReferenceCountBuffer object)) (observed : heap object = some count)
    (positive : 0 < count) (bounded : count < 2 ^ 63) (adding : Bool) (incrementBound : adding = true → count + 1 < 2 ^ 63) :
    NativeReferenceCountRun allocations heap object adding count (nativeWordStore heap object (nativeReferenceCountResult adding count))
      (if adding then false else decide (count = 1))
      [.read (nativeReferenceCountBuffer object) 0 count, .write (.store (nativeReferenceCountBuffer object) 0 (nativeReferenceCountResult adding count))] := by
  have read : NativeOwnedWordRead allocations heap (nativeReferenceCountBuffer object) 0 count :=
    ⟨owned, by change 0 < 1; decide, by simpa only [nativeWordAddress, nativeReferenceCountBuffer, Nat.mul_zero, Nat.add_zero] using observed⟩
  cases adding with
  | false => exact .decref count read positive bounded
  | true => exact .incref count read positive (incrementBound rfl)

theorem nativeReferenceCountRun_memory (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object : Nat)
    {adding : Bool} {count : Nat} {after : NativeWordHeap} {deallocate : Bool} {events : List NativeOwnedMemoryEvent}
    (run : NativeReferenceCountRun allocations heap object adding count after deallocate events) :
    NativeOwnedMemoryRun allocations events heap after := by
  cases run with
  | incref count read positive bounded | decref count read positive bounded =>
    exact .next (.read read) (.next (.write (.store heap _ 0 _ read.owned (by change 0 < 1; decide))) (.done _))

theorem nativeReferenceCountRun_result (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object : Nat)
    {adding : Bool} {count : Nat} {after : NativeWordHeap} {deallocate : Bool} {events : List NativeOwnedMemoryEvent}
    (run : NativeReferenceCountRun allocations heap object adding count after deallocate events) :
    after object = some (nativeReferenceCountResult adding count) ∧ nativeReferenceCountResult adding count < 2 ^ 63 ∧
      (deallocate = true ↔ adding = false ∧ count = 1) ∧ events.length = 2 := by
  have wide : (2 ^ 63 : Nat) < 2 ^ 64 := by decide
  cases run with
  | incref count read positive bounded =>
    refine ⟨?_, bounded, by simp, rfl⟩
    change nativeWordStore heap object (count + 1) object = some (count + 1)
    rw [nativeWordStore_self, Nat.mod_eq_of_lt (by omega)]
  | decref count read positive bounded =>
    refine ⟨?_, by change count - 1 < 2 ^ 63; omega, by simp, rfl⟩
    change nativeWordStore heap object (count - 1) object = some (count - 1)
    rw [nativeWordStore_self, Nat.mod_eq_of_lt (by omega)]

theorem nativeReferenceCountRun_zero_handoff (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object : Nat)
    {adding : Bool} {count : Nat} {after : NativeWordHeap} {deallocate : Bool} {events : List NativeOwnedMemoryEvent}
    (run : NativeReferenceCountRun allocations heap object adding count after deallocate events) :
    after object = some 0 ↔ deallocate = true := by
  have result := nativeReferenceCountRun_result allocations heap object run
  rw [result.1, Option.some.injEq, result.2.2.1]
  cases adding with
  | false =>
    change count - 1 = 0 ↔ (false : Bool) = false ∧ count = 1
    simp only [true_and]
    have positive : 0 < count := by cases run with | decref count read positive => exact positive
    omega
  | true =>
    change count + 1 = 0 ↔ (true : Bool) = false ∧ count = 1
    simp

theorem nativeReferenceCountRun_outside (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object : Nat)
    {adding : Bool} {count : Nat} {after : NativeWordHeap} {deallocate : Bool} {events : List NativeOwnedMemoryEvent}
    (run : NativeReferenceCountRun allocations heap object adding count after deallocate events)
    (address : Nat) (different : address ≠ object) : after address = heap address := by
  cases run with
  | incref | decref => exact nativeWordStore_other heap object address _ different

theorem nativeReferenceCountRun_frame (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object : Nat)
    {adding : Bool} {count : Nat} {after : NativeWordHeap} {deallocate : Bool} {events : List NativeOwnedMemoryEvent}
    (run : NativeReferenceCountRun allocations heap object adding count after deallocate events)
    (kept : NativeWordBuffer) (separate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer object) kept)
    (address : Nat) (member : NativeWordMember kept address) : after address = heap address := by
  cases run with
  | incref | decref => exact nativeWordStore_frame heap _ kept separate 0 (by change 0 < 1; decide) _ address member

end LNF
