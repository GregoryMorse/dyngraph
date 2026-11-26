module

public import LNF.PythonLongHashArithmetic
public import LNF.NativeLongValueDecode

public section

/-! Actual long_hash owned size/digit reads, descending accumulator control,
64-bit sign multiplication and sentinel cast. Negative one-digit ternary
retains its second read when the first digit is not one. Read payload costs
exclude local control/arithmetic and installed code/ABI execution costs. -/

set_option autoImplicit false
namespace LNF

inductive NativeLongHashDigitRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (object : Nat) (digits : Nat → Nat) : Nat → Nat → Nat → List NativeByteMemoryEvent → Prop where
  | done (value : Nat) : value < pythonLongHashModulus → NativeLongHashDigitRun allocations heap object digits 0 value value []
  | next (count value : Nat) {result : Nat} {events : List NativeByteMemoryEvent} :
      NativeOwnedByteRead allocations heap (nativeLongDigitAddress object count) 4 (digits count) →
      value < pythonLongHashModulus → digits count < pythonLongBase →
      NativeLongHashDigitRun allocations heap object digits count (pythonLongHashStep value (digits count)) result events →
      NativeLongHashDigitRun allocations heap object digits (count + 1) value result
        (.read (nativeLongDigitAddress object count) 4 (digits count) :: events)

theorem nativeLongHashDigitRun_exists (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (object : Nat) (digits : Nat → Nat) (count value : Nat) (bounded : value < pythonLongHashModulus)
    (reads : ∀ i, i < count → NativeOwnedByteRead allocations heap (nativeLongDigitAddress object i) 4 (digits i))
    (digitBound : ∀ i, i < count → digits i < pythonLongBase) :
    ∃ events, NativeLongHashDigitRun allocations heap object digits count value (pythonLongHashFold digits count value) events := by
  induction count generalizing value with
  | zero => exact ⟨[], .done value bounded⟩
  | succ count ih =>
    have step := pythonLongHashStep_mod value (digits count) bounded (digitBound count (by omega))
    obtain ⟨events, tail⟩ := ih (pythonLongHashStep value (digits count)) step.2.1
      (by intro i inside; exact reads i (by omega)) (by intro i inside; exact digitBound i (by omega))
    exact ⟨_, .next count value (reads count (by omega)) bounded (digitBound count (by omega)) tail⟩

theorem nativeLongHashDigitRun_memory (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (object : Nat) (digits : Nat → Nat) {count value result : Nat} {events : List NativeByteMemoryEvent}
    (run : NativeLongHashDigitRun allocations heap object digits count value result events) :
    NativeOwnedByteRun allocations events heap heap ∧ events.length = count ∧ result = pythonLongHashFold digits count value ∧ result < pythonLongHashModulus := by
  induction run with
  | done value bounded => exact ⟨.done heap, rfl, rfl, bounded⟩
  | next count value read bounded digitBound tail ih =>
    exact ⟨.next (.read read) ih.1, by simp only [List.length_cons, ih.2.1], ih.2.2.1, ih.2.2.2⟩

inductive NativeLongHashBodyRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (object : Nat) : Int → (Nat → Nat) → Int → List NativeByteMemoryEvent → Prop where
  | negativeOne (digits : Nat → Nat) :
      NativeOwnedByteRead allocations heap (object + 16) 8 (nativeSigned64Encode (-1)) →
      NativeOwnedByteRead allocations heap (nativeLongDigitAddress object 0) 4 (digits 0) → digits 0 = 1 →
      NativeLongHashBodyRun allocations heap object (-1) digits (-2)
        [.read (object + 16) 8 (nativeSigned64Encode (-1)), .read (nativeLongDigitAddress object 0) 4 (digits 0)]
  | negativeOther (digits : Nat → Nat) :
      NativeOwnedByteRead allocations heap (object + 16) 8 (nativeSigned64Encode (-1)) →
      NativeOwnedByteRead allocations heap (nativeLongDigitAddress object 0) 4 (digits 0) → digits 0 < pythonLongBase → digits 0 ≠ 1 →
      NativeLongHashBodyRun allocations heap object (-1) digits (-(digits 0 : Int))
        [.read (object + 16) 8 (nativeSigned64Encode (-1)), .read (nativeLongDigitAddress object 0) 4 (digits 0),
          .read (nativeLongDigitAddress object 0) 4 (digits 0)]
  | zero (digits : Nat → Nat) : NativeOwnedByteRead allocations heap (object + 16) 8 (nativeSigned64Encode 0) →
      NativeLongHashBodyRun allocations heap object 0 digits 0 [.read (object + 16) 8 (nativeSigned64Encode 0)]
  | one (digits : Nat → Nat) :
      NativeOwnedByteRead allocations heap (object + 16) 8 (nativeSigned64Encode 1) →
      NativeOwnedByteRead allocations heap (nativeLongDigitAddress object 0) 4 (digits 0) → digits 0 < pythonLongBase →
      NativeLongHashBodyRun allocations heap object 1 digits (digits 0 : Int)
        [.read (object + 16) 8 (nativeSigned64Encode 1), .read (nativeLongDigitAddress object 0) 4 (digits 0)]
  | general (size : Int) (digits : Nat → Nat) {residue : Nat} {events : List NativeByteMemoryEvent} :
      size ≠ -1 → size ≠ 0 → size ≠ 1 → size.natAbs ≤ pythonLongMaximumDigits →
      NativeOwnedByteRead allocations heap (object + 16) 8 (nativeSigned64Encode size) →
      NativeLongHashDigitRun allocations heap object digits size.natAbs 0 residue events →
      NativeLongHashBodyRun allocations heap object size digits (pythonLongHashFinish size residue)
        (.read (object + 16) 8 (nativeSigned64Encode size) :: events)

@[expose] def pythonLongHashReadCount (size : Int) (digits : Nat → Nat) : Nat :=
  if size = -1 then if digits 0 = 1 then 2 else 3 else 1 + size.natAbs

theorem nativeLongHashBodyRun_memory (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (object : Nat) {size result : Int} {digits : Nat → Nat} {events : List NativeByteMemoryEvent}
    (run : NativeLongHashBodyRun allocations heap object size digits result events) :
    NativeOwnedByteRun allocations events heap heap ∧ events.length = pythonLongHashReadCount size digits ∧ events.length ≤ 3 + size.natAbs := by
  cases run with
  | negativeOne digits sizeRead digitRead one =>
    exact ⟨.next (.read sizeRead) (.next (.read digitRead) (.done heap)), by simp [pythonLongHashReadCount, one], by simp⟩
  | negativeOther digits sizeRead digitRead bounded different =>
    exact ⟨.next (.read sizeRead) (.next (.read digitRead) (.next (.read digitRead) (.done heap))), by simp [pythonLongHashReadCount, different], by simp⟩
  | zero digits read => exact ⟨.next (.read read) (.done heap), by simp [pythonLongHashReadCount], by simp⟩
  | one digits sizeRead digitRead bounded => exact ⟨.next (.read sizeRead) (.next (.read digitRead) (.done heap)), by simp [pythonLongHashReadCount], by simp⟩
  | general size digits minus zero one bounded read scan =>
    have memory := nativeLongHashDigitRun_memory allocations heap object digits scan
    exact ⟨.next (.read read) memory.1, by simp only [pythonLongHashReadCount, ite_eq_right minus, List.length_cons, memory.2.1]; omega,
      by simp only [List.length_cons, memory.2.1]; omega⟩

theorem nativeLongHashBodyRun_value (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (object : Nat) (size : Int) (digits : Nat → Nat) (fields : NativeLongFields allocations heap object size digits)
    {result : Int} {events : List NativeByteMemoryEvent} (run : NativeLongHashBodyRun allocations heap object size digits result events) :
    result = pythonLongHash (nativeLongDecodedValue heap object) ∧ NativeSigned64Valid result ∧ result ≠ -1 := by
  rw [nativeLongDecodedValue_fields allocations heap object size digits fields]
  have same : result = pythonLongHash (pythonLongValue size digits) := by
    cases run with
    | negativeOne digits read digitRead one =>
      have small := pythonLongHash_small digits (fields.representation.bounded 0 (by decide))
      simpa only [one, ↓reduceIte] using small.1.symm
    | negativeOther digits read digitRead bounded different =>
      simpa only [ite_eq_right different] using (pythonLongHash_small digits bounded).1.symm
    | zero digits read => simp [pythonLongHash, pythonLongValue, pythonLongMagnitude, pythonLongHashSentinel]
    | one digits read digitRead bounded => exact (pythonLongHash_small digits bounded).2.2.symm
    | general size digits minus zero one bounded read scan =>
      have memory := nativeLongHashDigitRun_memory allocations heap object digits scan
      have fold := pythonLongHashFold_mod digits size.natAbs 0 (by decide) fields.representation.bounded
      rw [memory.2.2.1, fold.1, Nat.zero_mul, Nat.zero_add, pythonLongHashFinish_signed _ _ (Nat.mod_lt _ (by decide)), pythonLongHash_value]
  exact ⟨same, same ▸ (pythonLongHash_signed64 (pythonLongValue size digits)).1, same ▸ (pythonLongHash_signed64 (pythonLongValue size digits)).2⟩

theorem nativeLongHashBodyRun_exists (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (object : Nat) (size : Int) (digits : Nat → Nat) (fields : NativeLongFields allocations heap object size digits) :
    ∃ result events, NativeLongHashBodyRun allocations heap object size digits result events ∧
      result = pythonLongHash (nativeLongDecodedValue heap object) ∧ NativeOwnedByteRun allocations events heap heap ∧
      events.length = pythonLongHashReadCount size digits ∧ events.length ≤ 3 + size.natAbs ∧ NativeSigned64Valid result ∧ result ≠ -1 := by
  have actual : ∃ result events, NativeLongHashBodyRun allocations heap object size digits result events := by
    by_cases minus : size = -1
    · subst size
      by_cases one : digits 0 = 1
      · exact ⟨_, _, .negativeOne digits fields.sizeRead (fields.digitRead 0 (by decide)) one⟩
      · exact ⟨_, _, .negativeOther digits fields.sizeRead (fields.digitRead 0 (by decide)) (fields.representation.bounded 0 (by decide)) one⟩
    · by_cases zero : size = 0
      · subst size; exact ⟨_, _, .zero digits fields.sizeRead⟩
      · by_cases one : size = 1
        · subst size; exact ⟨_, _, .one digits fields.sizeRead (fields.digitRead 0 (by decide)) (fields.representation.bounded 0 (by decide))⟩
        · obtain ⟨events, scan⟩ := nativeLongHashDigitRun_exists allocations heap object digits size.natAbs 0 (by decide) fields.digitRead fields.representation.bounded
          exact ⟨_, _, .general size digits minus zero one fields.sizeBound fields.sizeRead scan⟩
  obtain ⟨result, events, run⟩ := actual
  have memory := nativeLongHashBodyRun_memory allocations heap object run
  have value := nativeLongHashBodyRun_value allocations heap object size digits fields run
  exact ⟨result, events, run, value.1, memory.1, memory.2.1, memory.2.2, value.2⟩

end LNF
