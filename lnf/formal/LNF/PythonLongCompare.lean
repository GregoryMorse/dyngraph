module

public import LNF.NativeSetEntryCodec
public import LNF.NativeInt32Counter

public section

/-! CPython 3.9.25, 30-bit digits: literal long_compare arithmetic and
descending first-different-digit scan. The result is the actual signed size
or digit difference, not a normalized sign or RichCompareBool error code.
Normalized ordinary digit representations derive equality of integer values.
Dispatch, Boolean singleton ownership and installed ABI remain separate. -/

set_option autoImplicit false
namespace LNF

@[expose] def pythonLongBase : Nat := 2 ^ 30

@[expose] def pythonLongMagnitude (digits : Nat → Nat) : Nat → Nat
  | 0 => 0
  | count + 1 => digits 0 + pythonLongBase * pythonLongMagnitude (fun i => digits (i + 1)) count

structure PythonLongDigitsValid (size : Int) (digits : Nat → Nat) : Prop where
  bounded : ∀ i, i < size.natAbs → digits i < pythonLongBase
  normalized : 0 < size.natAbs → 0 < digits (size.natAbs - 1)

@[expose] def pythonLongValue (size : Int) (digits : Nat → Nat) : Int :=
  if size < 0 then -(pythonLongMagnitude digits size.natAbs : Int)
  else (pythonLongMagnitude digits size.natAbs : Int)

@[expose] def pythonLongScanDifference (left right : Nat → Nat) : Nat → Int
  | 0 => 0
  | count + 1 => if left count = right count then pythonLongScanDifference left right count
      else (left count : Int) - (right count : Int)

@[expose] def pythonLongCompare (leftSize rightSize : Int) (left right : Nat → Nat) : Int :=
  if leftSize = rightSize then
    if leftSize < 0 then -pythonLongScanDifference left right leftSize.natAbs
    else pythonLongScanDifference left right leftSize.natAbs
  else leftSize - rightSize

theorem pythonLongMagnitude_bound (digits : Nat → Nat) (count : Nat)
    (bounded : ∀ i, i < count → digits i < pythonLongBase) :
    pythonLongMagnitude digits count < pythonLongBase ^ count := by
  induction count generalizing digits with
  | zero => simp [pythonLongMagnitude]
  | succ count ih =>
    have low := bounded 0 (by omega)
    have tail := ih (fun i => digits (i + 1)) (by intro i inside; exact bounded (i + 1) (by omega))
    simp only [pythonLongMagnitude, Nat.pow_succ, pythonLongBase, Nat.reducePow] at low tail ⊢
    omega

theorem pythonLongMagnitude_lower (digits : Nat → Nat) (count : Nat)
    (positive : 0 < count) (normalized : 0 < digits (count - 1)) :
    pythonLongBase ^ (count - 1) ≤ pythonLongMagnitude digits count := by
  induction count generalizing digits with
  | zero => omega
  | succ count ih =>
    cases count with
    | zero => simp only [pythonLongMagnitude, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.add_sub_cancel] at normalized ⊢; omega
    | succ count =>
      have tail := ih (fun i => digits (i + 1)) (by omega) (by simpa using normalized)
      simp only [pythonLongMagnitude, Nat.add_sub_cancel, Nat.pow_succ, pythonLongBase, Nat.reducePow] at tail ⊢
      omega

theorem pythonLongMagnitude_same_count (left right : Nat → Nat) (count : Nat)
    (leftBound : ∀ i, i < count → left i < pythonLongBase)
    (rightBound : ∀ i, i < count → right i < pythonLongBase) :
    pythonLongMagnitude left count = pythonLongMagnitude right count ↔ ∀ i, i < count → left i = right i := by
  induction count generalizing left right with
  | zero => simp [pythonLongMagnitude]
  | succ count ih =>
    have lowLeft := leftBound 0 (by omega)
    have lowRight := rightBound 0 (by omega)
    have tail := ih (fun i => left (i + 1)) (fun i => right (i + 1))
      (by intro i inside; exact leftBound (i + 1) (by omega))
      (by intro i inside; exact rightBound (i + 1) (by omega))
    constructor
    · intro same
      have lowSame : left 0 = right 0 := by
        have remainders := congrArg (fun value => value % pythonLongBase) same
        simpa [pythonLongMagnitude, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt lowLeft, Nat.mod_eq_of_lt lowRight] using remainders
      have tailSame : pythonLongMagnitude (fun i => left (i + 1)) count = pythonLongMagnitude (fun i => right (i + 1)) count := by
        simp only [pythonLongMagnitude, lowSame, pythonLongBase, Nat.reducePow] at same
        omega
      intro i inside
      cases i with
      | zero => exact lowSame
      | succ i => exact tail.mp tailSame i (by omega)
    · intro same
      simp only [pythonLongMagnitude]
      rw [same 0 (by omega), tail.mpr (by intro i inside; exact same (i + 1) (by omega))]

theorem pythonLongMagnitude_count_unique (left right : Nat → Nat) (leftCount rightCount : Nat)
    (leftBound : ∀ i, i < leftCount → left i < pythonLongBase)
    (rightBound : ∀ i, i < rightCount → right i < pythonLongBase)
    (leftTop : 0 < leftCount → 0 < left (leftCount - 1))
    (rightTop : 0 < rightCount → 0 < right (rightCount - 1))
    (same : pythonLongMagnitude left leftCount = pythonLongMagnitude right rightCount) :
    leftCount = rightCount := by
  have leftUpper := pythonLongMagnitude_bound left leftCount leftBound
  have rightUpper := pythonLongMagnitude_bound right rightCount rightBound
  by_cases equal : leftCount = rightCount
  · exact equal
  by_cases less : leftCount < rightCount
  · have lower := pythonLongMagnitude_lower right rightCount (by omega) (rightTop (by omega))
    have powers : pythonLongBase ^ leftCount ≤ pythonLongBase ^ (rightCount - 1) :=
      Nat.pow_le_pow_right (by decide : 0 < pythonLongBase) (by omega)
    omega
  · have lower := pythonLongMagnitude_lower left leftCount (by omega) (leftTop (by omega))
    have powers : pythonLongBase ^ rightCount ≤ pythonLongBase ^ (leftCount - 1) :=
      Nat.pow_le_pow_right (by decide : 0 < pythonLongBase) (by omega)
    omega

theorem pythonLongMagnitude_zero (size : Int) (digits : Nat → Nat) (valid : PythonLongDigitsValid size digits) :
    pythonLongMagnitude digits size.natAbs = 0 ↔ size = 0 := by
  constructor
  · intro zero
    by_cases positive : 0 < size.natAbs
    · have lower := pythonLongMagnitude_lower digits size.natAbs positive (valid.normalized positive)
      have powerPositive : 0 < pythonLongBase ^ (size.natAbs - 1) := Nat.pow_pos (by decide)
      omega
    · have empty : size.natAbs = 0 := by omega
      exact Int.natAbs_eq_zero.mp empty
  · intro zero; subst size; rfl

theorem pythonLongValue_representation (leftSize rightSize : Int) (left right : Nat → Nat)
    (leftValid : PythonLongDigitsValid leftSize left) (rightValid : PythonLongDigitsValid rightSize right) :
    pythonLongValue leftSize left = pythonLongValue rightSize right ↔
      leftSize = rightSize ∧ ∀ i, i < leftSize.natAbs → left i = right i := by
  constructor
  · intro same
    have leftZero := pythonLongMagnitude_zero leftSize left leftValid
    have rightZero := pythonLongMagnitude_zero rightSize right rightValid
    have magnitudeSame : pythonLongMagnitude left leftSize.natAbs = pythonLongMagnitude right rightSize.natAbs := by
      unfold pythonLongValue at same
      split at same <;> split at same <;> omega
    have countSame := pythonLongMagnitude_count_unique left right leftSize.natAbs rightSize.natAbs
      leftValid.bounded rightValid.bounded leftValid.normalized rightValid.normalized magnitudeSame
    have sizeSame : leftSize = rightSize := by
      rcases Int.natAbs_eq_natAbs_iff.mp countSame with equal | opposite
      · exact equal
      · by_cases leftNegative : leftSize < 0 <;> by_cases rightNegative : rightSize < 0
        · omega
        · simp only [pythonLongValue, ite_eq_left leftNegative, ite_eq_right rightNegative] at same
          have zero : pythonLongMagnitude left leftSize.natAbs = 0 := by omega
          have zeroSize := leftZero.mp zero
          omega
        · simp only [pythonLongValue, ite_eq_right leftNegative, ite_eq_left rightNegative] at same
          have zero : pythonLongMagnitude left leftSize.natAbs = 0 := by omega
          have zeroSize := leftZero.mp zero
          omega
        · omega
    refine ⟨sizeSame, ?_⟩
    rw [← sizeSame] at magnitudeSame rightValid
    exact (pythonLongMagnitude_same_count left right leftSize.natAbs leftValid.bounded rightValid.bounded).mp magnitudeSame
  · rintro ⟨sameSize, sameDigits⟩
    subst rightSize
    have magnitudeSame := (pythonLongMagnitude_same_count left right leftSize.natAbs leftValid.bounded rightValid.bounded).mpr sameDigits
    simp only [pythonLongValue, magnitudeSame]

theorem pythonLongScanDifference_zero (left right : Nat → Nat) (count : Nat) :
    pythonLongScanDifference left right count = 0 ↔ ∀ i, i < count → left i = right i := by
  induction count with
  | zero => simp [pythonLongScanDifference]
  | succ count ih =>
    by_cases same : left count = right count
    · simp only [pythonLongScanDifference, ite_eq_left same, ih]
      constructor
      · intro lower i inside; by_cases top : i = count
        · simpa [top] using same
        · exact lower i (by omega)
      · intro all i inside; exact all i (by omega)
    · simp only [pythonLongScanDifference, ite_eq_right same]
      constructor
      · intro difference; have equal : left count = right count := by omega
        exact (same equal).elim
      · intro all; exact (same (all count (by omega))).elim

theorem pythonLongCompare_zero (leftSize rightSize : Int) (left right : Nat → Nat)
    (leftValid : PythonLongDigitsValid leftSize left) (rightValid : PythonLongDigitsValid rightSize right) :
    pythonLongCompare leftSize rightSize left right = 0 ↔ pythonLongValue leftSize left = pythonLongValue rightSize right := by
  rw [pythonLongValue_representation leftSize rightSize left right leftValid rightValid]
  by_cases same : leftSize = rightSize
  · subst rightSize
    simp only [pythonLongCompare, ↓reduceIte, true_and]
    by_cases negative : leftSize < 0 <;> simp [negative, pythonLongScanDifference_zero]
  · simp only [pythonLongCompare, ite_eq_right same]
    constructor
    · intro zero; exact (same (by omega)).elim
    · intro both; exact (same both.1).elim

theorem pythonLongScanDifference_signed32 (left right : Nat → Nat) (count : Nat)
    (leftBound : ∀ i, i < count → left i < pythonLongBase)
    (rightBound : ∀ i, i < count → right i < pythonLongBase) :
    NativeSigned32Valid (pythonLongScanDifference left right count) := by
  induction count with
  | zero => unfold pythonLongScanDifference NativeSigned32Valid; decide
  | succ count ih =>
    have leftDigit := leftBound count (by omega)
    have rightDigit := rightBound count (by omega)
    simp only [pythonLongScanDifference]
    split
    · exact ih (by intro i inside; exact leftBound i (by omega)) (by intro i inside; exact rightBound i (by omega))
    · unfold NativeSigned32Valid
      simp only [pythonLongBase, Nat.reducePow, Int.reducePow] at leftDigit rightDigit ⊢
      omega

@[expose] def pythonLongMaximumDigits : Nat := (2 ^ 63 - 1 - 24) / 4

theorem pythonLongSize_signed64 (size : Int) (bounded : size.natAbs ≤ pythonLongMaximumDigits) : NativeSigned64Valid size := by
  unfold NativeSigned64Valid
  simp only [pythonLongMaximumDigits, Nat.reducePow, Nat.reduceSub, Nat.reduceDiv, Int.reducePow] at bounded ⊢
  rcases Int.natAbs_eq size with positive | negative <;> omega

theorem pythonLongScanIndex_signed64 (count : Nat) (bounded : count ≤ pythonLongMaximumDigits) :
    NativeSigned64Valid (count : Int) ∧ NativeSigned64Valid ((count : Int) - 1) := by
  unfold NativeSigned64Valid
  simp only [pythonLongMaximumDigits, Nat.reducePow, Nat.reduceSub, Nat.reduceDiv, Int.reducePow] at bounded ⊢
  omega

theorem pythonLongCompare_signed64 (leftSize rightSize : Int) (left right : Nat → Nat)
    (leftValid : PythonLongDigitsValid leftSize left) (rightValid : PythonLongDigitsValid rightSize right)
    (leftSizeBound : leftSize.natAbs ≤ pythonLongMaximumDigits)
    (rightSizeBound : rightSize.natAbs ≤ pythonLongMaximumDigits) :
    NativeSigned64Valid (pythonLongCompare leftSize rightSize left right) := by
  unfold pythonLongCompare
  split
  · have digitBound := pythonLongScanDifference_signed32 left right leftSize.natAbs leftValid.bounded
        (by simpa [‹leftSize = rightSize›] using rightValid.bounded)
    unfold NativeSigned32Valid NativeSigned64Valid at *
    split <;> simp only [Int.reducePow] at * <;> omega
  · unfold NativeSigned64Valid
    simp only [pythonLongMaximumDigits, Nat.reducePow, Nat.reduceSub, Nat.reduceDiv, Int.reducePow] at *
    rcases Int.natAbs_eq leftSize with leftPositive | leftNegative <;>
      rcases Int.natAbs_eq rightSize with rightPositive | rightNegative <;> omega

end LNF
