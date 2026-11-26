module

public import LNF.PythonLongCompare

public section

/-! Pinned 64-bit CPython numeric hash arithmetic, with 30-bit digits.
The left shift wraps at 64 bits BEFORE its 61-bit mask. Literal OR rotation
and one conditional subtraction derive modular Horner evaluation. -/

set_option autoImplicit false
namespace LNF

@[expose] def pythonLongHashModulus : Nat := 2 ^ 61 - 1

@[expose] def pythonLongHashRotate (value : Nat) : Nat :=
  (((value <<< 30) % 2 ^ 64) &&& pythonLongHashModulus) ||| (value >>> 31)

@[expose] def pythonLongHashStep (value digit : Nat) : Nat :=
  let sum := pythonLongHashRotate value + digit
  if pythonLongHashModulus ≤ sum then sum - pythonLongHashModulus else sum

theorem pythonLongHashRotate_split (value : Nat) (bounded : value < pythonLongHashModulus) :
    pythonLongHashRotate value = value % 2 ^ 31 * pythonLongBase + value / 2 ^ 31 := by
  have upper : value / 2 ^ 31 < 2 ^ 30 := by
    simp only [pythonLongHashModulus, Nat.reducePow, Nat.reduceSub] at bounded ⊢
    omega
  unfold pythonLongHashRotate pythonLongHashModulus
  rw [Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (by exact ⟨8, by decide⟩ : 2 ^ 61 ∣ 2 ^ 64), Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have low : (value * 2 ^ 30) % 2 ^ 61 = value % 2 ^ 31 * 2 ^ 30 := by
    change (value * 2 ^ 30) % (2 ^ 31 * 2 ^ 30) = _
    exact Nat.mul_mod_mul_right _ _ _
  rw [low]
  unfold pythonLongBase
  rw [Nat.mul_comm (value % 2 ^ 31)]
  exact (Nat.two_pow_add_eq_or_of_lt upper (value % 2 ^ 31)).symm

theorem pythonLongHashRotate_bound (value : Nat) (bounded : value < pythonLongHashModulus) :
    pythonLongHashRotate value < pythonLongHashModulus := by
  rw [pythonLongHashRotate_split value bounded]
  have low := Nat.mod_lt value (by decide : 0 < 2 ^ 31)
  have decomposition := Nat.mod_add_div value (2 ^ 31)
  simp only [pythonLongHashModulus, pythonLongBase, Nat.reducePow, Nat.reduceSub] at bounded low decomposition ⊢
  omega

theorem pythonLongHashRotate_mod (value : Nat) (bounded : value < pythonLongHashModulus) :
    pythonLongHashRotate value = (value * pythonLongBase) % pythonLongHashModulus := by
  have split := pythonLongHashRotate_split value bounded
  have rotationBound := pythonLongHashRotate_bound value bounded
  have decomposition := Nat.mod_add_div value (2 ^ 31)
  have equation : value * pythonLongBase = pythonLongHashRotate value + pythonLongHashModulus * (value / 2 ^ 31) := by
    simp only [pythonLongHashModulus, pythonLongBase, Nat.reducePow, Nat.reduceSub] at split decomposition ⊢
    omega
  rw [equation, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt rotationBound]

theorem pythonLongHashStep_mod (value digit : Nat) (bounded : value < pythonLongHashModulus)
    (digitBound : digit < pythonLongBase) :
    pythonLongHashStep value digit = (value * pythonLongBase + digit) % pythonLongHashModulus ∧
      pythonLongHashStep value digit < pythonLongHashModulus ∧ pythonLongHashRotate value + digit < 2 ^ 64 := by
  have rotationBound := pythonLongHashRotate_bound value bounded
  have rotation := pythonLongHashRotate_mod value bounded
  have sumBound : pythonLongHashRotate value + digit < 2 * pythonLongHashModulus := by
    simp only [pythonLongHashModulus, pythonLongBase, Nat.reducePow, Nat.reduceSub] at rotationBound digitBound ⊢
    omega
  have wordBound : pythonLongHashRotate value + digit < 2 ^ 64 := by
    simp only [pythonLongHashModulus, pythonLongBase, Nat.reducePow, Nat.reduceSub] at rotationBound digitBound ⊢
    omega
  have modulo : (value * pythonLongBase + digit) % pythonLongHashModulus =
      (pythonLongHashRotate value + digit) % pythonLongHashModulus := by
    calc
      (value * pythonLongBase + digit) % pythonLongHashModulus =
          (pythonLongHashRotate value + digit % pythonLongHashModulus) % pythonLongHashModulus := by rw [Nat.add_mod, ← rotation]
      _ = (pythonLongHashRotate value + digit) % pythonLongHashModulus := by
        symm
        rw [Nat.add_mod, Nat.mod_eq_of_lt rotationBound]
  refine ⟨?_, ?_, wordBound⟩
  · rw [modulo]
    dsimp only [pythonLongHashStep]
    split
    · rw [Nat.mod_eq_sub_mod (by assumption), Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  · dsimp only [pythonLongHashStep]
    split <;> omega

theorem pythonLongMagnitude_top (digits : Nat → Nat) (count : Nat) :
    pythonLongMagnitude digits (count + 1) = pythonLongMagnitude digits count + pythonLongBase ^ count * digits count := by
  induction count generalizing digits with
  | zero => simp [pythonLongMagnitude]
  | succ count ih =>
    change digits 0 + pythonLongBase * pythonLongMagnitude (fun i => digits (i + 1)) (count + 1) =
      (digits 0 + pythonLongBase * pythonLongMagnitude (fun i => digits (i + 1)) count) + pythonLongBase ^ (count + 1) * digits (count + 1)
    rw [ih, Nat.pow_succ, Nat.mul_add]
    ac_rfl

@[expose] def pythonLongHashFold (digits : Nat → Nat) : Nat → Nat → Nat
  | 0, value => value
  | count + 1, value => pythonLongHashFold digits count (pythonLongHashStep value (digits count))

theorem pythonLongHashFold_mod (digits : Nat → Nat) (count value : Nat)
    (bounded : value < pythonLongHashModulus) (digitBound : ∀ i, i < count → digits i < pythonLongBase) :
    pythonLongHashFold digits count value = (value * pythonLongBase ^ count + pythonLongMagnitude digits count) % pythonLongHashModulus ∧
      pythonLongHashFold digits count value < pythonLongHashModulus := by
  induction count generalizing value with
  | zero => simpa [pythonLongHashFold, pythonLongMagnitude, Nat.mod_eq_of_lt bounded] using bounded
  | succ count ih =>
    have step := pythonLongHashStep_mod value (digits count) bounded (digitBound count (by omega))
    have tail := ih (pythonLongHashStep value (digits count)) step.2.1 (by intro i inside; exact digitBound i (by omega))
    refine ⟨?_, tail.2⟩
    simp only [pythonLongHashFold]
    rw [tail.1, step.1, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
    congr 1
    rw [Nat.add_mul, Nat.pow_succ, pythonLongMagnitude_top]
    ac_rfl

@[expose] def pythonLongHashSentinel (value : Int) : Int := if value = -1 then -2 else value

@[expose] def pythonLongHash (value : Int) : Int :=
  pythonLongHashSentinel (if value < 0 then -((value.natAbs % pythonLongHashModulus : Nat) : Int)
    else ((value.natAbs % pythonLongHashModulus : Nat) : Int))

theorem pythonLongHash_signed64 (value : Int) : NativeSigned64Valid (pythonLongHash value) ∧ pythonLongHash value ≠ -1 := by
  have residue := Nat.mod_lt value.natAbs (by decide : 0 < pythonLongHashModulus)
  unfold pythonLongHash pythonLongHashSentinel NativeSigned64Valid
  simp only [pythonLongHashModulus, Nat.reducePow, Nat.reduceSub, Int.reducePow] at residue ⊢
  split <;> split <;> omega

theorem pythonLongHash_value (size : Int) (digits : Nat → Nat) :
    pythonLongHash (pythonLongValue size digits) =
      pythonLongHashSentinel (if size < 0 then -((pythonLongMagnitude digits size.natAbs % pythonLongHashModulus : Nat) : Int)
        else ((pythonLongMagnitude digits size.natAbs % pythonLongHashModulus : Nat) : Int)) := by
  unfold pythonLongValue pythonLongHash
  split
  · rename_i negative
    by_cases zero : pythonLongMagnitude digits size.natAbs = 0
    · simp [zero]
    · simp only [Int.natAbs_neg, Int.natAbs_natCast]
      rw [ite_eq_left (by omega)]
  · rename_i nonnegative
    simp only [Int.natAbs_natCast]
    rw [ite_eq_right (by omega)]

@[expose] def pythonLongHashSignWord (size : Int) (residue : Nat) : Nat :=
  (residue * (if size < 0 then 2 ^ 64 - 1 else 1)) % 2 ^ 64

@[expose] def pythonLongHashFinish (size : Int) (residue : Nat) : Int :=
  let word := pythonLongHashSignWord size residue
  nativeSigned64Decode (if word = 2 ^ 64 - 1 then 2 ^ 64 - 2 else word)

theorem pythonLongHashSignWord_encode (size : Int) (residue : Nat) (bounded : residue < pythonLongHashModulus) :
    pythonLongHashSignWord size residue = nativeSigned64Encode (if size < 0 then -(residue : Int) else (residue : Int)) := by
  have wordBound : residue < 2 ^ 63 := by
    simp only [pythonLongHashModulus, Nat.reducePow, Nat.reduceSub] at bounded ⊢
    omega
  by_cases negative : size < 0
  · dsimp only [pythonLongHashSignWord]
    rw [ite_eq_left negative, ite_eq_left negative]
    by_cases zero : residue = 0
    · subst residue; simp [nativeSigned64Encode]
    · have decomposition : residue * (2 ^ 64 - 1) = (2 ^ 64 - residue) + 2 ^ 64 * (residue - 1) := by
        simp only [Nat.reducePow, Nat.reduceSub] at wordBound ⊢
        omega
      rw [decomposition, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by simp only [Nat.reducePow] at wordBound ⊢; omega)]
      unfold nativeSigned64Encode
      rw [ite_eq_left (by omega)]
      simp only [Int.reducePow, Nat.reducePow]
      omega
  · dsimp only [pythonLongHashSignWord]
    rw [ite_eq_right negative, ite_eq_right negative, Nat.mul_one, Nat.mod_eq_of_lt (by simp only [Nat.reducePow] at wordBound ⊢; omega)]
    unfold nativeSigned64Encode
    rw [ite_eq_right (by omega)]
    rfl

theorem pythonLongHashFinish_signed (size : Int) (residue : Nat) (bounded : residue < pythonLongHashModulus) :
    pythonLongHashFinish size residue = pythonLongHashSentinel (if size < 0 then -(residue : Int) else (residue : Int)) := by
  let signed : Int := if size < 0 then -(residue : Int) else (residue : Int)
  have signedValid : NativeSigned64Valid signed := by
    dsimp only [signed]
    unfold NativeSigned64Valid
    simp only [pythonLongHashModulus, Nat.reducePow, Nat.reduceSub, Int.reducePow] at bounded ⊢
    split <;> omega
  dsimp only [pythonLongHashFinish]
  rw [pythonLongHashSignWord_encode size residue bounded]
  change nativeSigned64Decode (if nativeSigned64Encode signed = 2 ^ 64 - 1 then 2 ^ 64 - 2 else nativeSigned64Encode signed) = pythonLongHashSentinel signed
  by_cases sentinel : signed = -1
  · rw [sentinel, nativeSigned64Encode_minus_one]
    decide
  · have notSentinel : nativeSigned64Encode signed ≠ 2 ^ 64 - 1 := by
      intro same
      have decoded := nativeSigned64Decode_encode signed signedValid
      rw [same] at decoded
      exact sentinel (decoded.symm.trans (by decide))
    rw [ite_eq_right notSentinel, nativeSigned64Decode_encode signed signedValid]
    exact (ite_eq_right sentinel).symm

theorem pythonLongHash_small (digits : Nat → Nat) (bounded : digits 0 < pythonLongBase) :
    pythonLongHash (pythonLongValue (-1) digits) = (if digits 0 = 1 then -2 else -(digits 0 : Int)) ∧
      pythonLongHash (pythonLongValue 0 digits) = 0 ∧ pythonLongHash (pythonLongValue 1 digits) = (digits 0 : Int) := by
  have modulusBound : digits 0 < pythonLongHashModulus := by
    simp only [pythonLongHashModulus, pythonLongBase, Nat.reducePow, Nat.reduceSub] at bounded ⊢
    omega
  rw [pythonLongHash_value, pythonLongHash_value, pythonLongHash_value]
  simp only [pythonLongMagnitude, Int.natAbs_neg, Int.natAbs_one, Int.natAbs_zero, Nat.mul_zero, Nat.add_zero,
    Nat.zero_mod, Nat.mod_eq_of_lt modulusBound, Int.reduceLT, ↓reduceIte, pythonLongHashSentinel]
  by_cases one : digits 0 = 1 <;> simp only [one, ↓reduceIte] <;> split <;> omega

theorem pythonLongHashDigit_signed32 (digit : Nat) (bounded : digit < pythonLongBase) :
    NativeSigned32Valid (digit : Int) ∧ NativeSigned32Valid (-(digit : Int)) := by
  unfold NativeSigned32Valid
  simp only [pythonLongBase, Nat.reducePow, Int.reducePow] at bounded ⊢
  omega

theorem pythonLongHashLoop_signed64 (size : Int) (count : Nat) (bounded : size.natAbs ≤ pythonLongMaximumDigits)
    (inside : count ≤ size.natAbs) :
    NativeSigned64Valid size ∧ NativeSigned64Valid (-size) ∧
      NativeSigned64Valid (count : Int) ∧ NativeSigned64Valid ((count : Int) - 1) := by
  exact ⟨pythonLongSize_signed64 size bounded,
    pythonLongSize_signed64 (-size) (by simpa only [Int.natAbs_neg] using bounded),
    pythonLongScanIndex_signed64 count (Nat.le_trans inside bounded)⟩

end LNF
