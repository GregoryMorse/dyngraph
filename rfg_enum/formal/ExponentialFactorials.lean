module
public import ExponentialSubstitutionIdentities
public import PermutationWords

@[expose] public section

namespace ReducibleFlow.Formal

theorem factorial_positive (n : Nat) : 0 < Factorial n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

theorem factorial_nonzero (n : Nat) : Factorial n ≠ 0 := Nat.ne_of_gt (factorial_positive n)

/-- The factorial denominator identity required to interpret the integer
coefficient model as ordinary rational formal power series. -/
theorem binomial_factorial_identity (n k : Nat) (bounded : k ≤ n) :
    Binomial n k * Factorial k * Factorial (n - k) = Factorial n := by
  induction n generalizing k with
  | zero =>
    have zero : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    cases k with
    | zero => simp only [binomial_zero_column, Factorial, Nat.sub_zero, Nat.mul_one, Nat.one_mul]
    | succ k =>
      by_cases diagonal : k = n
      · subst k
        simp only [binomial_diagonal, Nat.sub_self, Factorial, Nat.mul_one, Nat.one_mul]
      · have smaller : k + 1 ≤ n := by omega
        have first := ih k (by omega)
        have second := ih (k + 1) smaller
        have subtract : n - k = (n - (k + 1)) + 1 := by omega
        have firstTerm : Binomial n k * Factorial (k + 1) * Factorial (n - k) =
            (k + 1) * Factorial n := by
          rw [Factorial]
          calc
            Binomial n k * ((k + 1) * Factorial k) * Factorial (n - k) =
                (k + 1) * (Binomial n k * Factorial k * Factorial (n - k)) := by
                  simp only [Nat.mul_assoc, Nat.mul_left_comm]
            _ = (k + 1) * Factorial n := by rw [first]
        have secondTerm : Binomial n (k + 1) * Factorial (k + 1) * Factorial (n - k) =
            (n - k) * Factorial n := by
          have lowerFactor : Factorial (n - k) = (n - k) * Factorial (n - (k + 1)) := by
            calc
              Factorial (n - k) = Factorial (n - (k + 1) + 1) := congrArg Factorial subtract
              _ = (n - (k + 1) + 1) * Factorial (n - (k + 1)) := rfl
              _ = (n - k) * Factorial (n - (k + 1)) := by rw [← subtract]
          rw [lowerFactor]
          calc
            Binomial n (k + 1) * Factorial (k + 1) *
                ((n - k) * Factorial (n - (k + 1))) =
              (n - k) *
                (Binomial n (k + 1) * Factorial (k + 1) * Factorial (n - (k + 1))) := by
                  simp only [Nat.mul_assoc, Nat.mul_left_comm]
            _ = (n - k) * Factorial n := by rw [second]
        rw [Binomial, Nat.add_sub_add_right]
        rw [Nat.add_mul, Nat.add_mul, firstTerm, secondTerm, ← Nat.add_mul]
        have total : k + 1 + (n - k) = n + 1 := by omega
        rw [total]
        rfl

end ReducibleFlow.Formal

