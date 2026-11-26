module
public import NumericCentralizerDilation
public import ExponentialFactorials

@[expose] public section

/-! Exact source factorial/dilation division, including arbitrary signed
multipliers. The positive-order source reads require m>0 and d>0. -/
namespace ReducibleFlow.Formal

theorem factorial_divides_larger (m n : Nat) (within : m ≤ n) : Factorial m ∣ Factorial n := by
  induction n with
  | zero =>
    have zero : m = 0 := by omega
    subst m
    exact Nat.dvd_refl _
  | succ n ih =>
    by_cases diagonal : m = n + 1
    · subst m
      exact Nat.dvd_refl _
    · have smaller : m ≤ n := by omega
      obtain ⟨c, product⟩ := ih smaller
      refine ⟨(n + 1) * c, ?_⟩
      change (n + 1) * Factorial n = Factorial m * ((n + 1) * c)
      rw [product]
      exact Nat.mul_left_comm _ _ _

theorem factorial_dilation_denominator_divides (d m : Nat) (dPositive : 0 < d) (mPositive : 0 < m) :
    Factorial m * d ∣ Factorial (d * m) := by
  by_cases unit : d = 1
  · subst d
    simpa only [Nat.one_mul, Nat.mul_one] using (Nat.dvd_refl (Factorial m))
  · have strict : m < d * m := by
      have larger := Nat.mul_lt_mul_of_pos_right (show 1 < d by omega) mPositive
      simpa only [Nat.one_mul] using larger
    obtain ⟨c, product⟩ := factorial_divides_larger m (d * m - 1) (by omega)
    have expand : Factorial (d * m) = (d * m) * Factorial (d * m - 1) := by
      have succ : d * m = (d * m - 1) + 1 := by omega
      conv => lhs; rw [succ, Factorial]
      rw [← succ]
    refine ⟨m * c, ?_⟩
    rw [expand, product]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

def nativeFactorialDilationFactor (n d : Nat) : Nat := Factorial n / Factorial (n / d) / d

theorem native_factorial_dilation_full_scale (d m : Nat) (dPositive : 0 < d) (mPositive : 0 < m) :
    nativeFactorialDilationFactor (d * m) d * (Factorial m * d) = Factorial (d * m) := by
  unfold nativeFactorialDilationFactor
  rw [Nat.mul_div_cancel_left m dPositive, Nat.div_div_eq_div_mul]
  exact Nat.div_mul_cancel (factorial_dilation_denominator_divides d m dPositive mPositive)

theorem native_factorial_dilation_positive (d m : Nat) (dPositive : 0 < d) (mPositive : 0 < m) :
    0 < nativeFactorialDilationFactor (d * m) d := by
  apply Nat.pos_of_ne_zero
  intro zero
  have full := native_factorial_dilation_full_scale d m dPositive mPositive
  rw [zero, Nat.zero_mul] at full
  exact factorial_nonzero (d * m) full.symm

theorem native_factorial_dilation_ratio (d m : Nat) (dPositive : 0 < d) (mPositive : 0 < m) :
    Factorial (d * m) / Factorial m = nativeFactorialDilationFactor (d * m) d * d := by
  have full := native_factorial_dilation_full_scale d m dPositive mPositive
  rw [← full]
  have arranged : nativeFactorialDilationFactor (d * m) d * (Factorial m * d) =
      Factorial m * (nativeFactorialDilationFactor (d * m) d * d) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [arranged, Nat.mul_div_cancel_left _ (factorial_positive m)]

def nativeSignedFactorialDilationFactor (coefficient : Int) (n d : Nat) : Int :=
  (coefficient * (Factorial n / Factorial (n / d) : Nat)) / (d : Int)

theorem native_signed_factorial_dilation_exact (coefficient : Int) (d m : Nat)
    (dPositive : 0 < d) (mPositive : 0 < m) :
    nativeSignedFactorialDilationFactor coefficient (d * m) d =
      coefficient * (nativeFactorialDilationFactor (d * m) d : Int) := by
  unfold nativeSignedFactorialDilationFactor
  rw [Nat.mul_div_cancel_left m dPositive, native_factorial_dilation_ratio d m dPositive mPositive,
    Int.natCast_mul, ← Int.mul_assoc]
  exact Int.mul_ediv_cancel _ (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt dPositive))

end ReducibleFlow.Formal

