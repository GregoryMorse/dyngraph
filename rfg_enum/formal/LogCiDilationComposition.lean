module
public import FactorialDilationQuotients

@[expose] public section

/-! Exact composition of the source factorial/dilation kernel used in
Mobius inversion. All integer divisions are proved exact before composing. -/
namespace ReducibleFlow.Formal

theorem native_factorial_dilation_composition (d e m : Nat)
    (dPositive : 0 < d) (ePositive : 0 < e) (mPositive : 0 < m) :
    nativeFactorialDilationFactor ((d * e) * m) d * nativeFactorialDilationFactor (e * m) e =
      nativeFactorialDilationFactor ((d * e) * m) (d * e) := by
  have dePositive := Nat.mul_pos dPositive ePositive
  have emPositive := Nat.mul_pos ePositive mPositive
  have first := native_factorial_dilation_full_scale d (e * m) dPositive emPositive
  simp only [← Nat.mul_assoc] at first
  have second := native_factorial_dilation_full_scale e m ePositive mPositive
  have combined := native_factorial_dilation_full_scale (d * e) m dePositive mPositive
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (factorial_positive m) dePositive)
  calc
    (nativeFactorialDilationFactor ((d * e) * m) d * nativeFactorialDilationFactor (e * m) e) *
        (Factorial m * (d * e)) =
      nativeFactorialDilationFactor ((d * e) * m) d *
        (nativeFactorialDilationFactor (e * m) e * (Factorial m * e)) * d := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ = nativeFactorialDilationFactor ((d * e) * m) d * Factorial (e * m) * d := by rw [second]
    _ = Factorial ((d * e) * m) := first
    _ = nativeFactorialDilationFactor ((d * e) * m) (d * e) * (Factorial m * (d * e)) := combined.symm

theorem native_signed_dilation_composition (a b : Int) (d e m : Nat)
    (dPositive : 0 < d) (ePositive : 0 < e) (mPositive : 0 < m) :
    nativeSignedFactorialDilationFactor a ((d * e) * m) d *
        nativeSignedFactorialDilationFactor b (e * m) e =
      nativeSignedFactorialDilationFactor (a * b) ((d * e) * m) (d * e) := by
  have first := native_signed_factorial_dilation_exact a d (e * m) dPositive (Nat.mul_pos ePositive mPositive)
  simp only [← Nat.mul_assoc] at first
  rw [first, native_signed_factorial_dilation_exact b e m ePositive mPositive,
    native_signed_factorial_dilation_exact (a * b) (d * e) m (Nat.mul_pos dPositive ePositive) mPositive]
  calc
    (a * (nativeFactorialDilationFactor ((d * e) * m) d : Int)) *
        (b * (nativeFactorialDilationFactor (e * m) e : Int)) =
      (a * b) * ((nativeFactorialDilationFactor ((d * e) * m) d : Int) *
        (nativeFactorialDilationFactor (e * m) e : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = (a * b) * (nativeFactorialDilationFactor ((d * e) * m) (d * e) : Int) := by
      rw [← Int.natCast_mul, native_factorial_dilation_composition d e m dPositive ePositive mPositive]

end ReducibleFlow.Formal

