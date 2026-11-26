module
public import MobiusCompletePrimeModels

@[expose] public section

/-! The genuine prime toggle on ALL positive divisors, with the actual
computed Mobius sign reversal. Squareful divisors stay fixed at zero. -/
namespace ReducibleFlow.Formal

theorem mobius_squarefree_divisor (n d : Nat) (free : MobiusSquarefree n) (divides : d ∣ n) :
    MobiusSquarefree d := fun p prime square => free p prime (Nat.dvd_trans square divides)

theorem mobius_actual_source_new_prime (p d : Nat) (prime : MobiusPrime p) (positive : 0 < d)
    (free : MobiusSquarefree d) (absent : ¬p ∣ d) :
    MobiusSquarefree (p * d) ∧ mobiusSource (p * d) = -mobiusSource d := by
  obtain ⟨factors, product, unique, allPrime, value⟩ := mobius_actual_source_squarefree_factor_parity d positive free
  have notMember : p ∉ factors := by
    intro member
    have divides := mobius_factor_member_divides_product factors p member
    rw [product] at divides
    exact absent divides
  have combinedUnique := List.nodup_cons.mpr ⟨notMember, unique⟩
  have combinedPrime : ∀ q, q ∈ p :: factors → MobiusPrime q := by
    intro q member
    cases List.mem_cons.mp member with
    | inl same => subst q; exact prime
    | inr member => exact allPrime q member
  have combinedProduct : (p :: factors).prod = p * d := by rw [List.prod_cons, product]
  have combinedFree := mobius_distinct_prime_product_squarefree (p :: factors) combinedUnique combinedPrime
  rw [combinedProduct] at combinedFree
  refine ⟨combinedFree, ?_⟩
  rw [mobius_actual_source_from_any_distinct_prime_factors (p * d)
    (Nat.mul_pos (show 0 < p by have lower := prime.1; omega) positive)
    (p :: factors) combinedProduct combinedUnique combinedPrime,
    List.length_cons, alternating_sign_succ, value]

theorem mobius_squarefree_remove_prime (p d : Nat) (positive : 0 < d) (prime : MobiusPrime p)
    (free : MobiusSquarefree d) (divides : p ∣ d) :
    0 < d / p ∧ MobiusSquarefree (d / p) ∧ ¬p ∣ d / p ∧
      p * (d / p) = d ∧ mobiusSource (d / p) = -mobiusSource d := by
  have quotientPositive := mobius_trial_division_positive d p positive divides
  have quotientFree := mobius_squarefree_divisor d (d / p) free (Nat.div_dvd_of_dvd divides)
  have absent : ¬p ∣ d / p := fun repeated => free p prime (Nat.mul_dvd_of_dvd_div divides repeated)
  have product : p * (d / p) = d := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel divides
  have value := (mobius_actual_source_new_prime p (d / p) prime quotientPositive quotientFree absent).2
  rw [product] at value
  refine ⟨quotientPositive, quotientFree, absent, product, ?_⟩
  rw [value, Int.neg_neg]

noncomputable def mobiusDivisorToggle (p d : Nat) : Nat := by
  classical
  exact if MobiusSquarefree d then if p ∣ d then d / p else p * d else d

theorem mobius_divisor_toggle_closed (n p d : Nat) (nPositive : 0 < n) (prime : MobiusPrime p)
    (pDivides : p ∣ n) (positive : 0 < d) (divides : d ∣ n) :
    0 < mobiusDivisorToggle p d ∧ mobiusDivisorToggle p d ≤ n ∧ mobiusDivisorToggle p d ∣ n := by
  classical
  unfold mobiusDivisorToggle
  by_cases free : MobiusSquarefree d
  · rw [ite_eq_left free]
    by_cases present : p ∣ d
    · rw [ite_eq_left present]
      have qPositive := mobius_trial_division_positive d p positive present
      have qDivides := Nat.dvd_trans (Nat.div_dvd_of_dvd present) divides
      exact ⟨qPositive, Nat.le_of_dvd nPositive qDivides, qDivides⟩
    · rw [ite_eq_right present]
      have combined := (mobius_prime_coprime_of_not_dvd p d prime present).mul_dvd_of_dvd_of_dvd pDivides divides
      exact ⟨Nat.mul_pos (by have lower := prime.1; omega) positive, Nat.le_of_dvd nPositive combined, combined⟩
  · rw [ite_eq_right free]
    exact ⟨positive, Nat.le_of_dvd nPositive divides, divides⟩

theorem mobius_divisor_toggle_involution (p d : Nat) (prime : MobiusPrime p) (positive : 0 < d) :
    mobiusDivisorToggle p (mobiusDivisorToggle p d) = d := by
  classical
  unfold mobiusDivisorToggle
  by_cases free : MobiusSquarefree d
  · rw [ite_eq_left free]
    by_cases present : p ∣ d
    · rw [ite_eq_left present]
      have removed := mobius_squarefree_remove_prime p d positive prime free present
      rw [ite_eq_left removed.2.1, ite_eq_right removed.2.2.1]
      exact removed.2.2.2.1
    · rw [ite_eq_right present]
      have added := mobius_actual_source_new_prime p d prime positive free present
      rw [ite_eq_left added.1, ite_eq_left (Nat.dvd_mul_right p d)]
      exact Nat.mul_div_cancel_left d (by have lower := prime.1; omega)
  · rw [ite_eq_right free, ite_eq_right free]

theorem mobius_actual_source_divisor_toggle_sign (p d : Nat) (prime : MobiusPrime p) (positive : 0 < d) :
    mobiusSource (mobiusDivisorToggle p d) = -mobiusSource d := by
  classical
  unfold mobiusDivisorToggle
  by_cases free : MobiusSquarefree d
  · rw [ite_eq_left free]
    by_cases present : p ∣ d
    · rw [ite_eq_left present]
      exact (mobius_squarefree_remove_prime p d positive prime free present).2.2.2.2
    · rw [ite_eq_right present]
      exact (mobius_actual_source_new_prime p d prime positive free present).2
  · rw [ite_eq_right free, (mobius_actual_source_zero_iff_not_squarefree d positive).mpr free, Int.neg_zero]

end ReducibleFlow.Formal

