module
public import MobiusSourceTrial

@[expose] public section

/-! Genuine primality and factor exhaustion for the ACTUAL trial loop.
No prime-factorization or Mobius cancellation theorem is assumed. -/
namespace ReducibleFlow.Formal

def MobiusPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def MobiusTrialExhausted (remaining trial : Nat) : Prop :=
  ∀ d, 2 ≤ d → d < trial → ¬d ∣ remaining

theorem mobius_trial_initial_exhausted (n : Nat) : MobiusTrialExhausted n 2 := by
  intro d lower before
  omega

theorem mobius_trial_skip_exhausted (n trial : Nat) (exhausted : MobiusTrialExhausted n trial)
    (absent : ¬trial ∣ n) : MobiusTrialExhausted n (trial + 1) := by
  intro d lower before divides
  by_cases same : d = trial
  · exact absent (same ▸ divides)
  · exact exhausted d lower (by omega) divides

theorem mobius_trial_single_factor_exhausted (n trial : Nat)
    (exhausted : MobiusTrialExhausted n trial) (divides : trial ∣ n)
    (single : ¬trial ∣ n / trial) : MobiusTrialExhausted (n / trial) (trial + 1) := by
  intro d lower before factor
  by_cases same : d = trial
  · exact single (same ▸ factor)
  · exact exhausted d lower (by omega) (Nat.dvd_trans factor (Nat.div_dvd_of_dvd divides))

theorem mobius_trial_present_factor_prime (n trial : Nat) (valid : 2 ≤ trial)
    (exhausted : MobiusTrialExhausted n trial) (divides : trial ∣ n) : MobiusPrime trial := by
  refine ⟨valid, ?_⟩
  intro d factor
  have bound := Nat.le_of_dvd (show 0 < trial by omega) factor
  by_cases unit : d = 1
  · exact Or.inl unit
  · by_cases same : d = trial
    · exact Or.inr same
    · have lower : 2 ≤ d := by
        have nonzero : d ≠ 0 := by
          intro zero
          rw [zero] at factor
          have impossible := Nat.eq_zero_of_zero_dvd factor
          omega
        omega
      exact False.elim (exhausted d lower (by omega) (Nat.dvd_trans factor divides))

theorem mobius_trial_exit_residual_prime (n trial : Nat) (nontrivial : 1 < n)
    (exhausted : MobiusTrialExhausted n trial) (finished : n < trial * trial) : MobiusPrime n := by
  refine ⟨by omega, ?_⟩
  intro d divides
  by_cases unit : d = 1
  · exact Or.inl unit
  · by_cases same : d = n
    · exact Or.inr same
    · have bound := Nat.le_of_dvd (show 0 < n by omega) divides
      have dPositive : 0 < d := by
        apply Nat.pos_of_ne_zero
        intro zero
        rw [zero] at divides
        have impossible := Nat.eq_zero_of_zero_dvd divides
        omega
      have lower : 2 ≤ d := by omega
      have dAfter : trial ≤ d := by
        by_cases before : d < trial
        · exact False.elim (exhausted d lower before divides)
        · omega
      have quotientDvd := Nat.div_dvd_of_dvd divides
      have product := Nat.div_mul_cancel divides
      have quotientPositive : 0 < n / d := by
        apply Nat.pos_of_ne_zero
        intro zero
        rw [zero, Nat.zero_mul] at product
        omega
      have quotientNonunit : n / d ≠ 1 := by
        intro one
        rw [one, Nat.one_mul] at product
        exact same product
      have quotientLower : 2 ≤ n / d := by omega
      have quotientAfter : trial ≤ n / d := by
        by_cases before : n / d < trial
        · exact False.elim (exhausted (n / d) quotientLower before quotientDvd)
        · omega
      have square := Nat.mul_le_mul quotientAfter dAfter
      rw [product] at square
      omega

theorem mobius_trial_division_positive (n trial : Nat) (positive : 0 < n) (divides : trial ∣ n) :
    0 < n / trial := by
  apply Nat.pos_of_ne_zero
  intro zero
  have product := Nat.div_mul_cancel divides
  rw [zero, Nat.zero_mul] at product
  omega

theorem mobius_trial_repeated_prime_square (n trial : Nat) (valid : 2 ≤ trial)
    (exhausted : MobiusTrialExhausted n trial) (divides : trial ∣ n) (repeated : trial ∣ n / trial) :
    MobiusPrime trial ∧ trial * trial ∣ n :=
  ⟨mobius_trial_present_factor_prime n trial valid exhausted divides,
    Nat.mul_dvd_of_dvd_div divides repeated⟩

end ReducibleFlow.Formal

