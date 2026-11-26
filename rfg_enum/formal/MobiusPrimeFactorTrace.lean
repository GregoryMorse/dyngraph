module
public import MobiusTrialFactorInvariants

@[expose] public section

/-! A genuine prime-factor trace for the actual trial execution.
None records its repeated-prime-square branch; successful traces are
proved complete products of distinct primes, not guessed factors. -/
namespace ReducibleFlow.Formal

def mobiusPrimeFactorTrace (remaining trial : Nat) : Option (List Nat) :=
  if active : 2 ≤ trial ∧ trial * trial ≤ remaining then
    if remaining % trial = 0 then
      let reduced := remaining / trial
      if reduced % trial = 0 then none
      else (mobiusPrimeFactorTrace reduced (trial + 1)).map (trial :: ·)
    else mobiusPrimeFactorTrace remaining (trial + 1)
  else if remaining > 1 then some [remaining] else some []
termination_by remaining + 1 - trial
decreasing_by
  all_goals
    have lower : trial ≤ remaining := Nat.le_trans (Nat.le_mul_self trial) active.2
    have quotient := Nat.div_le_self remaining trial
    omega

def mobiusPrimeParity : List Nat → Int
  | [] => 1
  | _ :: factors => -mobiusPrimeParity factors

def mobiusPrimeTraceValue (sign : Int) : Option (List Nat) → Int
  | none => 0
  | some factors => sign * mobiusPrimeParity factors

theorem mobius_source_exact_prime_trace (remaining trial : Nat) (sign : Int) :
    mobiusSourceTrial remaining trial sign = mobiusPrimeTraceValue sign (mobiusPrimeFactorTrace remaining trial) := by
  rw [mobiusSourceTrial, mobiusPrimeFactorTrace]
  by_cases active : 2 ≤ trial ∧ trial * trial ≤ remaining
  · rw [dite_eq_left active, dite_eq_left active]
    by_cases divides : remaining % trial = 0
    · rw [ite_eq_left divides, ite_eq_left divides]
      dsimp only
      by_cases repeated : (remaining / trial) % trial = 0
      · rw [ite_eq_left repeated, ite_eq_left repeated]
        rfl
      · rw [ite_eq_right repeated, ite_eq_right repeated,
          mobius_source_exact_prime_trace (remaining / trial) (trial + 1) (-sign)]
        cases mobiusPrimeFactorTrace (remaining / trial) (trial + 1) with
        | none => rfl
        | some factors => simp only [Option.map_some, mobiusPrimeTraceValue, mobiusPrimeParity, Int.neg_mul, Int.mul_neg]
    · rw [ite_eq_right divides, ite_eq_right divides]
      exact mobius_source_exact_prime_trace remaining (trial + 1) sign
  · rw [dite_eq_right active, dite_eq_right active]
    by_cases residual : remaining > 1
    · rw [ite_eq_left residual, ite_eq_left residual]
      simp only [mobiusPrimeTraceValue, mobiusPrimeParity, Int.mul_neg, Int.mul_one]
    · rw [ite_eq_right residual, ite_eq_right residual]
      exact (Int.mul_one sign).symm
termination_by remaining + 1 - trial
decreasing_by
  all_goals
    have lower : trial ≤ remaining := Nat.le_trans (Nat.le_mul_self trial) active.2
    have quotient := Nat.div_le_self remaining trial
    omega

theorem mobius_factor_member_divides_product (factors : List Nat) (p : Nat) (member : p ∈ factors) :
    p ∣ factors.prod := by
  induction factors with
  | nil => contradiction
  | cons first tail ih =>
    rw [List.prod_cons]
    cases List.mem_cons.mp member with
    | inl same => subst first; exact Nat.dvd_mul_right p tail.prod
    | inr member => exact Nat.dvd_mul_left_of_dvd (ih member) first

theorem mobius_prime_trace_some_complete (remaining trial : Nat)
    (positive : 0 < remaining) (valid : 2 ≤ trial) (exhausted : MobiusTrialExhausted remaining trial)
    (factors : List Nat) (computed : mobiusPrimeFactorTrace remaining trial = some factors) :
    factors.prod = remaining ∧ factors.Nodup ∧ ∀ p, p ∈ factors → MobiusPrime p := by
  rw [mobiusPrimeFactorTrace] at computed
  by_cases active : 2 ≤ trial ∧ trial * trial ≤ remaining
  · rw [dite_eq_left active] at computed
    by_cases divides : remaining % trial = 0
    · rw [ite_eq_left divides] at computed
      dsimp only at computed
      by_cases repeated : (remaining / trial) % trial = 0
      · rw [ite_eq_left repeated] at computed
        contradiction
      · rw [ite_eq_right repeated] at computed
        cases returned : mobiusPrimeFactorTrace (remaining / trial) (trial + 1) with
        | none => rw [returned] at computed; contradiction
        | some tail =>
          rw [returned, Option.map_some] at computed
          have same : trial :: tail = factors := Option.some.inj computed
          subst factors
          have dividesNat := Nat.dvd_of_mod_eq_zero divides
          have single : ¬trial ∣ remaining / trial := fun h => repeated (Nat.mod_eq_zero_of_dvd h)
          have tailFacts := mobius_prime_trace_some_complete (remaining / trial) (trial + 1)
            (mobius_trial_division_positive remaining trial positive dividesNat) (by omega)
            (mobius_trial_single_factor_exhausted remaining trial exhausted dividesNat single) tail returned
          have notMember : trial ∉ tail := by
            intro member
            have factor : trial ∣ tail.prod := mobius_factor_member_divides_product tail trial member
            rw [tailFacts.1] at factor
            exact single factor
          refine ⟨?_, List.nodup_cons.mpr ⟨notMember, tailFacts.2.1⟩, ?_⟩
          · rw [List.prod_cons, tailFacts.1, Nat.mul_comm]
            exact Nat.div_mul_cancel dividesNat
          · intro p member
            cases List.mem_cons.mp member with
            | inl same => subst p; exact mobius_trial_present_factor_prime remaining trial valid exhausted dividesNat
            | inr member => exact tailFacts.2.2 p member
    · rw [ite_eq_right divides] at computed
      exact mobius_prime_trace_some_complete remaining (trial + 1) positive (by omega)
        (mobius_trial_skip_exhausted remaining trial exhausted (fun h => divides (Nat.mod_eq_zero_of_dvd h))) factors computed
  · rw [dite_eq_right active] at computed
    by_cases residual : remaining > 1
    · rw [ite_eq_left residual] at computed
      have same : [remaining] = factors := Option.some.inj computed
      subst factors
      refine ⟨by simp, by simp, ?_⟩
      intro p member
      have same : p = remaining := by simpa using member
      subst p
      exact mobius_trial_exit_residual_prime remaining trial residual exhausted (by omega)
    · rw [ite_eq_right residual] at computed
      have same : [] = factors := Option.some.inj computed
      subst factors
      refine ⟨by change 1 = remaining; omega, by simp, ?_⟩
      intro p member
      contradiction
termination_by remaining + 1 - trial
decreasing_by
  all_goals
    have lower : trial ≤ remaining := Nat.le_trans (Nat.le_mul_self trial) active.2
    have quotient := Nat.div_le_self remaining trial
    omega

theorem mobius_prime_trace_none_prime_square (remaining trial : Nat)
    (positive : 0 < remaining) (valid : 2 ≤ trial) (exhausted : MobiusTrialExhausted remaining trial)
    (computed : mobiusPrimeFactorTrace remaining trial = none) :
    ∃ p, MobiusPrime p ∧ p * p ∣ remaining := by
  rw [mobiusPrimeFactorTrace] at computed
  by_cases active : 2 ≤ trial ∧ trial * trial ≤ remaining
  · rw [dite_eq_left active] at computed
    by_cases divides : remaining % trial = 0
    · rw [ite_eq_left divides] at computed
      dsimp only at computed
      have dividesNat := Nat.dvd_of_mod_eq_zero divides
      by_cases repeated : (remaining / trial) % trial = 0
      · exact ⟨trial, mobius_trial_repeated_prime_square remaining trial valid exhausted dividesNat
          (Nat.dvd_of_mod_eq_zero repeated)⟩
      · rw [ite_eq_right repeated] at computed
        cases returned : mobiusPrimeFactorTrace (remaining / trial) (trial + 1) with
        | none =>
          obtain ⟨p, prime, square⟩ := mobius_prime_trace_none_prime_square (remaining / trial) (trial + 1)
            (mobius_trial_division_positive remaining trial positive dividesNat) (by omega)
            (mobius_trial_single_factor_exhausted remaining trial exhausted dividesNat
              (fun h => repeated (Nat.mod_eq_zero_of_dvd h))) returned
          exact ⟨p, prime, Nat.dvd_trans square (Nat.div_dvd_of_dvd dividesNat)⟩
        | some factors => rw [returned, Option.map_some] at computed; contradiction
    · rw [ite_eq_right divides] at computed
      exact mobius_prime_trace_none_prime_square remaining (trial + 1) positive (by omega)
        (mobius_trial_skip_exhausted remaining trial exhausted (fun h => divides (Nat.mod_eq_zero_of_dvd h))) computed
  · rw [dite_eq_right active] at computed
    split at computed <;> contradiction
termination_by remaining + 1 - trial
decreasing_by
  all_goals
    have lower : trial ≤ remaining := Nat.le_trans (Nat.le_mul_self trial) active.2
    have quotient := Nat.div_le_self remaining trial
    omega

end ReducibleFlow.Formal

