module
public import FactorialDilationQuotients

@[expose] public section

/-! Total native execution of the actual _mobius trial-division loop.
This ports the source, including repeated-factor early return. The divisor
cancellation law for its output is a separate, still-required theorem. -/
namespace ReducibleFlow.Formal

def mobiusSourceTrial (remaining trial : Nat) (sign : Int) : Int :=
  if active : 2 ≤ trial ∧ trial * trial ≤ remaining then
    if remaining % trial = 0 then
      let reduced := remaining / trial
      if reduced % trial = 0 then 0
      else mobiusSourceTrial reduced (trial + 1) (-sign)
    else mobiusSourceTrial remaining (trial + 1) sign
  else if remaining > 1 then -sign else sign
termination_by remaining + 1 - trial
decreasing_by
  all_goals
    have lower : trial ≤ remaining := Nat.le_trans (Nat.le_mul_self trial) active.2
    have quotient : remaining / trial ≤ remaining := Nat.div_le_self remaining trial
    omega

def mobiusSource (n : Nat) : Int := mobiusSourceTrial n 2 1

theorem mobius_source_trial_exit (remaining trial : Nat) (sign : Int)
    (_valid : 2 ≤ trial) (finished : remaining < trial * trial) :
    mobiusSourceTrial remaining trial sign = if remaining > 1 then -sign else sign := by
  rw [mobiusSourceTrial]
  rw [dite_eq_right (show ¬(2 ≤ trial ∧ trial * trial ≤ remaining) by omega)]

theorem mobius_source_trial_repeated_factor (remaining trial : Nat) (sign : Int)
    (valid : 2 ≤ trial) (active : trial * trial ≤ remaining)
    (divides : remaining % trial = 0) (repeated : (remaining / trial) % trial = 0) :
    mobiusSourceTrial remaining trial sign = 0 := by
  rw [mobiusSourceTrial]
  rw [dite_eq_left ⟨valid, active⟩, ite_eq_left divides, ite_eq_left repeated]

theorem mobius_source_trial_single_factor (remaining trial : Nat) (sign : Int)
    (valid : 2 ≤ trial) (active : trial * trial ≤ remaining)
    (divides : remaining % trial = 0) (single : (remaining / trial) % trial ≠ 0) :
    mobiusSourceTrial remaining trial sign = mobiusSourceTrial (remaining / trial) (trial + 1) (-sign) := by
  rw [mobiusSourceTrial]
  rw [dite_eq_left ⟨valid, active⟩, ite_eq_left divides, ite_eq_right single]

theorem mobius_source_trial_skip (remaining trial : Nat) (sign : Int)
    (valid : 2 ≤ trial) (active : trial * trial ≤ remaining) (absent : remaining % trial ≠ 0) :
    mobiusSourceTrial remaining trial sign = mobiusSourceTrial remaining (trial + 1) sign := by
  rw [mobiusSourceTrial]
  rw [dite_eq_left ⟨valid, active⟩, ite_eq_right absent]

theorem mobius_source_trial_strict_descent (remaining trial : Nat)
    (_valid : 2 ≤ trial) (active : trial * trial ≤ remaining) :
    remaining + 1 - (trial + 1) < remaining + 1 - trial ∧
      remaining / trial + 1 - (trial + 1) < remaining + 1 - trial := by
  have lower : trial ≤ remaining := Nat.le_trans (Nat.le_mul_self trial) active
  have quotient := Nat.div_le_self remaining trial
  omega

theorem mobius_source_unit : mobiusSource 1 = 1 := by
  change mobiusSourceTrial 1 2 1 = 1
  rw [mobius_source_trial_exit 1 2 1 (by omega) (by omega)]
  rfl

end ReducibleFlow.Formal

