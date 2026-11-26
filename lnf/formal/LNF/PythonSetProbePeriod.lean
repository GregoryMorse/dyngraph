module

import LNF.PythonSetProbe
public import Init.Data.Nat.Coprime

public section

/-! Full-period coverage of the SAME zero-perturb (5*i+1) update modulo
power-of-two capacity. A computed geometric recurrence derives the exact
return-time divisibility; no full-period/output/round-budget certificate
or different probe schedule is a premise. -/

set_option autoImplicit false
namespace LNF

@[expose] def pythonSetGeometric : Nat → Nat
  | 0 => 0
  | steps + 1 => 5 * pythonSetGeometric steps + 1

theorem pythonSetGeometric_power (steps : Nat) :
    5 ^ steps = 4 * pythonSetGeometric steps + 1 := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    rw [Nat.pow_succ, ih, pythonSetGeometric]
    omega

theorem pythonSetGeometric_add (first second : Nat) :
    pythonSetGeometric (first + second) =
      pythonSetGeometric first + 5 ^ first * pythonSetGeometric second := by
  induction second with
  | zero => simp only [Nat.add_zero, pythonSetGeometric, Nat.mul_zero]
  | succ second ih =>
    rw [← Nat.add_assoc, pythonSetGeometric, ih, pythonSetGeometric, pythonSetGeometric_power]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.reduceMul]
    omega

theorem pythonSetGeometric_double (steps : Nat) :
    pythonSetGeometric (2 * steps) =
      2 * pythonSetGeometric steps * (2 * pythonSetGeometric steps + 1) := by
  rw [show 2 * steps = steps + steps from by omega, pythonSetGeometric_add, pythonSetGeometric_power]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.reduceMul]
  omega

theorem pythonSetGeometric_parity (steps : Nat) :
    pythonSetGeometric steps % 2 = steps % 2 := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    simp only [pythonSetGeometric, Nat.add_mod, Nat.mul_mod, Nat.reduceMod, Nat.one_mul, ih, Nat.mod_mod]

theorem pythonSetOddFactor_coprime (value : Nat) : Nat.Coprime 2 (2 * value + 1) := by
  simp [Nat.Coprime]

theorem pythonSetOddFactor_dvd (bits value factor : Nat) :
    2 ^ bits ∣ value * (2 * factor + 1) ↔ 2 ^ bits ∣ value := by
  constructor
  · exact ((pythonSetOddFactor_coprime factor).pow_left bits).dvd_of_dvd_mul_right
  · intro divides
    exact Nat.dvd_mul_right_of_dvd divides _

theorem pythonSetGeometric_dvd (bits steps : Nat) :
    2 ^ bits ∣ pythonSetGeometric steps ↔ 2 ^ bits ∣ steps := by
  induction bits generalizing steps with
  | zero => simp only [Nat.pow_zero, Nat.one_dvd]
  | succ bits ih =>
    have base : 2 ∣ 2 ^ (bits + 1) := ⟨2 ^ bits, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    by_cases even : steps % 2 = 0
    · obtain ⟨half, rfl⟩ := Nat.dvd_of_mod_eq_zero even
      rw [pythonSetGeometric_double, Nat.pow_succ, Nat.mul_comm (2 ^ bits) 2]
      simp only [Nat.mul_assoc, Nat.mul_dvd_mul_iff_left (show 0 < 2 from by decide)]
      exact (pythonSetOddFactor_dvd bits (pythonSetGeometric half) (pythonSetGeometric half)).trans (ih half)
    · have noSteps : ¬2 ^ (bits + 1) ∣ steps := by
        intro divides
        exact even (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans base divides))
      have noGeometric : ¬2 ^ (bits + 1) ∣ pythonSetGeometric steps := by
        intro divides
        have zero := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans base divides)
        rw [pythonSetGeometric_parity] at zero
        exact even zero
      exact ⟨fun divides => False.elim (noGeometric divides), fun divides => False.elim (noSteps divides)⟩

@[expose] def pythonSetAffineWalk (initial : Nat) : Nat → Nat
  | 0 => initial
  | steps + 1 => 5 * pythonSetAffineWalk initial steps + 1

theorem pythonSetAffineWalk_formula (initial steps : Nat) :
    pythonSetAffineWalk initial steps = initial + pythonSetGeometric steps * (4 * initial + 1) := by
  induction steps with
  | zero => simp only [pythonSetAffineWalk, pythonSetGeometric, Nat.zero_mul, Nat.add_zero]
  | succ steps ih =>
    rw [pythonSetAffineWalk, ih, pythonSetGeometric]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega

theorem pythonSetAffineWalk_add (initial first second : Nat) :
    pythonSetAffineWalk initial (first + second) = pythonSetAffineWalk (pythonSetAffineWalk initial first) second := by
  induction second with
  | zero => simp only [Nat.add_zero, pythonSetAffineWalk]
  | succ second ih =>
    rw [← Nat.add_assoc, pythonSetAffineWalk, ih, pythonSetAffineWalk]

theorem pythonSetModReturn_dvd (modulus initial difference : Nat) :
    (initial + difference) % modulus = initial % modulus ↔ modulus ∣ difference := by
  constructor
  · intro same
    obtain ⟨left, right, equation⟩ := Nat.mod_eq_mod_iff.mp same
    have differenceEq : right * modulus - left * modulus = difference := by omega
    rw [← differenceEq]
    exact Nat.dvd_sub (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
  · rintro ⟨multiple, rfl⟩
    simp

theorem pythonSetAffineWalk_return (bits initial steps : Nat) :
    pythonSetAffineWalk initial steps % 2 ^ bits = initial % 2 ^ bits ↔ 2 ^ bits ∣ steps := by
  rw [pythonSetAffineWalk_formula, pythonSetModReturn_dvd]
  have odd := pythonSetOddFactor_dvd bits (pythonSetGeometric steps) (2 * initial)
  have factor : 2 * (2 * initial) + 1 = 4 * initial + 1 := by omega
  rw [factor] at odd
  exact odd.trans (pythonSetGeometric_dvd bits steps)

@[expose] def pythonSetAffineResidue (bits initial steps : Nat) : Nat :=
  pythonSetAffineWalk initial steps % 2 ^ bits

theorem pythonSetAffineResidue_injective (bits initial first second : Nat)
    (firstBound : first < 2 ^ bits) (secondBound : second < 2 ^ bits)
    (same : pythonSetAffineResidue bits initial first = pythonSetAffineResidue bits initial second) : first = second := by
  suffices ordered : ∀ first second, first ≤ second → first < 2 ^ bits → second < 2 ^ bits →
      pythonSetAffineResidue bits initial first = pythonSetAffineResidue bits initial second → first = second by
    rcases Nat.le_total first second with forward | backward
    · exact ordered first second forward firstBound secondBound same
    · exact (ordered second first backward secondBound firstBound same.symm).symm
  intro first second ordering firstBound secondBound same
  have split : second = first + (second - first) := by omega
  have repeated : pythonSetAffineWalk (pythonSetAffineWalk initial first) (second - first) % 2 ^ bits =
      pythonSetAffineWalk initial first % 2 ^ bits := by
    change pythonSetAffineWalk initial first % 2 ^ bits = pythonSetAffineWalk initial second % 2 ^ bits at same
    rw [split, pythonSetAffineWalk_add] at same
    exact same.symm
  have divides := (pythonSetAffineWalk_return bits (pythonSetAffineWalk initial first) (second - first)).mp repeated
  by_cases positive : 0 < second - first
  · have tooLarge := Nat.le_of_dvd positive divides
    omega
  · omega

theorem pythonSetAffineResidue_nodup (bits initial : Nat) :
    ((List.range (2 ^ bits)).map (pythonSetAffineResidue bits initial)).Nodup := by
  apply List.pairwise_map.mpr
  apply (List.nodup_range (n := 2 ^ bits)).imp_of_mem
  intro first second firstMember secondMember distinct same
  exact distinct (pythonSetAffineResidue_injective bits initial first second
    (List.mem_range.mp firstMember) (List.mem_range.mp secondMember) same)

theorem pythonSetAffineResidue_covers (bits initial position : Nat) (inside : position < 2 ^ bits) :
    ∃ steps, steps < 2 ^ bits ∧ pythonSetAffineResidue bits initial steps = position := by
  let orbit := (List.range (2 ^ bits)).map (pythonSetAffineResidue bits initial)
  by_cases covered : position ∈ orbit
  · obtain ⟨steps, member, same⟩ := List.mem_map.mp covered
    exact ⟨steps, List.mem_range.mp member, same⟩
  · have unique : (position :: orbit).Nodup := List.nodup_cons.mpr ⟨covered, pythonSetAffineResidue_nodup bits initial⟩
    have subset : position :: orbit ⊆ List.range (2 ^ bits) := by
      intro value included
      apply List.mem_range.mpr
      rcases List.mem_cons.mp included with rfl | later
      · exact inside
      · obtain ⟨steps, _, rfl⟩ := List.mem_map.mp later
        exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have impossible := unique.length_le_of_subset subset
    simp only [orbit, List.length_cons, List.length_map, List.length_range] at impossible
    omega

end LNF
