module
public import MobiusPrimeFactorTrace
public import Init.Data.Nat.Coprime
public import BinomialKernel

@[expose] public section

/-! Exact arithmetic model of the COMPUTED Mobius helper: repeated prime
squares give zero; squarefree inputs have the parity of a complete distinct
prime factorization. Divisor cancellation is the next separate obligation. -/
namespace ReducibleFlow.Formal

def MobiusSquarefree (n : Nat) : Prop := ∀ p, MobiusPrime p → ¬p * p ∣ n

theorem mobius_prime_coprime_of_not_dvd (p n : Nat) (prime : MobiusPrime p) (absent : ¬p ∣ n) :
    Nat.Coprime p n := by
  apply Nat.gcd_eq_one_iff.mpr
  intro d dividesPrime dividesN
  cases prime.2 d dividesPrime with
  | inl unit => exact unit
  | inr same => exact False.elim (absent (same ▸ dividesN))

theorem mobius_prime_divides_product (p a b : Nat) (prime : MobiusPrime p) (divides : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases first : p ∣ a
  · exact Or.inl first
  · exact Or.inr ((mobius_prime_coprime_of_not_dvd p a prime first).dvd_of_dvd_mul_left divides)

theorem mobius_prime_divides_prime_eq (p q : Nat) (pPrime : MobiusPrime p)
    (qPrime : MobiusPrime q) (divides : p ∣ q) : p = q := by
  cases qPrime.2 p divides with
  | inl unit => have lower := pPrime.1; omega
  | inr same => exact same

theorem mobius_prime_divides_prime_product_member (factors : List Nat) (p : Nat) (prime : MobiusPrime p)
    (allPrime : ∀ q, q ∈ factors → MobiusPrime q) (divides : p ∣ factors.prod) : p ∈ factors := by
  induction factors with
  | nil =>
    have unit := Nat.eq_one_of_dvd_one divides
    have lower := prime.1
    omega
  | cons q tail ih =>
    rw [List.prod_cons] at divides
    cases mobius_prime_divides_product p q tail.prod prime divides with
    | inl first => exact List.mem_cons.mpr (Or.inl (mobius_prime_divides_prime_eq p q prime (allPrime q (by simp)) first))
    | inr tailDivides =>
      exact List.mem_cons.mpr (Or.inr (ih (fun q member => allPrime q (List.mem_cons.mpr (Or.inr member))) tailDivides))

theorem mobius_distinct_prime_product_squarefree (factors : List Nat) (unique : factors.Nodup)
    (allPrime : ∀ q, q ∈ factors → MobiusPrime q) : MobiusSquarefree factors.prod := by
  intro p prime
  induction factors with
  | nil =>
    intro square
    have unit := Nat.eq_one_of_dvd_one square
    have lower := prime.1
    have larger := Nat.le_mul_self p
    omega
  | cons q tail ih =>
    have facts := List.nodup_cons.mp unique
    have tailPrime : ∀ r, r ∈ tail → MobiusPrime r :=
      fun r member => allPrime r (List.mem_cons.mpr (Or.inr member))
    have tailFree := ih facts.2 tailPrime
    rw [List.prod_cons]
    intro square
    by_cases same : p = q
    · subst q
      have dividesTail : p ∣ tail.prod := (Nat.mul_dvd_mul_iff_left (show 0 < p by have lower := prime.1; omega)).mp square
      exact facts.1 (mobius_prime_divides_prime_product_member tail p prime tailPrime dividesTail)
    · have absent : ¬p ∣ q := fun divides => same (mobius_prime_divides_prime_eq p q prime (allPrime q (by simp)) divides)
      have coprime := mobius_prime_coprime_of_not_dvd p q prime absent
      have squareCoprime : Nat.Coprime (p * p) q := coprime.mul_left coprime
      exact tailFree (squareCoprime.dvd_of_dvd_mul_left square)

theorem mobius_prime_parity_alternating (factors : List Nat) :
    mobiusPrimeParity factors = AlternatingSign factors.length := by
  induction factors with
  | nil => rfl
  | cons p tail ih => rw [mobiusPrimeParity, List.length_cons, alternating_sign_succ, ih]

theorem mobius_prime_parity_nonzero (factors : List Nat) : mobiusPrimeParity factors ≠ 0 := by
  induction factors with
  | nil => exact Int.one_ne_zero
  | cons p tail ih =>
    change -mobiusPrimeParity tail ≠ 0
    intro zero
    exact ih (Int.neg_eq_zero.mp zero)

theorem mobius_actual_trace_squarefree_iff (n : Nat) (positive : 0 < n) :
    mobiusPrimeFactorTrace n 2 ≠ none ↔ MobiusSquarefree n := by
  constructor
  · intro success
    cases computed : mobiusPrimeFactorTrace n 2 with
    | none => exact False.elim (success computed)
    | some factors =>
      have facts := mobius_prime_trace_some_complete n 2 positive (by omega)
        (mobius_trial_initial_exhausted n) factors computed
      rw [← facts.1]
      exact mobius_distinct_prime_product_squarefree factors facts.2.1 facts.2.2
  · intro squarefree failed
    obtain ⟨p, prime, square⟩ := mobius_prime_trace_none_prime_square n 2 positive (by omega)
      (mobius_trial_initial_exhausted n) failed
    exact squarefree p prime square

theorem mobius_actual_source_zero_iff_not_squarefree (n : Nat) (positive : 0 < n) :
    mobiusSource n = 0 ↔ ¬MobiusSquarefree n := by
  change mobiusSourceTrial n 2 1 = 0 ↔ _
  rw [mobius_source_exact_prime_trace]
  cases computed : mobiusPrimeFactorTrace n 2 with
  | none =>
    simp only [mobiusPrimeTraceValue]
    constructor
    · intro _ squarefree
      exact (mobius_actual_trace_squarefree_iff n positive).mpr squarefree computed
    · intro _; exact True.intro
  | some factors =>
    simp only [mobiusPrimeTraceValue, Int.one_mul]
    have squarefree : MobiusSquarefree n :=
      (mobius_actual_trace_squarefree_iff n positive).mp (by rw [computed]; intro impossible; contradiction)
    constructor
    · intro zero
      exact False.elim (mobius_prime_parity_nonzero factors zero)
    · intro impossible
      exact False.elim (impossible squarefree)

theorem mobius_actual_source_squarefree_factor_parity (n : Nat) (positive : 0 < n)
    (squarefree : MobiusSquarefree n) :
    ∃ factors : List Nat, factors.prod = n ∧ factors.Nodup ∧
      (∀ p, p ∈ factors → MobiusPrime p) ∧ mobiusSource n = AlternatingSign factors.length := by
  cases computed : mobiusPrimeFactorTrace n 2 with
  | none => exact False.elim ((mobius_actual_trace_squarefree_iff n positive).mpr squarefree computed)
  | some factors =>
    have facts := mobius_prime_trace_some_complete n 2 positive (by omega)
      (mobius_trial_initial_exhausted n) factors computed
    refine ⟨factors, facts.1, facts.2.1, facts.2.2, ?_⟩
    change mobiusSourceTrial n 2 1 = _
    rw [mobius_source_exact_prime_trace, computed, mobiusPrimeTraceValue, Int.one_mul,
      mobius_prime_parity_alternating]

end ReducibleFlow.Formal

