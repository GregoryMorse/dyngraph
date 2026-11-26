module
public import MobiusSquarefreeCounts

@[expose] public section

/-! All-order arithmetic specification of the ACTUAL computed Mobius:
independent of which complete distinct prime factorization is supplied.
Full prime factorizations exist at every positive integer, without an
assumed fundamental theorem or an assumed Mobius inverse identity. -/
namespace ReducibleFlow.Formal

theorem mobius_prime_product_factor_membership (factors : List Nat) (p : Nat) (prime : MobiusPrime p)
    (allPrime : ∀ q, q ∈ factors → MobiusPrime q) :
    p ∈ factors ↔ p ∣ factors.prod :=
  ⟨mobius_factor_member_divides_product factors p,
    mobius_prime_divides_prime_product_member factors p prime allPrime⟩

theorem mobius_distinct_prime_factor_length_unique (first second : List Nat)
    (firstUnique : first.Nodup) (secondUnique : second.Nodup)
    (firstPrime : ∀ p, p ∈ first → MobiusPrime p) (secondPrime : ∀ p, p ∈ second → MobiusPrime p)
    (product : first.prod = second.prod) : first.length = second.length := by
  have firstSubset : first ⊆ second := by
    intro p member
    have divides := mobius_factor_member_divides_product first p member
    rw [product] at divides
    exact mobius_prime_divides_prime_product_member second p (firstPrime p member) secondPrime divides
  have secondSubset : second ⊆ first := by
    intro p member
    have divides := mobius_factor_member_divides_product second p member
    rw [← product] at divides
    exact mobius_prime_divides_prime_product_member first p (secondPrime p member) firstPrime divides
  exact Nat.le_antisymm (firstUnique.length_le_of_subset firstSubset) (secondUnique.length_le_of_subset secondSubset)

theorem mobius_actual_source_from_any_distinct_prime_factors (n : Nat) (positive : 0 < n)
    (factors : List Nat) (product : factors.prod = n) (unique : factors.Nodup)
    (allPrime : ∀ p, p ∈ factors → MobiusPrime p) :
    mobiusSource n = AlternatingSign factors.length := by
  have squarefree : MobiusSquarefree n := by
    rw [← product]
    exact mobius_distinct_prime_product_squarefree factors unique allPrime
  obtain ⟨actual, actualProduct, actualUnique, actualPrime, actualValue⟩ :=
    mobius_actual_source_squarefree_factor_parity n positive squarefree
  have sameLength := mobius_distinct_prime_factor_length_unique actual factors actualUnique unique
    actualPrime allPrime (actualProduct.trans product.symm)
  rw [actualValue, sameLength]

theorem mobius_actual_source_nonsquarefree (n : Nat) (positive : 0 < n)
    (p : Nat) (prime : MobiusPrime p) (square : p * p ∣ n) : mobiusSource n = 0 :=
  (mobius_actual_source_zero_iff_not_squarefree n positive).mpr (fun free => free p prime square)

theorem mobius_actual_source_prime (p : Nat) (prime : MobiusPrime p) : mobiusSource p = -1 := by
  have positive : 0 < p := by have lower := prime.1; omega
  have value := mobius_actual_source_from_any_distinct_prime_factors p positive [p]
    (by simp) (by simp) (by
      intro q member
      have same : q = p := by simpa using member
      subst q
      exact prime)
  exact value

theorem mobius_complete_prime_factorization_exists (n : Nat) (positive : 0 < n) :
    ∃ factors : List Nat, factors.prod = n ∧ ∀ p, p ∈ factors → MobiusPrime p := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases unit : n = 1
    · subst n
      exact ⟨[], rfl, by intro p member; contradiction⟩
    · have lower : 2 ≤ n := by omega
      by_cases prime : MobiusPrime n
      · refine ⟨[n], by simp, ?_⟩
        intro p member
        have same : p = n := by simpa using member
        subst p
        exact prime
      · have proper : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
          apply Classical.byContradiction
          intro absent
          apply prime
          refine ⟨lower, ?_⟩
          intro d divides
          by_cases unit : d = 1
          · exact Or.inl unit
          · by_cases same : d = n
            · exact Or.inr same
            · exact False.elim (absent ⟨d, divides, unit, same⟩)
        obtain ⟨d, divides, nonunit, different⟩ := proper
        have dPositive : 0 < d := by
          apply Nat.pos_of_ne_zero
          intro zero
          rw [zero] at divides
          have impossible := Nat.eq_zero_of_zero_dvd divides
          omega
        have before : d < n := by have bounded := Nat.le_of_dvd positive divides; omega
        have dLower : 1 < d := by omega
        have quotientBefore : n / d < n := Nat.div_lt_self positive dLower
        have quotientPositive := mobius_trial_division_positive n d positive divides
        obtain ⟨left, leftProduct, leftPrime⟩ := ih d before dPositive
        obtain ⟨right, rightProduct, rightPrime⟩ := ih (n / d) quotientBefore quotientPositive
        refine ⟨left ++ right, ?_, ?_⟩
        · rw [List.prod_append, leftProduct, rightProduct, Nat.mul_comm]
          exact Nat.div_mul_cancel divides
        · intro p member
          cases List.mem_append.mp member with
          | inl member => exact leftPrime p member
          | inr member => exact rightPrime p member

end ReducibleFlow.Formal

