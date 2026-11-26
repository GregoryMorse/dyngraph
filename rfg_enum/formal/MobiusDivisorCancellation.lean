module
public import MobiusPrimeDivisorPairing
public import WeightedSelectionSieve

@[expose] public section

/-! Full divisor cancellation for the ACTUAL computed _mobius output.
All positive divisors are paired, including squareful zero terms; no
finite-prefix or assumed inverse-function identity is used. -/
namespace ReducibleFlow.Formal

abbrev MobiusPositiveDivisor (n : Nat) := {index : Fin n // index.val + 1 ∣ n}

noncomputable def mobiusPositiveDivisorListing (n : Nat) : FiniteListing (MobiusPositiveDivisor n) :=
  subtypeListing (finListing n) _

noncomputable def mobiusPositiveDivisorPair (n p : Nat) (nPositive : 0 < n)
    (prime : MobiusPrime p) (pDivides : p ∣ n) (divisor : MobiusPositiveDivisor n) : MobiusPositiveDivisor n := by
  let target := mobiusDivisorToggle p (divisor.val.val + 1)
  have closed := mobius_divisor_toggle_closed n p (divisor.val.val + 1) nPositive prime pDivides
    (Nat.zero_lt_succ _) divisor.property
  refine ⟨⟨target - 1, by change target - 1 < n; change 0 < target ∧ target ≤ n ∧ target ∣ n at closed; omega⟩, ?_⟩
  change target - 1 + 1 ∣ n
  change 0 < target ∧ target ≤ n ∧ target ∣ n at closed
  rw [Nat.sub_add_cancel (by omega)]
  exact closed.2.2

theorem mobius_positive_divisor_pair_value (n p : Nat) (nPositive : 0 < n)
    (prime : MobiusPrime p) (pDivides : p ∣ n) (divisor : MobiusPositiveDivisor n) :
    (mobiusPositiveDivisorPair n p nPositive prime pDivides divisor).val.val + 1 =
      mobiusDivisorToggle p (divisor.val.val + 1) := by
  have closed := mobius_divisor_toggle_closed n p (divisor.val.val + 1) nPositive prime pDivides
    (Nat.zero_lt_succ _) divisor.property
  change mobiusDivisorToggle p (divisor.val.val + 1) - 1 + 1 = _
  omega

theorem mobius_positive_divisor_pair_involution (n p : Nat) (nPositive : 0 < n)
    (prime : MobiusPrime p) (pDivides : p ∣ n) (divisor : MobiusPositiveDivisor n) :
    mobiusPositiveDivisorPair n p nPositive prime pDivides
      (mobiusPositiveDivisorPair n p nPositive prime pDivides divisor) = divisor := by
  apply Subtype.ext
  apply Fin.ext
  have first := mobius_positive_divisor_pair_value n p nPositive prime pDivides divisor
  have second := mobius_positive_divisor_pair_value n p nPositive prime pDivides
    (mobiusPositiveDivisorPair n p nPositive prime pDivides divisor)
  have normalized := (congrArg (mobiusDivisorToggle p) first).trans
    (mobius_divisor_toggle_involution p (divisor.val.val + 1) prime (Nat.zero_lt_succ _))
  have twice := second.trans normalized
  omega

noncomputable def mobiusPositiveDivisorPairLabels (n p : Nat) (nPositive : 0 < n)
    (prime : MobiusPrime p) (pDivides : p ∣ n) : LabelIso (MobiusPositiveDivisor n) (MobiusPositiveDivisor n) where
  forward := mobiusPositiveDivisorPair n p nPositive prime pDivides
  backward := mobiusPositiveDivisorPair n p nPositive prime pDivides
  left_inverse := mobius_positive_divisor_pair_involution n p nPositive prime pDivides
  right_inverse := mobius_positive_divisor_pair_involution n p nPositive prime pDivides

theorem mobius_actual_whole_divisor_sum_zero (n p : Nat) (nPositive : 0 < n)
    (prime : MobiusPrime p) (pDivides : p ∣ n) :
    ((mobiusPositiveDivisorListing n).elements.map (fun divisor => mobiusSource (divisor.val.val + 1))).sum = 0 := by
  let listing := mobiusPositiveDivisorListing n
  let labels := mobiusPositiveDivisorPairLabels n p nPositive prime pDivides
  have reindex := weighted_sum_relabel_integer listing listing labels
    (fun divisor => mobiusSource (divisor.val.val + 1))
    (fun divisor => -mobiusSource (divisor.val.val + 1)) (by
      intro divisor
      change mobiusSource (divisor.val.val + 1) =
        -mobiusSource ((mobiusPositiveDivisorPair n p nPositive prime pDivides divisor).val.val + 1)
      rw [mobius_positive_divisor_pair_value,
        mobius_actual_source_divisor_toggle_sign p (divisor.val.val + 1) prime (Nat.zero_lt_succ _), Int.neg_neg])
  rw [sum_map_neg_integer] at reindex
  change ((mobiusPositiveDivisorListing n).elements.map (fun divisor => mobiusSource (divisor.val.val + 1))).sum =
    -((mobiusPositiveDivisorListing n).elements.map (fun divisor => mobiusSource (divisor.val.val + 1))).sum at reindex
  omega

theorem mobius_actual_divisor_prefix_model (n : Nat) :
    ((mobiusPositiveDivisorListing n).elements.map (fun divisor => mobiusSource (divisor.val.val + 1))).sum =
      IntPrefixSum n (fun index => if index + 1 ∣ n then mobiusSource (index + 1) else 0) := by
  classical
  exact weighted_subtype_sum_integer (finListing n) (fun index => index.val + 1 ∣ n)
    (fun index => mobiusSource (index.val + 1))

theorem mobius_actual_complete_divisor_cancellation (n : Nat) (positive : 0 < n) :
    IntPrefixSum n (fun index => if index + 1 ∣ n then mobiusSource (index + 1) else 0) =
      if n = 1 then 1 else 0 := by
  classical
  by_cases unit : n = 1
  · subst n
    rw [ite_eq_left rfl]
    change mobiusSource 1 + 0 = 1
    rw [mobius_source_unit, Int.add_zero]
  · rw [ite_eq_right unit, ← mobius_actual_divisor_prefix_model]
    obtain ⟨factors, product, allPrime⟩ := mobius_complete_prime_factorization_exists n positive
    cases shape : factors with
    | nil => rw [shape] at product; exact False.elim (unit product.symm)
    | cons p tail =>
      have member : p ∈ factors := by rw [shape]; simp
      have prime := allPrime p member
      have divides := mobius_factor_member_divides_product factors p member
      rw [product] at divides
      exact mobius_actual_whole_divisor_sum_zero n p positive prime divides

theorem mobius_actual_source_mod_divisor_cancellation (n : Nat) (positive : 0 < n) :
    IntPrefixSum n (fun index => if n % (index + 1) = 0 then mobiusSource (index + 1) else 0) =
      if n = 1 then 1 else 0 := by
  have same : IntPrefixSum n (fun index => if n % (index + 1) = 0 then mobiusSource (index + 1) else 0) =
      IntPrefixSum n (fun index => if index + 1 ∣ n then mobiusSource (index + 1) else 0) := by
    apply int_prefix_sum_congr
    intro index _
    by_cases divides : n % (index + 1) = 0
    · rw [ite_eq_left divides, ite_eq_left (Nat.dvd_of_mod_eq_zero divides)]
    · rw [ite_eq_right divides, ite_eq_right (show ¬index + 1 ∣ n from
        fun h => divides (Nat.mod_eq_zero_of_dvd h))]
  exact same.trans (mobius_actual_complete_divisor_cancellation n positive)

end ReducibleFlow.Formal

