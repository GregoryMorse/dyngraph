module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Solution

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open scoped BigOperators
universe u

theorem listing_nat_card {A : Type u} (listing : FiniteListing A) :
    Nat.card A = listing.elements.length := by
  classical
  letI : Fintype A := Fintype.ofList listing.elements listing.complete
  rw [Nat.card_eq_fintype_card]
  change listing.elements.toFinset.card = listing.elements.length
  exact List.toFinset_card_of_nodup listing.nodup

theorem native_card_eq_nat_card {A : Type u} (finite : Nonempty (FiniteListing A)) :
    finiteCardinality finite = Nat.card A := by
  exact (listing_nat_card (Classical.choice finite)).symm

theorem native_binomial_eq_choose (n k : Nat) : Binomial n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
      cases k with
      | zero => simp only [binomial_zero_column, Nat.choose_zero_right]
      | succ k => simp only [Binomial, Nat.choose_succ_succ, ih]

theorem native_factorial_eq (n : Nat) : Factorial n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [publication_factorial_succ, Nat.factorial_succ, ih]

theorem native_nat_prefix_eq_sum (n : Nat) (weight : Nat → Nat) :
    NatPrefixSum n weight = ∑ i ∈ Finset.range n, weight i := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [nat_prefix_sum_succ, Finset.sum_range_succ, ih]

theorem native_int_prefix_eq_sum (n : Nat) (weight : Nat → Int) :
    IntPrefixSum n weight = ∑ i ∈ Finset.range n, weight i := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [int_prefix_sum_succ, Finset.sum_range_succ, ih]

#print axioms native_card_eq_nat_card
#print axioms native_binomial_eq_choose
#print axioms native_nat_prefix_eq_sum
#print axioms native_int_prefix_eq_sum
end ReducibleFlow.Statement
