module
public import UniformPermutationOrbits
public import InvariantPredicateOrbits
public import Init.Data.Nat.Lcm

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def LabelIso.product (first : LabelIso V V) (second : LabelIso W W) : LabelIso (V × W) (V × W) where
  forward := fun v => (first.forward v.fst, second.forward v.snd)
  backward := fun v => (first.backward v.fst, second.backward v.snd)
  left_inverse := fun v => Prod.ext (first.left_inverse v.fst) (second.left_inverse v.snd)
  right_inverse := fun v => Prod.ext (first.right_inverse v.fst) (second.right_inverse v.snd)

theorem product_permutation_power (first : LabelIso V V) (second : LabelIso W W) (n : Nat) (v : V × W) :
    ((first.product second).power n).forward v = ((first.power n).forward v.fst, (second.power n).forward v.snd) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [label_power_succ_apply, ih, label_power_succ_apply, label_power_succ_apply]
    rfl

def cyclePairPermutation (p : Nat) (pPositive : 0 < p) (q : Nat) (qPositive : 0 < q) :
    LabelIso (Fin p × Fin q) (Fin p × Fin q) :=
  (cyclicPermutation p pPositive).product (cyclicPermutation q qPositive)

theorem cyclic_power_fixed_iff_divides (p : Nat) (positive : 0 < p) (n : Nat) (v : Fin p) :
    ((cyclicPermutation p positive).power n).forward v = v ↔ p ∣ n := by
  rw [cyclic_power_fixed_iff, Nat.dvd_iff_mod_eq_zero]

theorem cycle_pair_power_fixed_iff (p : Nat) (pPositive : 0 < p) (q : Nat) (qPositive : 0 < q)
    (n : Nat) (v : Fin p × Fin q) :
    ((cyclePairPermutation p pPositive q qPositive).power n).forward v = v ↔ Nat.lcm p q ∣ n := by
  have power := product_permutation_power (cyclicPermutation p pPositive) (cyclicPermutation q qPositive) n v
  change ((cyclePairPermutation p pPositive q qPositive).power n).forward v = _ at power
  rw [power, Nat.lcm_dvd_iff]
  constructor
  · intro same
    exact ⟨(cyclic_power_fixed_iff_divides p pPositive n v.fst).mp (congrArg Prod.fst same),
      (cyclic_power_fixed_iff_divides q qPositive n v.snd).mp (congrArg Prod.snd same)⟩
  · intro divides
    exact Prod.ext ((cyclic_power_fixed_iff_divides p pPositive n v.fst).mpr divides.1)
      ((cyclic_power_fixed_iff_divides q qPositive n v.snd).mpr divides.2)

theorem cycle_pair_exact_period (p : Nat) (pPositive : 0 < p) (q : Nat) (qPositive : 0 < q)
    (v : Fin p × Fin q) : ExactPermutationPeriod (cyclePairPermutation p pPositive q qPositive) v (Nat.lcm p q) := by
  refine ⟨Nat.lcm_pos pPositive qPositive, (cycle_pair_power_fixed_iff p pPositive q qPositive _ v).mpr (Nat.dvd_refl _), ?_⟩
  intro n positive before same
  have bound := Nat.le_of_dvd positive ((cycle_pair_power_fixed_iff p pPositive q qPositive n v).mp same)
  omega

theorem cycle_pair_edge_orbit_count (p : Nat) (pPositive : 0 < p) (q : Nat) (qPositive : 0 < q) :
    (quotientListing (productListing (finListing p) (finListing q))
      (permutationOrbitSetoid (cyclePairPermutation p pPositive q qPositive))).elements.length = Nat.gcd p q := by
  let vertices := productListing (finListing p) (finListing q)
  have count := uniform_permutation_orbit_count vertices (cyclePairPermutation p pPositive q qPositive)
    (Nat.lcm p q) (cycle_pair_exact_period p pPositive q qPositive)
  have size : finiteCardinality ⟨vertices⟩ = p * q := by
    rw [cardinality_from_listing ⟨vertices⟩ vertices]
    change (listProduct (finListing p).elements (finListing q).elements).length = _
    rw [listProduct_length, fin_listing_length, fin_listing_length]
  apply Nat.mul_right_cancel (Nat.lcm_pos pPositive qPositive)
  exact count.symm.trans (size.trans (Nat.gcd_mul_lcm p q).symm)

/-- Literal free edge selections between two cycles: exactly one
independent Boolean choice for each of their gcd(p,q) edge orbits. -/
theorem cycle_pair_invariant_edge_count (p : Nat) (pPositive : 0 < p) (q : Nat) (qPositive : 0 < q) :
    finiteCardinality ⟨invariantPredicateListing (productListing (finListing p) (finListing q))
      (cyclePairPermutation p pPositive q qPositive)⟩ = 2 ^ Nat.gcd p q := by
  rw [invariant_predicate_orbit_count, cycle_pair_edge_orbit_count]

end ReducibleFlow.Formal

