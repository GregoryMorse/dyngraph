module
public import EquivariantAnchorOrbitCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem power_collision_positive_return (permutation : LabelIso V V) (v : V)
    (i j : Nat) (before : i < j)
    (same : (permutation.power i).forward v = (permutation.power j).forward v) :
    0 < j - i ∧ (permutation.power (j - i)).forward v = v := by
  refine ⟨by omega, ?_⟩
  apply label_iso_injective (permutation.power i)
  have add := label_power_add_apply permutation i (j - i) v
  have total : i + (j - i) = j := by omega
  rw [total] at add
  exact add.symm.trans same.symm

theorem finite_permutation_positive_return (vertices : FiniteListing V) (permutation : LabelIso V V) (v : V) :
    ∃ period, 0 < period ∧ period ≤ vertices.elements.length ∧ (permutation.power period).forward v = v := by
  classical
  let positions := finListing (vertices.elements.length + 1)
  let value := fun i : Fin (vertices.elements.length + 1) => (permutation.power i.val).forward v
  have collision : ∃ i j : Fin (vertices.elements.length + 1), i ≠ j ∧ value i = value j := by
    apply Classical.byContradiction
    intro missing
    have injective : ∀ i j, value i = value j → i = j := by
      intro i j equal
      exact Classical.byContradiction (fun different => missing ⟨i, j, different, equal⟩)
    have bound := cardinality_injection ⟨positions⟩ ⟨vertices⟩ value injective
    have first := cardinality_from_listing ⟨positions⟩ positions
    have second := cardinality_from_listing ⟨vertices⟩ vertices
    rw [first, second, fin_listing_length] at bound
    omega
  obtain ⟨i, j, different, equal⟩ := collision
  have differentValues : i.val ≠ j.val := fun same => different (Fin.ext same)
  by_cases before : i.val < j.val
  · have returned := power_collision_positive_return permutation v i.val j.val before equal
    exact ⟨j.val - i.val, returned.1, by have bound := j.isLt; omega, returned.2⟩
  · have returned := power_collision_positive_return permutation v j.val i.val (by omega) equal.symm
    exact ⟨i.val - j.val, returned.1, by have bound := i.isLt; omega, returned.2⟩

theorem positive_return_exact_period (permutation : LabelIso V V) (v : V) (period : Nat)
    (positive : 0 < period) (returns : (permutation.power period).forward v = v) :
    ∃ exactPeriod, exactPeriod ≤ period ∧ ExactPermutationPeriod permutation v exactPeriod := by
  induction period using Nat.strongRecOn with
  | ind period ih =>
    classical
    by_cases earlier : ∃ n, 0 < n ∧ n < period ∧ (permutation.power n).forward v = v
    · obtain ⟨n, nPositive, before, returned⟩ := earlier
      obtain ⟨exactPeriod, bounded, exactReturn⟩ := ih n before nPositive returned
      exact ⟨exactPeriod, Nat.le_trans bounded (Nat.le_of_lt before), exactReturn⟩
    · exact ⟨period, Nat.le_refl _, positive, returns,
        fun n nPositive before returned => earlier ⟨n, nPositive, before, returned⟩⟩

theorem finite_permutation_exact_period (vertices : FiniteListing V) (permutation : LabelIso V V) (v : V) :
    ∃ period, period ≤ vertices.elements.length ∧ ExactPermutationPeriod permutation v period := by
  obtain ⟨bound, positive, bounded, returns⟩ := finite_permutation_positive_return vertices permutation v
  obtain ⟨period, below, exactReturn⟩ := positive_return_exact_period permutation v bound positive returns
  exact ⟨period, Nat.le_trans below bounded, exactReturn⟩

theorem exact_period_divides_any_return (permutation : LabelIso V V) (v : V) (period n : Nat)
    (exactReturn : ExactPermutationPeriod permutation v period) (returns : (permutation.power n).forward v = v) :
    period ∣ n := by
  have remainderReturn := (label_power_mod_return permutation v period n exactReturn.2.1).symm.trans returns
  by_cases zero : n % period = 0
  · exact Nat.dvd_of_mod_eq_zero zero
  · exact False.elim (exactReturn.2.2 (n % period) (by omega) (Nat.mod_lt _ exactReturn.1) remainderReturn)

theorem exact_period_forward_iff (permutation : LabelIso V V) (v : V) (period : Nat) :
    ExactPermutationPeriod permutation v period ↔ ExactPermutationPeriod permutation (permutation.forward v) period := by
  constructor
  · intro exactReturn
    refine ⟨exactReturn.1, (label_power_commutes permutation period v).trans
      (congrArg permutation.forward exactReturn.2.1), ?_⟩
    intro n positive before returned
    exact exactReturn.2.2 n positive before
      (label_iso_injective permutation ((label_power_commutes permutation n v).symm.trans returned))
  · intro exactReturn
    refine ⟨exactReturn.1, label_iso_injective permutation
      ((label_power_commutes permutation period v).symm.trans exactReturn.2.1), ?_⟩
    intro n positive before returned
    exact exactReturn.2.2 n positive before ((label_power_commutes permutation n v).trans
      (congrArg permutation.forward returned))

theorem exact_period_constant_on_orbit (permutation : LabelIso V V) (a b : V) (period : Nat)
    (same : SamePermutationOrbit permutation a b) :
    ExactPermutationPeriod permutation a period ↔ ExactPermutationPeriod permutation b period :=
  invariant_predicate_constant_on_orbit
    ⟨fun v => ExactPermutationPeriod permutation v period, fun v => exact_period_forward_iff permutation v period⟩ same

end ReducibleFlow.Formal

