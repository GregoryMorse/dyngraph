module
public import MarkedShootingStrata
public import ConeLabelCounting
public import RefinedShootingBoundaries

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

theorem marked_shooting_fixed_hit_count (rows : FiniteListing A) (targets : FiniteListing B)
    (required : B → Prop) (d o : Nat) (hit : {hit : A → Prop // selectionSize rows.elements hit = d}) :
    finiteCardinality ⟨sigmaListing (containedSubsetListing rows hit.val o)
      (fun only => fixedIsolatedMatrixListing rows targets required only.val)⟩ =
      Binomial d o * CoverageLiftNumber (rows.elements.length - o)
        (targets.elements.length - selectionSize targets.elements required) (selectionSize targets.elements required) := by
  rw [cardinality_sigma (containedSubsetListing rows hit.val o)
    (fun only => ⟨fixedIsolatedMatrixListing rows targets required only.val⟩)]
  have points := congrArg List.sum (List.map_congr_left
    (l := (containedSubsetListing rows hit.val o).elements) (fun only _ =>
      (show finiteCardinality ⟨fixedIsolatedMatrixListing rows targets required only.val⟩ =
        CoverageLiftNumber (rows.elements.length - o)
          (targets.elements.length - selectionSize targets.elements required)
          (selectionSize targets.elements required) from by
        rw [fixed_isolated_matrix_shooting_count, only.property.2])))
  refine points.trans ?_
  rw [sum_map_constant]
  have length : (containedSubsetListing rows hit.val o).elements.length = Binomial d o := by
    rw [← cardinality_from_listing ⟨containedSubsetListing rows hit.val o⟩ (containedSubsetListing rows hit.val o),
      contained_subset_count, hit.property]
  rw [length]

theorem marked_shooting_stratum_formula (rows : FiniteListing A) (targets : FiniteListing B)
    (required : B → Prop) (d o : Nat) :
    finiteCardinality ⟨markedShootingStratumListing rows targets required d o⟩ =
      Binomial rows.elements.length d * Binomial d o * CoverageLiftNumber (rows.elements.length - o)
        (targets.elements.length - selectionSize targets.elements required) (selectionSize targets.elements required) := by
  rw [marked_shooting_stratum_count rows targets required d o]
  have outer := cardinality_sigma (subsetSizeListing rows d)
    (fun hit => ⟨sigmaListing (containedSubsetListing rows hit.val o)
      (fun only => fixedIsolatedMatrixListing rows targets required only.val)⟩)
    ⟨markedShootingStratumDataListing rows targets required d o⟩
  refine outer.trans ?_
  have points := congrArg List.sum (List.map_congr_left
    (l := (subsetSizeListing rows d).elements)
    (fun hit _ => marked_shooting_fixed_hit_count rows targets required d o hit))
  refine points.trans ?_
  rw [sum_map_constant]
  have length : (subsetSizeListing rows d).elements.length = Binomial rows.elements.length d :=
    (cardinality_from_listing ⟨subsetSizeListing rows d⟩ (subsetSizeListing rows d)).symm.trans
      (finite_subset_size_count rows d)
  rw [length, Nat.mul_assoc]

noncomputable def MarkedShootingNumber (p m r d o : Nat) : Nat :=
  finiteCardinality ⟨markedShootingStratumListing (finListing p)
    (sumListing (finListing r) (finListing m)) MandatoryTarget d o⟩

theorem mandatory_target_selection_size (free : FiniteListing A) (mandatory : FiniteListing B) :
    selectionSize (sumListing free mandatory).elements MandatoryTarget = mandatory.elements.length := by
  have flags : (MandatoryTarget : Sum A B → Prop) = Sum.elim (fun _ => False) (fun _ => True) := by
    funext target
    cases target <;> rfl
  rw [flags, selection_size_marked_sum]
  simp only [selectionSize, decide_false, decide_true]
  rw [List.filter_eq_nil_iff.mpr (fun _ _ => by simp),
    List.filter_eq_self.mpr (fun _ _ => rfl), List.length_nil, Nat.zero_add]

theorem marked_shooting_number_coverage_formula (p m r d o : Nat) :
    MarkedShootingNumber p m r d o = Binomial p d * Binomial d o * CoverageLiftNumber (p - o) r m := by
  unfold MarkedShootingNumber
  rw [marked_shooting_stratum_formula, mandatory_target_selection_size,
    fin_listing_length, fin_listing_length]
  have length : (sumListing (finListing r) (finListing m)).elements.length = r + m := by
    simp only [sumListing, List.length_append, List.length_map, fin_listing_length]
  rw [length, Nat.add_sub_cancel]

def markedShootingKernel (p m r d o : Nat) : Int :=
  (Binomial p d : Int) * (Binomial d o : Int) * refinedShootingKernel (p - o) m r

theorem marked_shooting_kernel_exact (p m r d o : Nat) :
    markedShootingKernel p m r d o = (MarkedShootingNumber p m r d o : Int) := by
  rw [marked_shooting_number_coverage_formula]
  unfold markedShootingKernel
  rw [refined_shooting_kernel_exact, Int.natCast_mul, Int.natCast_mul]

theorem marked_shooting_kernel_nonnegative (p m r d o : Nat) : 0 ≤ markedShootingKernel p m r d o := by
  rw [marked_shooting_kernel_exact]
  omega

theorem marked_shooting_kernel_formula (p m r d o : Nat) :
    markedShootingKernel p m r d o = (Binomial p d : Int) * (Binomial d o : Int) *
      IntPrefixSum (m + 1) (fun v => AlternatingSign (m - v) * (Binomial m v : Int) *
        (((2 ^ (v + r) - 1) ^ (p - o) : Nat) : Int)) := rfl

theorem marked_shooting_kernel_above_bound (p m r d o : Nat) (large : p < d ∨ d < o) :
    markedShootingKernel p m r d o = 0 := by
  unfold markedShootingKernel
  rcases large with hit | only
  · rw [binomial_above p d hit]
    simp
  · rw [binomial_above d o only]
    simp

theorem marked_shooting_kernel_empty : markedShootingKernel 0 0 0 0 0 = 1 := by
  unfold markedShootingKernel
  rw [refined_shooting_kernel_exact, coverage_lift_empty_all]
  rfl

end ReducibleFlow.Formal

