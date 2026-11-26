module
public import EndpointCiProfileAssociativity

@[expose] public section

/-! Whole actual profile unit laws. The unit selects the ENTIRE carrier;
zero mass is equivalent to the exact full invariant subset, never a prefix. -/
namespace ReducibleFlow.Formal

variable {V : Type}

noncomputable def endpointProfileUnit (profile : NumericCycleProfile) : Int :=
  if numericCycleProfileWeight profile = 0 then 1 else 0

theorem endpoint_profile_unit_inventory_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) : endpointProfileUnit first = endpointProfileUnit second := by
  unfold endpointProfileUnit
  rw [numeric_cycle_profile_weight_invariant first second same]

theorem endpoint_actual_full_marked_profile_inventory (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (actualMarkedNumericProfile vertices permutation (allInvariantPredicate permutation)).multiplicity =
      (actualPermutationNumericProfile vertices permutation).multiplicity := by
  let labels : LabelIso {v // (allInvariantPredicate permutation).val v} V := {
    forward := Subtype.val
    backward := fun v => ⟨v, trivial⟩
    left_inverse := fun _ => Subtype.ext rfl
    right_inverse := fun _ => rfl }
  exact permutation_orbit_inventory_relabel _ _ labels _ _ (fun _ => rfl)

theorem endpoint_ci_actual_finite_right_unit (vertices : FiniteListing V) (permutation : LabelIso V V)
    (value : NumericCycleProfile → Int) (invariant : ∀ a b, a.multiplicity = b.multiplicity → value a = value b) :
    endpointCiProfileProduct value endpointProfileUnit (actualPermutationNumericProfile vertices permutation) =
      value (actualPermutationNumericProfile vertices permutation) := by
  classical
  have grouped := endpoint_actual_selection_profile_sum vertices permutation (fun a b => value a * endpointProfileUnit b) (by
    intro a b c d ab cd
    rw [invariant a b ab, endpoint_profile_unit_inventory_invariant c d cd])
  refine grouped.symm.trans ?_
  have terms : ∀ selected : InvariantPredicate permutation,
      value (actualMarkedNumericProfile vertices permutation selected) * endpointProfileUnit (actualUnmarkedNumericProfile vertices permutation selected) =
        if selected = allInvariantPredicate permutation then value (actualPermutationNumericProfile vertices permutation) else 0 := by
    intro selected
    unfold endpointProfileUnit
    by_cases full : selected = allInvariantPredicate permutation
    · rw [ite_eq_left ((invariant_selection_full_iff_zero_remainder vertices permutation selected).mp full), ite_eq_left full, Int.mul_one]
      subst selected
      exact invariant _ _ (endpoint_actual_full_marked_profile_inventory vertices permutation)
    · rw [ite_eq_right (fun zero => full ((invariant_selection_full_iff_zero_remainder vertices permutation selected).mpr zero)), ite_eq_right full, Int.mul_zero]
  exact (congrArg List.sum (List.map_congr_left (fun selected _ => terms selected))).trans
    (sum_map_single_integer (invariantPredicateListing vertices permutation).nodup _
      ((invariantPredicateListing vertices permutation).complete _) _)

theorem endpoint_ci_whole_profile_right_unit (value : NumericCycleProfile → Int)
    (invariant : ∀ a b, a.multiplicity = b.multiplicity → value a = value b) (profile : NumericCycleProfile) :
    endpointCiProfileProduct value endpointProfileUnit profile = value profile := by
  let vertices := numericCycleProfileVertexListing profile
  let permutation := numericCycleProfilePermutation profile
  have same : (actualPermutationNumericProfile vertices permutation).multiplicity = profile.multiplicity :=
    numeric_cycle_profile_permutation_inventory profile
  have rebased := endpoint_ci_profile_product_inventory_invariant value endpointProfileUnit invariant
    endpoint_profile_unit_inventory_invariant (actualPermutationNumericProfile vertices permutation) profile same
  exact rebased.symm.trans ((endpoint_ci_actual_finite_right_unit vertices permutation value invariant).trans (invariant _ _ same))

theorem endpoint_ci_whole_profile_left_unit (value : NumericCycleProfile → Int)
    (invariant : ∀ a b, a.multiplicity = b.multiplicity → value a = value b) (profile : NumericCycleProfile) :
    endpointCiProfileProduct endpointProfileUnit value profile = value profile :=
  (endpoint_ci_profile_product_commutative _ _ endpoint_profile_unit_inventory_invariant invariant profile).trans
    (endpoint_ci_whole_profile_right_unit value invariant profile)

theorem endpoint_zero_weight_profile_word (profile : NumericCycleProfile) (empty : numericCycleProfileWeight profile = 0) :
    unrestrictedCycleProfileWord profile = [] := by
  let output := endpointProfilePartition 0 profile empty
  exact (ggf_profile_word_inventory_equal (cyclePartitionNumericProfile 0 output) profile (endpoint_profile_partition_inventory 0 profile empty)).symm.trans
    (ggf_actual_empty_profile_word output)

theorem endpoint_ggf_actual_finite_right_unit (vertices : FiniteListing V) (permutation : LabelIso V V)
    (value : NumericCycleProfile → Int) (invariant : ∀ a b, a.multiplicity = b.multiplicity → value a = value b) :
    endpointGgfProfileProduct value endpointProfileUnit (actualPermutationNumericProfile vertices permutation) =
      value (actualPermutationNumericProfile vertices permutation) := by
  classical
  have grouped := endpoint_actual_selection_profile_sum vertices permutation (endpointGgfPairWeight value endpointProfileUnit)
    (fun a b c d ab cd => endpoint_ggf_pair_inventory_invariant value endpointProfileUnit invariant endpoint_profile_unit_inventory_invariant a c b d ab cd)
  refine grouped.symm.trans ?_
  have terms : ∀ selected : InvariantPredicate permutation,
      endpointGgfPairWeight value endpointProfileUnit (actualMarkedNumericProfile vertices permutation selected)
        (actualUnmarkedNumericProfile vertices permutation selected) =
        if selected = allInvariantPredicate permutation then value (actualPermutationNumericProfile vertices permutation) else 0 := by
    intro selected
    unfold endpointGgfPairWeight endpointProfileUnit
    by_cases full : selected = allInvariantPredicate permutation
    · have empty := (invariant_selection_full_iff_zero_remainder vertices permutation selected).mp full
      rw [ite_eq_left empty, Int.mul_one, endpoint_zero_weight_profile_word _ empty]
      have cross : unrestrictedCycleCross (unrestrictedCycleProfileWord (actualMarkedNumericProfile vertices permutation selected)) [] = 0 := by
        unfold unrestrictedCycleCross
        simp only [List.map_nil, List.sum_nil]
        exact sum_map_zero_weights _
      rw [cross, Nat.pow_zero, Int.natCast_one, Int.mul_one, ite_eq_left full]
      subst selected
      exact invariant _ _ (endpoint_actual_full_marked_profile_inventory vertices permutation)
    · rw [ite_eq_right (fun zero => full ((invariant_selection_full_iff_zero_remainder vertices permutation selected).mpr zero)), Int.mul_zero, Int.zero_mul, ite_eq_right full]
  exact (congrArg List.sum (List.map_congr_left (fun selected _ => terms selected))).trans
    (sum_map_single_integer (invariantPredicateListing vertices permutation).nodup _
      ((invariantPredicateListing vertices permutation).complete _) _)

theorem endpoint_ggf_whole_profile_right_unit (value : NumericCycleProfile → Int)
    (invariant : ∀ a b, a.multiplicity = b.multiplicity → value a = value b) (profile : NumericCycleProfile) :
    endpointGgfProfileProduct value endpointProfileUnit profile = value profile := by
  let vertices := numericCycleProfileVertexListing profile
  let permutation := numericCycleProfilePermutation profile
  have same : (actualPermutationNumericProfile vertices permutation).multiplicity = profile.multiplicity :=
    numeric_cycle_profile_permutation_inventory profile
  have rebased := endpoint_ggf_profile_product_inventory_invariant value endpointProfileUnit invariant
    endpoint_profile_unit_inventory_invariant (actualPermutationNumericProfile vertices permutation) profile same
  exact rebased.symm.trans ((endpoint_ggf_actual_finite_right_unit vertices permutation value invariant).trans (invariant _ _ same))

theorem endpoint_ggf_profile_product_commutative (left right : NumericCycleProfile → Int)
    (leftInvariant : ∀ a b, a.multiplicity = b.multiplicity → left a = left b)
    (rightInvariant : ∀ a b, a.multiplicity = b.multiplicity → right a = right b)
    (profile : NumericCycleProfile) : endpointGgfProfileProduct left right profile = endpointGgfProfileProduct right left profile := by
  unfold endpointGgfProfileProduct endpointProfileSelectionSum
  apply weighted_sum_relabel_integer _ _ (numericCycleComplementVectorLabels profile)
  intro vector
  have selected := (numeric_cycle_complement_remainder_profile profile vector).symm
  have remainder := (numeric_cycle_complement_selected_profile profile vector).symm
  change numericCycleSelectionBinomial profile vector * endpointGgfPairWeight left right
    (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector) =
    numericCycleSelectionBinomial profile (numericCycleComplementVector profile vector) * endpointGgfPairWeight right left
      (numericCycleSelectedProfile profile (numericCycleComplementVector profile vector))
      (numericCycleRemainderProfile profile (numericCycleComplementVector profile vector))
  unfold endpointGgfPairWeight
  rw [numeric_cycle_complement_binomial, leftInvariant _ _ selected, rightInvariant _ _ remainder,
    ggf_profile_word_inventory_equal _ _ selected, ggf_profile_word_inventory_equal _ _ remainder, ggf_source_cross_comm]
  simp only [Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]

theorem endpoint_ggf_whole_profile_left_unit (value : NumericCycleProfile → Int)
    (invariant : ∀ a b, a.multiplicity = b.multiplicity → value a = value b) (profile : NumericCycleProfile) :
    endpointGgfProfileProduct endpointProfileUnit value profile = value profile :=
  (endpoint_ggf_profile_product_commutative _ _ endpoint_profile_unit_inventory_invariant invariant profile).trans
    (endpoint_ggf_whole_profile_right_unit value invariant profile)

theorem endpoint_point_profile_unit_zero (profile : NumericCycleProfile) : endpointPointContent endpointProfileUnit profile = 0 := by
  classical
  unfold endpointPointContent endpointProfileUnit
  by_cases empty : numericCycleProfileWeight profile = 0
  · let output := endpointProfilePartition 0 profile empty
    have inventory := endpoint_profile_partition_inventory 0 profile empty
    have zero : profile.multiplicity 1 = 0 := (congrFun inventory 1).symm.trans (output.property.2.1 1 (by omega))
    rw [ite_eq_left empty, zero, Int.natCast_zero, Int.mul_zero]
  · rw [ite_eq_right empty, Int.zero_mul]

theorem endpoint_distinct_point_profile_unit_zero (profile : NumericCycleProfile) : endpointDistinctPointContent endpointProfileUnit profile = 0 := by
  classical
  unfold endpointDistinctPointContent endpointProfileUnit
  by_cases empty : numericCycleProfileWeight profile = 0
  · let output := endpointProfilePartition 0 profile empty
    have inventory := endpoint_profile_partition_inventory 0 profile empty
    have zero : profile.multiplicity 1 = 0 := (congrFun inventory 1).symm.trans (output.property.2.1 1 (by omega))
    rw [ite_eq_left empty, zero, Nat.zero_mul, Int.natCast_zero, Int.mul_zero]
  · rw [ite_eq_right empty, Int.zero_mul]

end ReducibleFlow.Formal

