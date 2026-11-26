module
public import EndpointGgfCrossAdditivity

@[expose] public section

/-! WHOLE GGF associativity from the complete existing physical
three-region maps and ALL three genuine free cross-matrix factors. -/
namespace ReducibleFlow.Formal

variable {V : Type}

noncomputable def endpointGgfContainedCross (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : EndpointContainedSelections permutation) : Nat :=
  2 ^ unrestrictedCycleCross
    (unrestrictedCycleProfileWord (actualMarkedNumericProfile (subtypeListing vertices data.fst.val)
      (invariantSubsetPermutation permutation data.fst) data.snd))
    (unrestrictedCycleProfileWord (actualUnmarkedNumericProfile (subtypeListing vertices data.fst.val)
      (invariantSubsetPermutation permutation data.fst) data.snd)) *
  2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord (actualMarkedNumericProfile vertices permutation data.fst))
    (unrestrictedCycleProfileWord (actualUnmarkedNumericProfile vertices permutation data.fst))

noncomputable def endpointGgfNestedCross (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : EndpointNestedDisjointSelections permutation) : Nat :=
  2 ^ unrestrictedCycleCross
    (unrestrictedCycleProfileWord (actualMarkedNumericProfile (subtypeListing vertices (fun v => ¬ data.fst.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation data.fst)) data.snd))
    (unrestrictedCycleProfileWord (actualUnmarkedNumericProfile (subtypeListing vertices (fun v => ¬ data.fst.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation data.fst)) data.snd)) *
  2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord (actualMarkedNumericProfile vertices permutation data.fst))
    (unrestrictedCycleProfileWord (actualUnmarkedNumericProfile vertices permutation data.fst))

noncomputable def endpointGgfContainedWeight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (first second third : NumericCycleProfile → Int) (data : EndpointContainedSelections permutation) : Int :=
  endpointCiContainedWeight vertices permutation first second third data * endpointGgfContainedCross vertices permutation data

noncomputable def endpointGgfNestedWeight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (first second third : NumericCycleProfile → Int) (data : EndpointNestedDisjointSelections permutation) : Int :=
  endpointCiNestedWeight vertices permutation first second third data * endpointGgfNestedCross vertices permutation data

theorem endpoint_disjoint_three_region_cross_factors (vertices : FiniteListing V) (permutation : LabelIso V V)
    (data : EndpointDisjointSelections permutation) :
    endpointGgfContainedCross vertices permutation (endpointContainedSelectionsSplit data) =
      endpointGgfNestedCross vertices permutation (endpointDisjointSelectionsSplit data) := by
  have firstWord := ggf_profile_word_inventory_equal _ _ (endpoint_contained_first_profile_inventory vertices permutation data)
  have secondLeftWord := ggf_profile_word_inventory_equal _ _ (endpoint_contained_second_profile_inventory vertices permutation data)
  have secondRightWord := ggf_profile_word_inventory_equal _ _ (endpoint_nested_second_profile_inventory vertices permutation data)
  have lastWord := ggf_profile_word_inventory_equal _ _ (endpoint_nested_last_profile_inventory vertices permutation data)
  have unionWord := ggf_profile_word_inventory_equal _ _ (endpoint_disjoint_union_profile_sum_inventory vertices permutation data)
  have remainderWord := ggf_profile_word_inventory_equal _ _ (endpoint_disjoint_remainder_profile_sum_inventory vertices permutation data)
  unfold endpointGgfContainedCross endpointGgfNestedCross
  rw [firstWord, secondLeftWord]
  change 2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord (actualMarkedNumericProfile vertices permutation data.first))
      (unrestrictedCycleProfileWord (actualMarkedNumericProfile vertices permutation data.second)) *
    2 ^ unrestrictedCycleCross
      (unrestrictedCycleProfileWord (actualMarkedNumericProfile vertices permutation (endpointInvariantRegionUnion permutation data.first data.second)))
      (unrestrictedCycleProfileWord (actualUnmarkedNumericProfile vertices permutation (endpointInvariantRegionUnion permutation data.first data.second))) =
    2 ^ unrestrictedCycleCross
      (unrestrictedCycleProfileWord (actualMarkedNumericProfile (subtypeListing vertices (fun v => ¬ data.first.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation data.first)) (endpointDisjointSelectionsSplit data).snd))
      (unrestrictedCycleProfileWord (actualUnmarkedNumericProfile (subtypeListing vertices (fun v => ¬ data.first.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation data.first)) (endpointDisjointSelectionsSplit data).snd)) *
    2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord (actualMarkedNumericProfile vertices permutation data.first))
      (unrestrictedCycleProfileWord (actualUnmarkedNumericProfile vertices permutation data.first))
  rw [secondRightWord, lastWord, unionWord, remainderWord]
  exact endpoint_three_profile_cross_power_associativity _ _ _

theorem endpoint_ggf_complete_contained_product_sum (vertices : FiniteListing V) (permutation : LabelIso V V)
    (first second third : NumericCycleProfile → Int)
    (firstInv : ∀ a b, a.multiplicity = b.multiplicity → first a = first b)
    (secondInv : ∀ a b, a.multiplicity = b.multiplicity → second a = second b)
    (thirdInv : ∀ a b, a.multiplicity = b.multiplicity → third a = third b) :
    endpointGgfProfileProduct (endpointGgfProfileProduct first second) third (actualPermutationNumericProfile vertices permutation) =
      ((endpointContainedSelectionsListing vertices permutation).elements.map (endpointGgfContainedWeight vertices permutation first second third)).sum := by
  have outer := endpoint_actual_selection_profile_sum vertices permutation
    (endpointGgfPairWeight (endpointGgfProfileProduct first second) third) (fun a b c d ab cd =>
      endpoint_ggf_pair_inventory_invariant _ _
        (endpoint_ggf_profile_product_inventory_invariant first second firstInv secondInv) thirdInv a c b d ab cd)
  have expanded := weighted_sigma_sum_integer (invariantPredicateListing vertices permutation)
    (fun selected => invariantPredicateListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
    (endpointGgfContainedWeight vertices permutation first second third)
  refine outer.symm.trans (Eq.trans ?_ expanded.symm)
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have child := endpoint_actual_selection_profile_sum (subtypeListing vertices selected.val)
    (invariantSubsetPermutation permutation selected) (endpointGgfPairWeight first second)
    (fun a b c d ab cd => endpoint_ggf_pair_inventory_invariant first second firstInv secondInv a c b d ab cd)
  have replaced := congrArg (fun n : Int => n * third (actualUnmarkedNumericProfile vertices permutation selected) *
    (2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord (actualMarkedNumericProfile vertices permutation selected))
      (unrestrictedCycleProfileWord (actualUnmarkedNumericProfile vertices permutation selected)) : Nat)) child.symm
  refine replaced.trans ?_
  rw [← sum_map_mul_right_integer, ← sum_map_mul_right_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro inside _
  unfold endpointGgfPairWeight endpointGgfContainedWeight endpointCiContainedWeight endpointGgfContainedCross
  simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem endpoint_ggf_complete_nested_product_sum (vertices : FiniteListing V) (permutation : LabelIso V V)
    (first second third : NumericCycleProfile → Int)
    (firstInv : ∀ a b, a.multiplicity = b.multiplicity → first a = first b)
    (secondInv : ∀ a b, a.multiplicity = b.multiplicity → second a = second b)
    (thirdInv : ∀ a b, a.multiplicity = b.multiplicity → third a = third b) :
    endpointGgfProfileProduct first (endpointGgfProfileProduct second third) (actualPermutationNumericProfile vertices permutation) =
      ((endpointNestedDisjointSelectionsListing vertices permutation).elements.map (endpointGgfNestedWeight vertices permutation first second third)).sum := by
  have outer := endpoint_actual_selection_profile_sum vertices permutation
    (endpointGgfPairWeight first (endpointGgfProfileProduct second third)) (fun a b c d ab cd =>
      endpoint_ggf_pair_inventory_invariant _ _ firstInv
        (endpoint_ggf_profile_product_inventory_invariant second third secondInv thirdInv) a c b d ab cd)
  have expanded := weighted_sigma_sum_integer (invariantPredicateListing vertices permutation)
    (fun selected => invariantPredicateListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))
    (endpointGgfNestedWeight vertices permutation first second third)
  refine outer.symm.trans (Eq.trans ?_ expanded.symm)
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have child := endpoint_actual_selection_profile_sum (subtypeListing vertices (fun v => ¬ selected.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) (endpointGgfPairWeight second third)
    (fun a b c d ab cd => endpoint_ggf_pair_inventory_invariant second third secondInv thirdInv a c b d ab cd)
  have replaced := congrArg (fun n : Int => first (actualMarkedNumericProfile vertices permutation selected) * n *
    (2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord (actualMarkedNumericProfile vertices permutation selected))
      (unrestrictedCycleProfileWord (actualUnmarkedNumericProfile vertices permutation selected)) : Nat)) child.symm
  refine replaced.trans ?_
  rw [← sum_map_mul_left_integer, ← sum_map_mul_right_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro inside _
  unfold endpointGgfPairWeight endpointGgfNestedWeight endpointCiNestedWeight endpointGgfNestedCross
  simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem endpoint_ggf_association_schedule_weight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (first second third : NumericCycleProfile → Int)
    (firstInv : ∀ a b, a.multiplicity = b.multiplicity → first a = first b)
    (secondInv : ∀ a b, a.multiplicity = b.multiplicity → second a = second b)
    (thirdInv : ∀ a b, a.multiplicity = b.multiplicity → third a = third b)
    (data : EndpointDisjointSelections permutation) :
    endpointGgfContainedWeight vertices permutation first second third (endpointContainedSelectionsSplit data) =
      endpointGgfNestedWeight vertices permutation first second third (endpointDisjointSelectionsSplit data) :=
  congr (congrArg Int.mul (endpoint_ci_association_schedule_weight vertices permutation first second third firstInv secondInv thirdInv data))
    (congrArg (fun n : Nat => (n : Int)) (endpoint_disjoint_three_region_cross_factors vertices permutation data))

theorem endpoint_ggf_actual_finite_associativity (vertices : FiniteListing V) (permutation : LabelIso V V)
    (first second third : NumericCycleProfile → Int)
    (firstInv : ∀ a b, a.multiplicity = b.multiplicity → first a = first b)
    (secondInv : ∀ a b, a.multiplicity = b.multiplicity → second a = second b)
    (thirdInv : ∀ a b, a.multiplicity = b.multiplicity → third a = third b) :
    endpointGgfProfileProduct (endpointGgfProfileProduct first second) third (actualPermutationNumericProfile vertices permutation) =
      endpointGgfProfileProduct first (endpointGgfProfileProduct second third) (actualPermutationNumericProfile vertices permutation) :=
  (endpoint_ggf_complete_contained_product_sum vertices permutation first second third firstInv secondInv thirdInv).trans
    ((endpoint_contained_selections_entire_weighted_reindex vertices permutation
      (endpointGgfContainedWeight vertices permutation first second third)).symm.trans
      ((congrArg List.sum (List.map_congr_left (fun data _ =>
        endpoint_ggf_association_schedule_weight vertices permutation first second third firstInv secondInv thirdInv data))).trans
        ((endpoint_disjoint_selections_entire_weighted_reindex vertices permutation
          (endpointGgfNestedWeight vertices permutation first second third)).trans
          (endpoint_ggf_complete_nested_product_sum vertices permutation first second third firstInv secondInv thirdInv).symm)))

theorem endpoint_ggf_whole_profile_associativity (first second third : NumericCycleProfile → Int)
    (firstInv : ∀ a b, a.multiplicity = b.multiplicity → first a = first b)
    (secondInv : ∀ a b, a.multiplicity = b.multiplicity → second a = second b)
    (thirdInv : ∀ a b, a.multiplicity = b.multiplicity → third a = third b)
    (profile : NumericCycleProfile) :
    endpointGgfProfileProduct (endpointGgfProfileProduct first second) third profile =
      endpointGgfProfileProduct first (endpointGgfProfileProduct second third) profile := by
  let vertices := numericCycleProfileVertexListing profile
  let permutation := numericCycleProfilePermutation profile
  have same : (actualPermutationNumericProfile vertices permutation).multiplicity = profile.multiplicity :=
    numeric_cycle_profile_permutation_inventory profile
  have left := endpoint_ggf_profile_product_inventory_invariant (endpointGgfProfileProduct first second) third
    (endpoint_ggf_profile_product_inventory_invariant first second firstInv secondInv) thirdInv
    (actualPermutationNumericProfile vertices permutation) profile same
  have right := endpoint_ggf_profile_product_inventory_invariant first (endpointGgfProfileProduct second third)
    firstInv (endpoint_ggf_profile_product_inventory_invariant second third secondInv thirdInv)
    (actualPermutationNumericProfile vertices permutation) profile same
  exact left.symm.trans ((endpoint_ggf_actual_finite_associativity vertices permutation first second third firstInv secondInv thirdInv).trans right)

end ReducibleFlow.Formal

