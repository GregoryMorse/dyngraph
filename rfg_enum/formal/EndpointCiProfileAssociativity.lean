module
public import EndpointThreeRegionProfiles

@[expose] public section

/-! WHOLE CI associativity from BOTH complete physical three-region
association schedules, with exact actual profile transport and all subsets. -/
namespace ReducibleFlow.Formal

variable {V : Type}

noncomputable def endpointCiContainedWeight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (first second third : NumericCycleProfile → Int) (data : EndpointContainedSelections permutation) : Int :=
  first (actualMarkedNumericProfile (subtypeListing vertices data.fst.val) (invariantSubsetPermutation permutation data.fst) data.snd) *
    second (actualUnmarkedNumericProfile (subtypeListing vertices data.fst.val) (invariantSubsetPermutation permutation data.fst) data.snd) *
    third (actualUnmarkedNumericProfile vertices permutation data.fst)

noncomputable def endpointCiNestedWeight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (first second third : NumericCycleProfile → Int) (data : EndpointNestedDisjointSelections permutation) : Int :=
  first (actualMarkedNumericProfile vertices permutation data.fst) *
    second (actualMarkedNumericProfile (subtypeListing vertices (fun v => ¬ data.fst.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation data.fst)) data.snd) *
    third (actualUnmarkedNumericProfile (subtypeListing vertices (fun v => ¬ data.fst.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation data.fst)) data.snd)

theorem endpoint_ci_complete_contained_product_sum (vertices : FiniteListing V) (permutation : LabelIso V V)
    (first second third : NumericCycleProfile → Int)
    (firstInv : ∀ a b, a.multiplicity = b.multiplicity → first a = first b)
    (secondInv : ∀ a b, a.multiplicity = b.multiplicity → second a = second b)
    (thirdInv : ∀ a b, a.multiplicity = b.multiplicity → third a = third b) :
    endpointCiProfileProduct (endpointCiProfileProduct first second) third (actualPermutationNumericProfile vertices permutation) =
      ((endpointContainedSelectionsListing vertices permutation).elements.map (endpointCiContainedWeight vertices permutation first second third)).sum := by
  have outer := endpoint_actual_selection_profile_sum vertices permutation
    (fun a b => endpointCiProfileProduct first second a * third b) (by
      intro a b c d ab cd
      rw [endpoint_ci_profile_product_inventory_invariant first second firstInv secondInv a b ab, thirdInv c d cd])
  have expanded := weighted_sigma_sum_integer (invariantPredicateListing vertices permutation)
    (fun selected => invariantPredicateListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
    (endpointCiContainedWeight vertices permutation first second third)
  refine outer.symm.trans (Eq.trans ?_ expanded.symm)
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have child := endpoint_actual_selection_profile_sum (subtypeListing vertices selected.val)
    (invariantSubsetPermutation permutation selected) (fun a b => first a * second b) (by
      intro a b c d ab cd
      rw [firstInv a b ab, secondInv c d cd])
  exact (congrArg (fun n : Int => n * third (actualUnmarkedNumericProfile vertices permutation selected)) child.symm).trans
    (sum_map_mul_right_integer _ _ _).symm

theorem endpoint_ci_complete_nested_product_sum (vertices : FiniteListing V) (permutation : LabelIso V V)
    (first second third : NumericCycleProfile → Int)
    (firstInv : ∀ a b, a.multiplicity = b.multiplicity → first a = first b)
    (secondInv : ∀ a b, a.multiplicity = b.multiplicity → second a = second b)
    (thirdInv : ∀ a b, a.multiplicity = b.multiplicity → third a = third b) :
    endpointCiProfileProduct first (endpointCiProfileProduct second third) (actualPermutationNumericProfile vertices permutation) =
      ((endpointNestedDisjointSelectionsListing vertices permutation).elements.map (endpointCiNestedWeight vertices permutation first second third)).sum := by
  have outer := endpoint_actual_selection_profile_sum vertices permutation
    (fun a b => first a * endpointCiProfileProduct second third b) (by
      intro a b c d ab cd
      rw [firstInv a b ab, endpoint_ci_profile_product_inventory_invariant second third secondInv thirdInv c d cd])
  have expanded := weighted_sigma_sum_integer (invariantPredicateListing vertices permutation)
    (fun selected => invariantPredicateListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))
    (endpointCiNestedWeight vertices permutation first second third)
  refine outer.symm.trans (Eq.trans ?_ expanded.symm)
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have child := endpoint_actual_selection_profile_sum (subtypeListing vertices (fun v => ¬ selected.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) (fun a b => second a * third b) (by
      intro a b c d ab cd
      rw [secondInv a b ab, thirdInv c d cd])
  refine (congrArg (fun n : Int => first (actualMarkedNumericProfile vertices permutation selected) * n) child.symm).trans ?_
  refine (sum_map_mul_left_integer _ _ _).symm.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro inside _
  exact (Int.mul_assoc _ _ _).symm

theorem endpoint_ci_association_schedule_weight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (first second third : NumericCycleProfile → Int)
    (firstInv : ∀ a b, a.multiplicity = b.multiplicity → first a = first b)
    (secondInv : ∀ a b, a.multiplicity = b.multiplicity → second a = second b)
    (thirdInv : ∀ a b, a.multiplicity = b.multiplicity → third a = third b)
    (data : EndpointDisjointSelections permutation) :
    endpointCiContainedWeight vertices permutation first second third (endpointContainedSelectionsSplit data) =
      endpointCiNestedWeight vertices permutation first second third (endpointDisjointSelectionsSplit data) := by
  unfold endpointCiContainedWeight endpointCiNestedWeight
  have firstSame := firstInv _ _ (endpoint_contained_first_profile_inventory vertices permutation data)
  have secondLeft := secondInv _ _ (endpoint_contained_second_profile_inventory vertices permutation data)
  have secondRight := secondInv _ _ (endpoint_nested_second_profile_inventory vertices permutation data)
  have lastSame := thirdInv _ _ (endpoint_nested_last_profile_inventory vertices permutation data)
  rw [firstSame, secondLeft]
  exact (congr (congrArg Int.mul
    (congrArg (fun n : Int => first (actualMarkedNumericProfile vertices permutation data.first) * n) secondRight)) lastSame).symm

theorem endpoint_ci_actual_finite_associativity (vertices : FiniteListing V) (permutation : LabelIso V V)
    (first second third : NumericCycleProfile → Int)
    (firstInv : ∀ a b, a.multiplicity = b.multiplicity → first a = first b)
    (secondInv : ∀ a b, a.multiplicity = b.multiplicity → second a = second b)
    (thirdInv : ∀ a b, a.multiplicity = b.multiplicity → third a = third b) :
    endpointCiProfileProduct (endpointCiProfileProduct first second) third (actualPermutationNumericProfile vertices permutation) =
      endpointCiProfileProduct first (endpointCiProfileProduct second third) (actualPermutationNumericProfile vertices permutation) :=
  (endpoint_ci_complete_contained_product_sum vertices permutation first second third firstInv secondInv thirdInv).trans
    ((endpoint_contained_selections_entire_weighted_reindex vertices permutation
      (endpointCiContainedWeight vertices permutation first second third)).symm.trans
      ((congrArg List.sum (List.map_congr_left (fun data _ =>
        endpoint_ci_association_schedule_weight vertices permutation first second third firstInv secondInv thirdInv data))).trans
        ((endpoint_disjoint_selections_entire_weighted_reindex vertices permutation
          (endpointCiNestedWeight vertices permutation first second third)).trans
          (endpoint_ci_complete_nested_product_sum vertices permutation first second third firstInv secondInv thirdInv).symm)))

theorem endpoint_ci_whole_profile_associativity (first second third : NumericCycleProfile → Int)
    (firstInv : ∀ a b, a.multiplicity = b.multiplicity → first a = first b)
    (secondInv : ∀ a b, a.multiplicity = b.multiplicity → second a = second b)
    (thirdInv : ∀ a b, a.multiplicity = b.multiplicity → third a = third b)
    (profile : NumericCycleProfile) :
    endpointCiProfileProduct (endpointCiProfileProduct first second) third profile =
      endpointCiProfileProduct first (endpointCiProfileProduct second third) profile := by
  let vertices := numericCycleProfileVertexListing profile
  let permutation := numericCycleProfilePermutation profile
  have same : (actualPermutationNumericProfile vertices permutation).multiplicity = profile.multiplicity :=
    numeric_cycle_profile_permutation_inventory profile
  have left := endpoint_ci_profile_product_inventory_invariant (endpointCiProfileProduct first second) third
    (endpoint_ci_profile_product_inventory_invariant first second firstInv secondInv) thirdInv
    (actualPermutationNumericProfile vertices permutation) profile same
  have right := endpoint_ci_profile_product_inventory_invariant first (endpointCiProfileProduct second third)
    firstInv (endpoint_ci_profile_product_inventory_invariant second third secondInv thirdInv)
    (actualPermutationNumericProfile vertices permutation) profile same
  exact left.symm.trans ((endpoint_ci_actual_finite_associativity vertices permutation first second third firstInv secondInv thirdInv).trans right)

end ReducibleFlow.Formal

