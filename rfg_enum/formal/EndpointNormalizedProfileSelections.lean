module
public import EndpointClassBinomialNormalization

@[expose] public section

/-! Complete integer coefficient normalization at ALL three actual nested
cycle-selection stages. Mass binomials and every component permutation-class
weight are preserved; the entire original class count instantiates the model. -/
namespace ReducibleFlow.Formal

noncomputable def endpointNormalizedSelectionSum (profile : NumericCycleProfile)
    (weight : NumericCycleProfile → NumericCycleProfile → Int) : Int :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
    (Binomial (numericCycleProfileWeight profile) (numericCycleProfileWeight (numericCycleSelectedProfile profile selected)) *
      (arithmeticCycleClassWeight (numericCycleSelectedProfile profile selected) *
        arithmeticCycleClassWeight (numericCycleRemainderProfile profile selected)) : Nat) *
      weight (numericCycleSelectedProfile profile selected) (numericCycleRemainderProfile profile selected))).sum

theorem endpoint_whole_selection_class_normalization (profile : NumericCycleProfile)
    (weight : NumericCycleProfile → NumericCycleProfile → Int) :
    (arithmeticCycleClassWeight profile : Int) * endpointProfileSelectionSum profile weight =
      endpointNormalizedSelectionSum profile weight := by
  unfold endpointProfileSelectionSum endpointNormalizedSelectionSum
  rw [← sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact (Int.mul_assoc _ _ _).symm.trans
    (congrArg (fun n : Int => n * weight (numericCycleSelectedProfile profile selected) (numericCycleRemainderProfile profile selected))
      (endpoint_cycle_class_binomial_normalization profile selected))

noncomputable def endpointTwoProfileSelectionSum (profile : NumericCycleProfile)
    (weight : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int) : Int :=
  endpointProfileSelectionSum profile (fun first rest => endpointProfileSelectionSum rest (weight first))

noncomputable def endpointNormalizedTwoSelectionSum (profile : NumericCycleProfile)
    (weight : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int) : Int :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
    (Binomial (numericCycleProfileWeight profile) (numericCycleProfileWeight (numericCycleSelectedProfile profile selected)) *
      arithmeticCycleClassWeight (numericCycleSelectedProfile profile selected) : Nat) *
      endpointNormalizedSelectionSum (numericCycleRemainderProfile profile selected) (weight (numericCycleSelectedProfile profile selected)))).sum

theorem endpoint_whole_two_selection_class_normalization (profile : NumericCycleProfile)
    (weight : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int) :
    (arithmeticCycleClassWeight profile : Int) * endpointTwoProfileSelectionSum profile weight =
      endpointNormalizedTwoSelectionSum profile weight := by
  have outer := endpoint_whole_selection_class_normalization profile
    (fun first rest => endpointProfileSelectionSum rest (weight first))
  refine outer.trans ?_
  unfold endpointNormalizedSelectionSum endpointNormalizedTwoSelectionSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have inner := endpoint_whole_selection_class_normalization (numericCycleRemainderProfile profile selected)
    (weight (numericCycleSelectedProfile profile selected))
  simp only [Int.natCast_mul, Int.mul_assoc]
  exact congrArg (fun n : Int => (Binomial (numericCycleProfileWeight profile)
    (numericCycleProfileWeight (numericCycleSelectedProfile profile selected)) : Nat) *
      ((arithmeticCycleClassWeight (numericCycleSelectedProfile profile selected) : Int) * n)) inner

noncomputable def endpointThreeProfileSelectionSum (profile : NumericCycleProfile)
    (weight : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int) : Int :=
  endpointProfileSelectionSum profile (fun first rest => endpointTwoProfileSelectionSum rest (weight first))

noncomputable def endpointNormalizedThreeSelectionSum (profile : NumericCycleProfile)
    (weight : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int) : Int :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
    (Binomial (numericCycleProfileWeight profile) (numericCycleProfileWeight (numericCycleSelectedProfile profile selected)) *
      arithmeticCycleClassWeight (numericCycleSelectedProfile profile selected) : Nat) *
      endpointNormalizedTwoSelectionSum (numericCycleRemainderProfile profile selected) (weight (numericCycleSelectedProfile profile selected)))).sum

theorem endpoint_whole_three_selection_class_normalization (profile : NumericCycleProfile)
    (weight : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int) :
    (arithmeticCycleClassWeight profile : Int) * endpointThreeProfileSelectionSum profile weight =
      endpointNormalizedThreeSelectionSum profile weight := by
  have outer := endpoint_whole_selection_class_normalization profile
    (fun first rest => endpointTwoProfileSelectionSum rest (weight first))
  refine outer.trans ?_
  unfold endpointNormalizedSelectionSum endpointNormalizedThreeSelectionSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have inner := endpoint_whole_two_selection_class_normalization (numericCycleRemainderProfile profile selected)
    (weight (numericCycleSelectedProfile profile selected))
  simp only [Int.natCast_mul, Int.mul_assoc]
  exact congrArg (fun n : Int => (Binomial (numericCycleProfileWeight profile)
    (numericCycleProfileWeight (numericCycleSelectedProfile profile selected)) : Nat) *
      ((arithmeticCycleClassWeight (numericCycleSelectedProfile profile selected) : Int) * n)) inner

noncomputable def endpointNormalizedFourRegionProfileCell (loops : Bool) (profile : NumericCycleProfile) : Int :=
  endpointNormalizedThreeSelectionSum profile (endpointFourProfileWeight loops)

theorem endpoint_four_region_profile_cell_whole_normalization (loops : Bool) (profile : NumericCycleProfile) :
    endpointFourRegionProfileCell loops profile = endpointNormalizedFourRegionProfileCell loops profile :=
  endpoint_whole_three_selection_class_normalization profile (endpointFourProfileWeight loops)

theorem endpoint_entire_permutation_profile_class_normalized_count {V : Type} (vertices : FiniteListing V) (loops : Bool)
    (profile : NumericCycleProfile) (size : vertices.elements.length = numericCycleProfileWeight profile) :
    ((tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) profile.multiplicity).elements.map (fun permutation =>
      (finiteCardinality ⟨doublePointedEndpointFixedGraphListing vertices permutation.val loops⟩ : Int))).sum =
      endpointNormalizedFourRegionProfileCell loops profile :=
  (endpoint_entire_permutation_profile_class_count vertices loops profile size).trans
    (endpoint_four_region_profile_cell_whole_normalization loops profile)

end ReducibleFlow.Formal

