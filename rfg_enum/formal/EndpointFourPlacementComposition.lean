module
public import EndpointProfileProductAlgebra

@[expose] public section

/-! Whole endpoint FOUR-placement composition. Positive isolated, signed
source/sink and full unrestricted middle contents retain original meanings. -/
namespace ReducibleFlow.Formal

noncomputable def endpointPositiveSetContent (loops : Bool) (profile : NumericCycleProfile) : Int :=
  endpointPositiveStrongSetProfileCount loops profile

noncomputable def endpointSignedSetContent (loops : Bool) (profile : NumericCycleProfile) : Int :=
  sccSourceProfileFixedSigned loops profile

def endpointGraphContent (loops : Bool) (profile : NumericCycleProfile) : Int :=
  (2 ^ unrestrictedGraphSourceExponent loops (unrestrictedCycleProfileWord profile) : Nat)

def endpointPointContent (value : NumericCycleProfile → Int) (profile : NumericCycleProfile) : Int :=
  value profile * (profile.multiplicity 1 : Nat)

def endpointDistinctPointContent (value : NumericCycleProfile → Int) (profile : NumericCycleProfile) : Int :=
  value profile * (profile.multiplicity 1 * (profile.multiplicity 1 - 1) : Nat)

noncomputable def endpointFourPlacementProductWeight (isolated source sink middle : NumericCycleProfile → Int)
    (i a b m : NumericCycleProfile) : Int :=
  isolated i * source a * sink b * middle m *
    (2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord b) (unrestrictedCycleProfileWord m) : Nat) *
    (2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord a) (unrestrictedCycleProfileWord (numericCycleProfileSum b m)) : Nat)

theorem endpoint_three_selection_product_composition (isolated source sink middle : NumericCycleProfile → Int)
    (profile : NumericCycleProfile) :
    endpointThreeProfileSelectionSum profile (endpointFourPlacementProductWeight isolated source sink middle) =
      endpointCiProfileProduct isolated (endpointGgfProfileProduct source (endpointGgfProfileProduct sink middle)) profile := by
  unfold endpointThreeProfileSelectionSum endpointTwoProfileSelectionSum endpointCiProfileProduct
  apply endpoint_selection_sum_congr
  intro first
  let i := numericCycleSelectedProfile profile first
  let rest := numericCycleRemainderProfile profile first
  have inner : endpointProfileSelectionSum rest (fun a r =>
      endpointProfileSelectionSum r (fun b m => endpointFourPlacementProductWeight isolated source sink middle i a b m)) =
      endpointProfileSelectionSum rest (fun a r => isolated i * endpointGgfPairWeight source (endpointGgfProfileProduct sink middle) a r) := by
    apply endpoint_selection_sum_congr
    intro second
    let a := numericCycleSelectedProfile rest second
    let r := numericCycleRemainderProfile rest second
    have terms : endpointProfileSelectionSum r (fun b m => endpointFourPlacementProductWeight isolated source sink middle i a b m) =
        endpointProfileSelectionSum r (fun b m =>
          (isolated i * source a * (2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord a) (unrestrictedCycleProfileWord r) : Nat)) *
            endpointGgfPairWeight sink middle b m) := by
      apply endpoint_selection_sum_congr
      intro third
      unfold endpointFourPlacementProductWeight endpointGgfPairWeight
      rw [endpoint_selected_remainder_full_word r third]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    refine terms.trans ?_
    rw [endpoint_selection_sum_mul_left]
    change (isolated i * source a * (2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord a) (unrestrictedCycleProfileWord r) : Nat)) *
      endpointGgfProfileProduct sink middle r =
      isolated i * endpointGgfPairWeight source (endpointGgfProfileProduct sink middle) a r
    unfold endpointGgfPairWeight
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  exact inner.trans (endpoint_selection_sum_mul_left rest (isolated i) _)

theorem endpoint_four_profile_weight_placement_expansion (loops : Bool) (i a b m : NumericCycleProfile) :
    endpointFourProfileWeight loops i a b m =
      endpointFourPlacementProductWeight (endpointPositiveSetContent loops) (endpointPointContent (endpointSignedSetContent loops))
        (endpointPointContent (endpointSignedSetContent loops)) (endpointGraphContent loops) i a b m +
      (endpointFourPlacementProductWeight (endpointPointContent (endpointPositiveSetContent loops))
        (endpointPointContent (endpointSignedSetContent loops)) (endpointSignedSetContent loops) (endpointGraphContent loops) i a b m +
      (endpointFourPlacementProductWeight (endpointPointContent (endpointPositiveSetContent loops))
        (endpointSignedSetContent loops) (endpointPointContent (endpointSignedSetContent loops)) (endpointGraphContent loops) i a b m +
      endpointFourPlacementProductWeight (endpointDistinctPointContent (endpointPositiveSetContent loops))
        (endpointSignedSetContent loops) (endpointSignedSetContent loops) (endpointGraphContent loops) i a b m)) := by
  unfold endpointFourProfileWeight endpointSourceSinkProfileFactor endpointFourPlacementProductWeight
    endpointPositiveSetContent endpointSignedSetContent endpointGraphContent endpointPointContent endpointDistinctPointContent
  rw [ggf_source_cross_comm (unrestrictedCycleProfileWord m) (unrestrictedCycleProfileWord b)]
  simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem endpoint_three_selection_sum_add (profile : NumericCycleProfile)
    (first second : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int) :
    endpointThreeProfileSelectionSum profile (fun i a b m => first i a b m + second i a b m) =
      endpointThreeProfileSelectionSum profile first + endpointThreeProfileSelectionSum profile second := by
  unfold endpointThreeProfileSelectionSum endpointTwoProfileSelectionSum endpointProfileSelectionSum
  simp only [Int.mul_add, sum_map_add_integer]

theorem endpoint_whole_four_placement_composition (loops : Bool) (profile : NumericCycleProfile) :
    endpointFourRegionProfileSelectionSum loops profile =
      endpointCiProfileProduct (endpointPositiveSetContent loops)
        (endpointGgfProfileProduct (endpointPointContent (endpointSignedSetContent loops))
          (endpointGgfProfileProduct (endpointPointContent (endpointSignedSetContent loops)) (endpointGraphContent loops))) profile +
      (endpointCiProfileProduct (endpointPointContent (endpointPositiveSetContent loops))
        (endpointGgfProfileProduct (endpointPointContent (endpointSignedSetContent loops))
          (endpointGgfProfileProduct (endpointSignedSetContent loops) (endpointGraphContent loops))) profile +
      (endpointCiProfileProduct (endpointPointContent (endpointPositiveSetContent loops))
        (endpointGgfProfileProduct (endpointSignedSetContent loops)
          (endpointGgfProfileProduct (endpointPointContent (endpointSignedSetContent loops)) (endpointGraphContent loops))) profile +
      endpointCiProfileProduct (endpointDistinctPointContent (endpointPositiveSetContent loops))
        (endpointGgfProfileProduct (endpointSignedSetContent loops)
          (endpointGgfProfileProduct (endpointSignedSetContent loops) (endpointGraphContent loops))) profile)) := by
  change endpointThreeProfileSelectionSum profile (endpointFourProfileWeight loops) = _
  have expanded : endpointThreeProfileSelectionSum profile (endpointFourProfileWeight loops) =
      endpointThreeProfileSelectionSum profile (fun i a b m =>
        endpointFourPlacementProductWeight (endpointPositiveSetContent loops) (endpointPointContent (endpointSignedSetContent loops))
          (endpointPointContent (endpointSignedSetContent loops)) (endpointGraphContent loops) i a b m +
        (endpointFourPlacementProductWeight (endpointPointContent (endpointPositiveSetContent loops))
          (endpointPointContent (endpointSignedSetContent loops)) (endpointSignedSetContent loops) (endpointGraphContent loops) i a b m +
        (endpointFourPlacementProductWeight (endpointPointContent (endpointPositiveSetContent loops))
          (endpointSignedSetContent loops) (endpointPointContent (endpointSignedSetContent loops)) (endpointGraphContent loops) i a b m +
        endpointFourPlacementProductWeight (endpointDistinctPointContent (endpointPositiveSetContent loops))
          (endpointSignedSetContent loops) (endpointSignedSetContent loops) (endpointGraphContent loops) i a b m))) := by
    unfold endpointThreeProfileSelectionSum endpointTwoProfileSelectionSum
    apply endpoint_selection_sum_congr
    intro first
    apply endpoint_selection_sum_congr
    intro second
    apply endpoint_selection_sum_congr
    intro third
    exact endpoint_four_profile_weight_placement_expansion loops _ _ _ _
  refine expanded.trans ?_
  rw [endpoint_three_selection_sum_add, endpoint_three_selection_sum_add, endpoint_three_selection_sum_add]
  rw [endpoint_three_selection_product_composition, endpoint_three_selection_product_composition,
    endpoint_three_selection_product_composition, endpoint_three_selection_product_composition]

end ReducibleFlow.Formal

