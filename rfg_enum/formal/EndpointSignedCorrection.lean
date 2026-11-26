module
public import EndpointProfileProductLinearity

@[expose] public section

/-! The EXACT original doubly-pointed correction from genuine Strong/SET
counts. No ordinary positive Euler or final native-entry model is assumed. -/
namespace ReducibleFlow.Formal

theorem endpoint_point_signed_set_identity (loops : Bool) :
    endpointPointContent (endpointSignedSetContent loops) = fun profile =>
      -endpointCiProfileProduct (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int)))
        (endpointSignedSetContent loops) profile := by
  funext profile
  have inverse := congrArg Neg.neg (endpoint_ci_point_strong_signed_whole_inverse loops profile)
  have opposite : -endpointCiProfileProduct (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int)))
      (endpointSignedSetContent loops) profile = endpointPointContent (endpointSignedSetContent loops) profile := by
    simpa only [Int.neg_neg] using inverse
  exact opposite.symm

theorem endpoint_distinct_point_signed_set_identity (loops : Bool) :
    endpointDistinctPointContent (endpointSignedSetContent loops) = fun profile =>
      -(endpointCiProfileProduct (endpointDistinctPointContent (fun p => (actualStrongProfileCount loops p : Int)))
        (endpointSignedSetContent loops) profile +
        endpointCiProfileProduct (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int)))
          (endpointPointContent (endpointSignedSetContent loops)) profile) := by
  funext profile
  have twice : endpointPointContent (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int))) =
      fun p => endpointDistinctPointContent (fun q => (actualStrongProfileCount loops q : Int)) p +
        endpointPointContent (fun q => (actualStrongProfileCount loops q : Int)) p :=
    funext (endpoint_point_twice_content _)
  have derivative := congrArg (fun content => endpointPointContent content profile) (endpoint_point_signed_set_identity loops)
  rw [endpoint_point_neg_content, endpoint_point_ci_product_law, twice, endpoint_ci_product_add_left,
    endpoint_ci_point_strong_signed_whole_inverse loops profile] at derivative
  have signedTwice := endpoint_point_twice_content (endpointSignedSetContent loops) profile
  omega

theorem endpoint_positive_signed_ci_sandwich (loops : Bool) (value : NumericCycleProfile → Int)
    (invariant : ∀ a b, a.multiplicity = b.multiplicity → value a = value b) (profile : NumericCycleProfile) :
    endpointCiProfileProduct (endpointPositiveSetContent loops)
      (endpointCiProfileProduct value (endpointSignedSetContent loops)) profile = value profile := by
  have unit : endpointCiProfileProduct (endpointSignedSetContent loops) (endpointPositiveSetContent loops) = endpointProfileUnit :=
    funext (endpoint_ci_signed_positive_whole_inverse loops)
  have swapped := endpoint_ci_profile_product_commutative (endpointPositiveSetContent loops)
    (endpointCiProfileProduct value (endpointSignedSetContent loops)) (endpoint_positive_set_content_inventory_invariant loops)
    (endpoint_ci_profile_product_inventory_invariant value _ invariant (endpoint_signed_set_content_inventory_invariant loops)) profile
  have associated := endpoint_ci_whole_profile_associativity value (endpointSignedSetContent loops) (endpointPositiveSetContent loops)
    invariant (endpoint_signed_set_content_inventory_invariant loops) (endpoint_positive_set_content_inventory_invariant loops) profile
  rw [unit] at associated
  exact swapped.trans (associated.trans (endpoint_ci_whole_profile_right_unit value invariant profile))

theorem endpoint_positive_signed_distinct_inverse_convolution (loops : Bool) (profile : NumericCycleProfile) :
    endpointCiProfileProduct (endpointPositiveSetContent loops) (endpointDistinctPointContent (endpointSignedSetContent loops)) profile =
      -endpointDistinctPointContent (fun p => (actualStrongProfileCount loops p : Int)) profile +
        endpointCiProfileProduct (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int)))
          (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int))) profile := by
  have strongInv : ∀ a b : NumericCycleProfile, a.multiplicity = b.multiplicity →
      (actualStrongProfileCount loops a : Int) = (actualStrongProfileCount loops b : Int) :=
    fun a b same => congrArg (fun n : Nat => (n : Int)) (actual_strong_profile_count_invariant loops a b same)
  have pointInv := endpoint_point_strong_content_inventory_invariant loops
  have distinctInv := endpoint_distinct_point_content_inventory_invariant _ strongInv
  have innerNeg : endpointCiProfileProduct (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int)))
      (endpointPointContent (endpointSignedSetContent loops)) = fun p =>
      -endpointCiProfileProduct (endpointPointContent (fun q => (actualStrongProfileCount loops q : Int)))
        (endpointCiProfileProduct (endpointPointContent (fun q => (actualStrongProfileCount loops q : Int))) (endpointSignedSetContent loops)) p := by
    rw [endpoint_point_signed_set_identity]
    exact funext (endpoint_ci_product_neg_right _ _)
  have associated : endpointCiProfileProduct (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int)))
      (endpointCiProfileProduct (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int))) (endpointSignedSetContent loops)) =
      endpointCiProfileProduct
        (endpointCiProfileProduct (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int)))
          (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int)))) (endpointSignedSetContent loops) :=
    funext (fun p => (endpoint_ci_whole_profile_associativity _ _ _ pointInv pointInv
      (endpoint_signed_set_content_inventory_invariant loops) p).symm)
  rw [endpoint_distinct_point_signed_set_identity, endpoint_ci_product_neg_right, endpoint_ci_product_add_right,
    endpoint_positive_signed_ci_sandwich loops _ distinctInv, innerNeg, endpoint_ci_product_neg_right, associated,
    endpoint_positive_signed_ci_sandwich loops _ (endpoint_ci_profile_product_inventory_invariant _ _ pointInv pointInv)]
  omega

theorem endpoint_exact_signed_pointing_correction (loops : Bool) (profile : NumericCycleProfile) :
    2 * endpointCiProfileProduct (endpointPointContent (endpointPositiveSetContent loops))
      (endpointPointContent (endpointSignedSetContent loops)) profile +
      endpointCiProfileProduct (endpointDistinctPointContent (endpointPositiveSetContent loops)) (endpointSignedSetContent loops) profile =
      endpointDistinctPointContent (fun p => (actualStrongProfileCount loops p : Int)) profile -
        endpointCiProfileProduct (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int)))
          (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int))) profile := by
  have unit : endpointCiProfileProduct (endpointPositiveSetContent loops) (endpointSignedSetContent loops) = endpointProfileUnit :=
    funext (endpoint_ci_positive_signed_whole_inverse loops)
  have derivative := endpoint_distinct_point_ci_product_law (endpointPositiveSetContent loops) (endpointSignedSetContent loops) profile
  rw [unit, endpoint_distinct_point_profile_unit_zero, endpoint_positive_signed_distinct_inverse_convolution] at derivative
  omega

noncomputable def endpointDoublyPointedProfileFormula (loops : Bool) (profile : NumericCycleProfile) : Int :=
  endpointDistinctPointContent (fun p => (actualStrongProfileCount loops p : Int)) profile -
    endpointCiProfileProduct (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int)))
      (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int))) profile +
    endpointCiProfileProduct (endpointPositiveSetContent loops)
      (endpointGgfProfileProduct
        (endpointCiProfileProduct (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int))) (endpointSignedSetContent loops))
        (endpointGgfProfileProduct
          (endpointCiProfileProduct (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int))) (endpointSignedSetContent loops))
          (endpointGraphContent loops))) profile

theorem endpoint_whole_doubly_pointed_profile_formula (loops : Bool) (profile : NumericCycleProfile) :
    endpointFourRegionProfileSelectionSum loops profile = endpointDoublyPointedProfileFormula loops profile := by
  have pointed : endpointCiProfileProduct (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int)))
      (endpointSignedSetContent loops) = fun p => -endpointPointContent (endpointSignedSetContent loops) p :=
    funext (endpoint_ci_point_strong_signed_whole_inverse loops)
  have big : endpointGgfProfileProduct
      (endpointCiProfileProduct (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int))) (endpointSignedSetContent loops))
      (endpointGgfProfileProduct
        (endpointCiProfileProduct (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int))) (endpointSignedSetContent loops))
        (endpointGraphContent loops)) =
      endpointGgfProfileProduct (endpointPointContent (endpointSignedSetContent loops))
        (endpointGgfProfileProduct (endpointPointContent (endpointSignedSetContent loops)) (endpointGraphContent loops)) := by
    rw [pointed]
    exact endpoint_two_negative_ggf_factors _ _
  rw [endpoint_whole_four_placement_inverse_reduction, endpoint_exact_signed_pointing_correction, ← big]
  unfold endpointDoublyPointedProfileFormula
  omega

theorem endpoint_entire_doubly_pointed_profile_class_formula {V : Type} (vertices : FiniteListing V) (loops : Bool)
    (profile : NumericCycleProfile) (size : vertices.elements.length = numericCycleProfileWeight profile) :
    ((tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) profile.multiplicity).elements.map (fun permutation =>
      (finiteCardinality ⟨doublePointedEndpointFixedGraphListing vertices permutation.val loops⟩ : Int))).sum =
      (arithmeticCycleClassWeight profile : Int) * endpointDoublyPointedProfileFormula loops profile :=
  (endpoint_entire_permutation_profile_class_count vertices loops profile size).trans
    (congrArg (fun n : Int => (arithmeticCycleClassWeight profile : Int) * n) (endpoint_whole_doubly_pointed_profile_formula loops profile))

end ReducibleFlow.Formal

