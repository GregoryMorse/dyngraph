module
public import EndpointFourPlacementComposition
public import PointedDiscreteNativeCounts

@[expose] public section

/-! Actual inverse and pointed-inverse identities on EVERY numeric profile,
from whole graph counts and positive permutation-class cancellation. -/
namespace ReducibleFlow.Formal

theorem endpoint_profile_class_weight_positive (profile : NumericCycleProfile) : 0 < arithmeticCycleClassWeight profile := by
  let vertices := numericCycleProfileVertexListing profile
  let permutation := numericCycleProfilePermutation profile
  let listing := tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) profile.multiplicity
  have count := permutation_inventory_weight_of_profile_size vertices profile (numeric_cycle_profile_vertex_weight profile)
  change listing.elements.length = arithmeticCycleClassWeight profile at count
  have present := listing.complete ⟨permutation, numeric_cycle_profile_permutation_inventory profile⟩
  have positive : 0 < listing.elements.length := List.length_pos_iff.mpr (List.ne_nil_of_mem present)
  omega

theorem endpoint_signed_set_content_inventory_invariant (loops : Bool) (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) :
    endpointSignedSetContent loops first = endpointSignedSetContent loops second :=
  scc_source_profile_fixed_signed_inventory_invariant loops first second same

theorem endpoint_graph_content_inventory_invariant (loops : Bool) (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) : endpointGraphContent loops first = endpointGraphContent loops second := by
  unfold endpointGraphContent
  rw [ggf_profile_word_inventory_equal first second same]

theorem endpoint_point_strong_content_inventory_invariant (loops : Bool) (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) :
    endpointPointContent (fun p => (actualStrongProfileCount loops p : Int)) first =
      endpointPointContent (fun p => (actualStrongProfileCount loops p : Int)) second := by
  unfold endpointPointContent
  dsimp only
  rw [actual_strong_profile_count_invariant loops first second same, congrFun same 1]

theorem endpoint_signed_content_class_series (loops : Bool) :
    endpointClassProfileSeries (endpointSignedSetContent loops) = sccSourceSignedProfileSeries loops := rfl

theorem endpoint_graph_content_class_series (loops : Bool) :
    endpointClassProfileSeries (endpointGraphContent loops) = ggfUnrestrictedProfileSeries loops := by
  funext size part
  unfold endpointClassProfileSeries endpointGraphContent ggfUnrestrictedProfileSeries unrestrictedGraphCICell
  rw [Int.natCast_mul]

theorem endpoint_point_strong_content_class_series (loops : Bool) :
    endpointClassProfileSeries (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int))) =
      actualPointedStrongCiProfileSeries loops := by
  funext size part
  rw [pointed_strong_actual_profile_class_cell]
  unfold endpointClassProfileSeries endpointPointContent pointedStrongProfileFixedCount
  simp only [Int.natCast_mul]

theorem endpoint_ggf_signed_graph_whole_inverse (loops : Bool) (profile : NumericCycleProfile) :
    endpointGgfProfileProduct (endpointSignedSetContent loops) (endpointGraphContent loops) profile =
      if numericCycleProfileWeight profile = 0 then 1 else 0 := by
  classical
  let size := numericCycleProfileWeight profile
  let output := endpointProfilePartition size profile rfl
  let canonical := cyclePartitionNumericProfile size output
  have inventory : canonical.multiplicity = profile.multiplicity := endpoint_profile_partition_inventory size profile rfl
  have same := endpoint_ggf_profile_product_inventory_invariant (endpointSignedSetContent loops) (endpointGraphContent loops)
    (endpoint_signed_set_content_inventory_invariant loops) (endpoint_graph_content_inventory_invariant loops) canonical profile inventory
  have coefficient := endpoint_ggf_whole_selection_model (endpointSignedSetContent loops) (endpointGraphContent loops)
    (endpoint_ggf_pair_inventory_invariant _ _ (endpoint_signed_set_content_inventory_invariant loops)
      (endpoint_graph_content_inventory_invariant loops)) output
  rw [endpoint_signed_content_class_series, endpoint_graph_content_class_series,
    scc_source_complete_profile_inverse_unit_fin] at coefficient
  change (if size = 0 then 1 else 0) = (arithmeticCycleClassWeight canonical : Int) *
    endpointGgfProfileProduct (endpointSignedSetContent loops) (endpointGraphContent loops) canonical at coefficient
  rw [same] at coefficient
  have positive := endpoint_profile_class_weight_positive canonical
  by_cases empty : size = 0
  · have classOne : arithmeticCycleClassWeight canonical = 1 := by
      have converted : ∀ n, n = 0 → ∀ p : CyclePartition n, arithmeticCycleClassWeight (cyclePartitionNumericProfile n p) = 1 := by
        intro n zero
        cases zero
        exact ggf_actual_empty_profile_class
      exact converted size empty output
    rw [ite_eq_left empty, classOne, Int.natCast_one, Int.one_mul] at coefficient
    exact coefficient.symm.trans (ite_eq_left empty).symm
  · rw [ite_eq_right empty] at coefficient
    have zero : endpointGgfProfileProduct (endpointSignedSetContent loops) (endpointGraphContent loops) profile = 0 :=
      Int.eq_of_mul_eq_mul_left (by omega) (coefficient.symm.trans (Int.mul_zero _).symm)
    exact zero.trans (ite_eq_right empty).symm

theorem endpoint_ci_point_strong_signed_whole_inverse (loops : Bool) (profile : NumericCycleProfile) :
    endpointCiProfileProduct (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int)))
      (endpointSignedSetContent loops) profile = -endpointPointContent (endpointSignedSetContent loops) profile := by
  let size := numericCycleProfileWeight profile
  let output := endpointProfilePartition size profile rfl
  let canonical := cyclePartitionNumericProfile size output
  have inventory : canonical.multiplicity = profile.multiplicity := endpoint_profile_partition_inventory size profile rfl
  have productInvariant := endpoint_ci_profile_product_inventory_invariant
    (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int))) (endpointSignedSetContent loops)
    (endpoint_point_strong_content_inventory_invariant loops) (endpoint_signed_set_content_inventory_invariant loops) canonical profile inventory
  have model := endpoint_ci_whole_selection_model
    (endpointPointContent (fun p => (actualStrongProfileCount loops p : Int))) (endpointSignedSetContent loops)
    (by
      intro a b c d ac bd
      rw [endpoint_point_strong_content_inventory_invariant loops a c ac,
        endpoint_signed_set_content_inventory_invariant loops b d bd]) output
  rw [endpoint_point_strong_content_class_series, endpoint_signed_content_class_series] at model
  have population : ciProfileConvolution (actualPointedStrongCiProfileSeries loops) (sccSourceSignedProfileSeries loops)
      size (unrestrictedCycleProfileWord canonical) = pointedDiscreteProfileSignedCell loops canonical := by
    have transfer : ∀ n, (finListing size).elements.length = n → ∀ part : CyclePartition n,
        ciProfileConvolution (actualPointedStrongCiProfileSeries loops) (sccSourceSignedProfileSeries loops) n
          (unrestrictedCycleProfileWord (cyclePartitionNumericProfile n part)) =
          pointedDiscreteProfileSignedCell loops (cyclePartitionNumericProfile n part) := by
      intro n same
      cases same
      exact pointed_discrete_whole_profile_count_identity (finListing size) loops
    exact transfer size (fin_listing_length size) output
  have positive := endpoint_profile_class_weight_positive canonical
  have equality := model.symm.trans population
  change (arithmeticCycleClassWeight canonical : Int) * endpointCiProfileProduct _ _ canonical =
    (arithmeticCycleClassWeight canonical : Int) * pointedDiscreteProfileFixedSigned loops canonical at equality
  have cancelled := Int.eq_of_mul_eq_mul_left (by omega : (arithmeticCycleClassWeight canonical : Int) ≠ 0) equality
  rw [productInvariant] at cancelled
  unfold pointedDiscreteProfileFixedSigned at cancelled
  rw [scc_source_profile_fixed_signed_inventory_invariant loops canonical profile inventory, congrFun inventory 1] at cancelled
  exact cancelled.trans (Int.neg_mul _ _)

theorem endpoint_entire_profile_class_four_placement_count {V : Type} (vertices : FiniteListing V) (loops : Bool)
    (profile : NumericCycleProfile) (size : vertices.elements.length = numericCycleProfileWeight profile) :
    ((tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) profile.multiplicity).elements.map (fun permutation =>
      (finiteCardinality ⟨doublePointedEndpointFixedGraphListing vertices permutation.val loops⟩ : Int))).sum =
      (arithmeticCycleClassWeight profile : Int) *
        (endpointCiProfileProduct (endpointPositiveSetContent loops)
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
            (endpointGgfProfileProduct (endpointSignedSetContent loops) (endpointGraphContent loops))) profile))) :=
  (endpoint_entire_permutation_profile_class_count vertices loops profile size).trans
    (congrArg (fun n : Int => (arithmeticCycleClassWeight profile : Int) * n)
      (endpoint_whole_four_placement_composition loops profile))

end ReducibleFlow.Formal

