module
public import PointedRootReachProfileProducts

@[expose] public section

/-! Complete outer rooted-reach graph/count/profile identity: the full
pointed-discrete X unrestricted GGF coefficient is the whole graph class. -/
namespace ReducibleFlow.Formal
variable {V : Type}

noncomputable def pointedRootReachProfileClassCell (loops : Bool) (profile : NumericCycleProfile) : Int :=
  (arithmeticCycleClassWeight profile : Int) * (actualPointedRootReachProfileCount loops profile : Int)

theorem pointed_root_reach_profile_whole_permutation_sum (vertices : FiniteListing V) (loops : Bool)
    (output : CyclePartition vertices.elements.length) :
    ((sccSourcePermutationCutListing vertices).elements.map (fun data =>
      @ite Int (PermutationOrbitInventory vertices data.fst = output.val) (Classical.propDecidable _)
        (pointedRootReachPermutationCutWeight vertices loops data) 0)).sum =
      ((labelIsoListing vertices).elements.map (fun permutation =>
        @ite Int (PermutationOrbitInventory vertices permutation = output.val) (Classical.propDecidable _)
          (finiteCardinality ⟨pointedRootReachFixedGraphListing vertices permutation loops⟩ : Int) 0)).sum := by
  classical
  have expanded := weighted_sigma_sum_integer (labelIsoListing vertices)
    (invariantPredicateListing vertices)
    (fun data : SccSourcePermutationCut V =>
      if PermutationOrbitInventory vertices data.fst = output.val then pointedRootReachPermutationCutWeight vertices loops data else 0)
  refine expanded.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro permutation _
  by_cases hit : PermutationOrbitInventory vertices permutation = output.val
  · simp only [hit, ite_true]
    exact (pointed_root_reach_whole_signed_subset_product vertices permutation loops).symm
  · simp only [hit, ite_false]
    exact sum_map_zero_integer _

theorem pointed_root_reach_whole_permutation_class_sum (vertices : FiniteListing V) (loops : Bool)
    (output : CyclePartition vertices.elements.length) :
    ((labelIsoListing vertices).elements.map (fun permutation =>
      @ite Int (PermutationOrbitInventory vertices permutation = output.val) (Classical.propDecidable _)
        (finiteCardinality ⟨pointedRootReachFixedGraphListing vertices permutation loops⟩ : Int) 0)).sum =
      pointedRootReachProfileClassCell loops (cyclePartitionNumericProfile vertices.elements.length output) := by
  classical
  let profile := cyclePartitionNumericProfile vertices.elements.length output
  let permutations := tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) output.val
  have filtered := weighted_subtype_sum_integer (labelIsoListing vertices)
    (fun permutation => PermutationOrbitInventory vertices permutation = output.val)
    (fun permutation => (finiteCardinality ⟨pointedRootReachFixedGraphListing vertices permutation loops⟩ : Int))
  have rows := congrArg List.sum (List.map_congr_left (l := permutations.elements)
    (fun permutation _ => congrArg (fun n : Nat => (n : Int)) (pointed_root_reach_whole_profile_count_model vertices permutation.val loops profile permutation.property)))
  refine filtered.symm.trans (rows.trans ?_)
  rw [finite_listing_constant_integer, cardinality_from_listing _ permutations]
  have count := permutation_inventory_weight_of_profile_size vertices profile
    (by rw [cycle_partition_numeric_profile_weight])
  change permutations.elements.length = arithmeticCycleClassWeight profile at count
  rw [count]
  exact Int.mul_comm _ _

theorem pointed_root_reach_whole_profile_count_identity (vertices : FiniteListing V) (loops : Bool)
    (output : CyclePartition vertices.elements.length) :
    ggfProfileConvolution (pointedDiscreteProfileSeries loops) (ggfUnrestrictedProfileSeries loops)
      vertices.elements.length (unrestrictedCycleProfileWord (cyclePartitionNumericProfile vertices.elements.length output)) =
      pointedRootReachProfileClassCell loops (cyclePartitionNumericProfile vertices.elements.length output) :=
  (pointed_root_reach_profile_convolution_actual_population vertices loops output).trans
    ((pointed_root_reach_profile_whole_permutation_sum vertices loops output).trans
      (pointed_root_reach_whole_permutation_class_sum vertices loops output))

end ReducibleFlow.Formal

