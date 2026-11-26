module
public import EndpointProfileSelectionSums

@[expose] public section

/-! ENTIRE literal endpoint fixed counts and permutation-profile classes
are the complete three-stage binomial cycle-selection sums. Actual endpoint
weights instantiate every invariance premise; no conditional certificate. -/
namespace ReducibleFlow.Formal

variable {V : Type}

theorem endpoint_whole_actual_sink_cycle_selection (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (isolated source : NumericCycleProfile) :
    ((invariantPredicateListing vertices permutation).elements.map (fun sink =>
      endpointFourProfileWeight loops isolated source (actualMarkedNumericProfile vertices permutation sink)
        (actualUnmarkedNumericProfile vertices permutation sink))).sum =
      endpointSinkProfileSelectionSum loops isolated source (actualPermutationNumericProfile vertices permutation) :=
  endpoint_actual_selection_profile_sum vertices permutation _
    (fun a b c d ab cd => endpoint_four_profile_weight_inventory_invariant loops isolated isolated source source a b c d rfl rfl ab cd)

noncomputable def endpointActualNestedSourceSinkWeight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (isolated : NumericCycleProfile) (data : EndpointNestedDisjointSelections permutation) : Int :=
  let afterSourceVertices := subtypeListing vertices (fun v => ¬ data.fst.val v)
  let afterSourcePermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation data.fst)
  endpointFourProfileWeight loops isolated (actualMarkedNumericProfile vertices permutation data.fst)
    (actualMarkedNumericProfile afterSourceVertices afterSourcePermutation data.snd)
    (actualUnmarkedNumericProfile afterSourceVertices afterSourcePermutation data.snd)

theorem endpoint_whole_actual_source_sink_cycle_selection (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (isolated : NumericCycleProfile) :
    ((endpointNestedDisjointSelectionsListing vertices permutation).elements.map
      (endpointActualNestedSourceSinkWeight vertices permutation loops isolated)).sum =
      endpointSourceProfileSelectionSum loops isolated (actualPermutationNumericProfile vertices permutation) := by
  have expanded := weighted_sigma_sum_integer (invariantPredicateListing vertices permutation)
    (fun source => invariantPredicateListing (subtypeListing vertices (fun v => ¬ source.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)))
    (endpointActualNestedSourceSinkWeight vertices permutation loops isolated)
  have rows := congrArg List.sum (List.map_congr_left (l := (invariantPredicateListing vertices permutation).elements)
    (fun source _ => endpoint_whole_actual_sink_cycle_selection (subtypeListing vertices (fun v => ¬ source.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)) loops isolated
      (actualMarkedNumericProfile vertices permutation source)))
  exact expanded.trans (rows.trans (endpoint_actual_selection_profile_sum vertices permutation _
    (fun a b c d ab cd => endpoint_sink_profile_selection_inventory_invariant loops isolated isolated a b c d rfl ab cd)))

theorem endpoint_whole_actual_nested_cycle_selection (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    ((endpointNestedInvariantFrameListing vertices permutation).elements.map
      (endpointActualNestedProfileWeight vertices permutation loops)).sum =
      endpointFourRegionProfileSelectionSum loops (actualPermutationNumericProfile vertices permutation) := by
  have expanded := weighted_sigma_sum_integer (invariantPredicateListing vertices permutation)
    (fun isolated => endpointNestedDisjointSelectionsListing (subtypeListing vertices (fun v => ¬ isolated.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation isolated)))
    (endpointActualNestedProfileWeight vertices permutation loops)
  have rows := congrArg List.sum (List.map_congr_left (l := (invariantPredicateListing vertices permutation).elements)
    (fun isolated _ => endpoint_whole_actual_source_sink_cycle_selection (subtypeListing vertices (fun v => ¬ isolated.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation isolated)) loops
      (actualMarkedNumericProfile vertices permutation isolated)))
  exact expanded.trans (rows.trans (endpoint_actual_selection_profile_sum vertices permutation _
    (fun a b c d ab cd => endpoint_source_profile_selection_inventory_invariant loops a b c d ab cd)))

theorem endpoint_whole_distinct_pair_cycle_vector_count (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    (finiteCardinality ⟨doublePointedEndpointFixedGraphListing vertices permutation loops⟩ : Int) =
      endpointFourRegionProfileSelectionSum loops (actualPermutationNumericProfile vertices permutation) :=
  (endpoint_whole_distinct_pair_actual_nested_profiles vertices permutation loops).trans
    (endpoint_whole_actual_nested_cycle_selection vertices permutation loops)

theorem endpoint_whole_distinct_pair_profile_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (profile : NumericCycleProfile) (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    (finiteCardinality ⟨doublePointedEndpointFixedGraphListing vertices permutation loops⟩ : Int) =
      endpointFourRegionProfileSelectionSum loops profile :=
  (endpoint_whole_distinct_pair_cycle_vector_count vertices permutation loops).trans
    (endpoint_four_region_selection_inventory_invariant loops _ _ inventory)

noncomputable def endpointFourRegionProfileCell (loops : Bool) (profile : NumericCycleProfile) : Int :=
  (arithmeticCycleClassWeight profile : Int) * endpointFourRegionProfileSelectionSum loops profile

theorem endpoint_entire_permutation_profile_class_count (vertices : FiniteListing V) (loops : Bool)
    (profile : NumericCycleProfile) (size : vertices.elements.length = numericCycleProfileWeight profile) :
    ((tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) profile.multiplicity).elements.map (fun permutation =>
      (finiteCardinality ⟨doublePointedEndpointFixedGraphListing vertices permutation.val loops⟩ : Int))).sum =
      endpointFourRegionProfileCell loops profile := by
  let permutations := tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) profile.multiplicity
  have rows := congrArg List.sum (List.map_congr_left (l := permutations.elements) (fun permutation _ =>
    endpoint_whole_distinct_pair_profile_count vertices permutation.val loops profile permutation.property))
  refine rows.trans ?_
  rw [finite_listing_constant_integer, cardinality_from_listing _ permutations]
  have count := permutation_inventory_weight_of_profile_size vertices profile size
  change permutations.elements.length = arithmeticCycleClassWeight profile at count
  rw [count]
  exact Int.mul_comm _ _

end ReducibleFlow.Formal

