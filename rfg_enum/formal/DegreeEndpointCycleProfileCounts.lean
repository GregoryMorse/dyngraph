module
public import DegreeEndpointFourProfileWeights

@[expose] public section

/-! Whole original degree-zero count, ALL physical pairs/frames/profiles.
The complete three-stage cycle-selection sum retains both full gamma
carriers, exact unit removal and ONE coincident/TWO distinct ordered roles. -/
namespace ReducibleFlow.Formal
variable {V : Type}

theorem degree_endpoint_four_profile_weight_inventory_invariant (loops : Bool)
    (i j a d b e m n : NumericCycleProfile)
    (ii : i.multiplicity = j.multiplicity) (aa : a.multiplicity = d.multiplicity)
    (bb : b.multiplicity = e.multiplicity) (mm : m.multiplicity = n.multiplicity) :
    degreeEndpointFourProfileWeight loops i a b m = degreeEndpointFourProfileWeight loops j d e n := by
  have remove := fun (x y : NumericCycleProfile) (same : x.multiplicity = y.multiplicity) =>
    (show (numericCycleProfileRemoveUnit x).multiplicity = (numericCycleProfileRemoveUnit y).multiplicity from
      congrArg (fun inventory => removeOrbitInventory inventory 1) same)
  have fi := endpoint_positive_set_content_inventory_invariant loops i j ii
  have xi := endpoint_positive_set_content_inventory_invariant loops (numericCycleProfileRemoveUnit i) (numericCycleProfileRemoveUnit j) (remove i j ii)
  have xxi := endpoint_positive_set_content_inventory_invariant loops
    (numericCycleProfileRemoveUnit (numericCycleProfileRemoveUnit i)) (numericCycleProfileRemoveUnit (numericCycleProfileRemoveUnit j))
    (remove _ _ (remove i j ii))
  have ea := scc_source_profile_fixed_signed_inventory_invariant loops a d aa
  have eb := scc_source_profile_fixed_signed_inventory_invariant loops b e bb
  have xa := scc_source_profile_fixed_signed_inventory_invariant loops (numericCycleProfileRemoveUnit a) (numericCycleProfileRemoveUnit d) (remove a d aa)
  have xb := scc_source_profile_fixed_signed_inventory_invariant loops (numericCycleProfileRemoveUnit b) (numericCycleProfileRemoveUnit e) (remove b e bb)
  have sumSame : (numericCycleProfileSum b m).multiplicity = (numericCycleProfileSum e n).multiplicity := by
    funext length
    exact (congrArg (fun value => value + m.multiplicity length) (congrFun bb length)).trans
      (congrArg (fun value => e.multiplicity length + value) (congrFun mm length))
  have free : degreeEndpointProfileFreeFactor loops a b m = degreeEndpointProfileFreeFactor loops d e n := by
    unfold degreeEndpointProfileFreeFactor
    rw [ggf_profile_word_inventory_equal a d aa, ggf_profile_word_inventory_equal b e bb,
      ggf_profile_word_inventory_equal m n mm, ggf_profile_word_inventory_equal _ _ sumSame]
  change (endpointPositiveStrongSetProfileCount loops i : Int) = (endpointPositiveStrongSetProfileCount loops j : Int) at fi
  change (endpointPositiveStrongSetProfileCount loops (numericCycleProfileRemoveUnit i) : Int) =
    (endpointPositiveStrongSetProfileCount loops (numericCycleProfileRemoveUnit j) : Int) at xi
  change (endpointPositiveStrongSetProfileCount loops (numericCycleProfileRemoveUnit (numericCycleProfileRemoveUnit i)) : Int) =
    (endpointPositiveStrongSetProfileCount loops (numericCycleProfileRemoveUnit (numericCycleProfileRemoveUnit j)) : Int) at xxi
  unfold degreeEndpointFourProfileWeight
  rw [fi, xi, xxi, ea, eb, xa, xb, free, congrFun aa 1, congrFun bb 1, congrFun ii 1]

noncomputable def degreeEndpointSinkProfileSelectionSum (loops : Bool) (isolated source rest : NumericCycleProfile) : Int :=
  endpointProfileSelectionSum rest (fun sink middle => degreeEndpointFourProfileWeight loops isolated source sink middle)

theorem degree_endpoint_sink_profile_selection_inventory_invariant (loops : Bool)
    (firstIsolated secondIsolated firstSource secondSource firstRest secondRest : NumericCycleProfile)
    (isolatedSame : firstIsolated.multiplicity = secondIsolated.multiplicity)
    (sourceSame : firstSource.multiplicity = secondSource.multiplicity)
    (restSame : firstRest.multiplicity = secondRest.multiplicity) :
    degreeEndpointSinkProfileSelectionSum loops firstIsolated firstSource firstRest =
      degreeEndpointSinkProfileSelectionSum loops secondIsolated secondSource secondRest :=
  endpoint_profile_selection_sum_compare firstRest secondRest restSame _ _
    (fun a b c d ab cd => degree_endpoint_four_profile_weight_inventory_invariant loops firstIsolated firstIsolated firstSource firstSource a b c d rfl rfl ab cd)
    (fun a b c d ab cd => degree_endpoint_four_profile_weight_inventory_invariant loops secondIsolated secondIsolated secondSource secondSource a b c d rfl rfl ab cd)
    (fun a b c d ab cd => degree_endpoint_four_profile_weight_inventory_invariant loops firstIsolated secondIsolated firstSource secondSource a b c d isolatedSame sourceSame ab cd)

noncomputable def degreeEndpointSourceProfileSelectionSum (loops : Bool) (isolated rest : NumericCycleProfile) : Int :=
  endpointProfileSelectionSum rest (fun source remainder => degreeEndpointSinkProfileSelectionSum loops isolated source remainder)

theorem degree_endpoint_source_profile_selection_inventory_invariant (loops : Bool)
    (firstIsolated secondIsolated firstRest secondRest : NumericCycleProfile)
    (isolatedSame : firstIsolated.multiplicity = secondIsolated.multiplicity)
    (restSame : firstRest.multiplicity = secondRest.multiplicity) :
    degreeEndpointSourceProfileSelectionSum loops firstIsolated firstRest = degreeEndpointSourceProfileSelectionSum loops secondIsolated secondRest :=
  endpoint_profile_selection_sum_compare firstRest secondRest restSame _ _
    (fun a b c d ab cd => degree_endpoint_sink_profile_selection_inventory_invariant loops firstIsolated firstIsolated a b c d rfl ab cd)
    (fun a b c d ab cd => degree_endpoint_sink_profile_selection_inventory_invariant loops secondIsolated secondIsolated a b c d rfl ab cd)
    (fun a b c d ab cd => degree_endpoint_sink_profile_selection_inventory_invariant loops firstIsolated secondIsolated a b c d isolatedSame ab cd)

noncomputable def degreeEndpointFourRegionProfileSelectionSum (loops : Bool) (whole : NumericCycleProfile) : Int :=
  endpointProfileSelectionSum whole (fun isolated rest => degreeEndpointSourceProfileSelectionSum loops isolated rest)

theorem degree_endpoint_four_region_selection_inventory_invariant (loops : Bool) (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) :
    degreeEndpointFourRegionProfileSelectionSum loops first = degreeEndpointFourRegionProfileSelectionSum loops second :=
  endpoint_profile_selection_sum_compare first second same _ _
    (fun a b c d ab cd => degree_endpoint_source_profile_selection_inventory_invariant loops a b c d ab cd)
    (fun a b c d ab cd => degree_endpoint_source_profile_selection_inventory_invariant loops a b c d ab cd)
    (fun a b c d ab cd => degree_endpoint_source_profile_selection_inventory_invariant loops a b c d ab cd)

noncomputable def degreeEndpointActualNestedProfileWeight {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (data : EndpointNestedInvariantFrame permutation) : Int :=
  let restVertices := subtypeListing vertices (fun v => ¬ data.fst.val v)
  let restPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation data.fst)
  let afterSourceVertices := subtypeListing restVertices (fun v => ¬ data.snd.fst.val v)
  let afterSourcePermutation := invariantSubsetPermutation restPermutation (complementInvariantPredicate restPermutation data.snd.fst)
  degreeEndpointFourProfileWeight loops (actualMarkedNumericProfile vertices permutation data.fst)
    (actualMarkedNumericProfile restVertices restPermutation data.snd.fst)
    (actualMarkedNumericProfile afterSourceVertices afterSourcePermutation data.snd.snd)
    (actualUnmarkedNumericProfile afterSourceVertices afterSourcePermutation data.snd.snd)


theorem degree_endpoint_frame_actual_nested_profile_weight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (frame : EndpointUnmarkedFrame permutation) :
    degreeEndpointFourProfileWeight loops (endpointActualFrameProfiles vertices permutation frame).isolatedProfile
      (endpointActualFrameProfiles vertices permutation frame).regionProfiles.sourceProfile
      (endpointActualFrameProfiles vertices permutation frame).regionProfiles.sinkProfile
      (endpointActualFrameProfiles vertices permutation frame).regionProfiles.middleProfile =
      degreeEndpointActualNestedProfileWeight vertices permutation loops (endpointNestedFrameSplit frame) := rfl

theorem degree_endpoint_nested_actual_four_profile_weight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (data : EndpointNestedInvariantFrame permutation) :
    degreeEndpointFourProfileWeight loops (endpointActualFrameProfiles vertices permutation (endpointNestedFrameJoin data)).isolatedProfile
      (endpointActualFrameProfiles vertices permutation (endpointNestedFrameJoin data)).regionProfiles.sourceProfile
      (endpointActualFrameProfiles vertices permutation (endpointNestedFrameJoin data)).regionProfiles.sinkProfile
      (endpointActualFrameProfiles vertices permutation (endpointNestedFrameJoin data)).regionProfiles.middleProfile =
      degreeEndpointActualNestedProfileWeight vertices permutation loops data :=
  (degree_endpoint_frame_actual_nested_profile_weight vertices permutation loops (endpointNestedFrameJoin data)).trans
    (congrArg (degreeEndpointActualNestedProfileWeight vertices permutation loops) (endpoint_nested_frame_split_join data))

theorem degree_source_sink_entire_actual_nested_profiles (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) :
    (finiteCardinality ⟨degreeSourceSinkPlainFixedGraphListing vertices permutation loops⟩ : Int) =
      ((endpointNestedInvariantFrameListing vertices permutation).elements.map
        (degreeEndpointActualNestedProfileWeight vertices permutation loops)).sum := by
  rw [degree_source_sink_entire_unpointed_four_profile_frames vertices permutation loops,
    endpoint_entire_nested_frame_weighted_reindex vertices permutation]
  exact congrArg List.sum (List.map_congr_left (l := (endpointNestedInvariantFrameListing vertices permutation).elements)
    (fun data _ => degree_endpoint_nested_actual_four_profile_weight vertices permutation loops data))

theorem degree_endpoint_whole_actual_sink_cycle_selection (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (isolated source : NumericCycleProfile) :
    ((invariantPredicateListing vertices permutation).elements.map (fun sink =>
      degreeEndpointFourProfileWeight loops isolated source (actualMarkedNumericProfile vertices permutation sink)
        (actualUnmarkedNumericProfile vertices permutation sink))).sum =
      degreeEndpointSinkProfileSelectionSum loops isolated source (actualPermutationNumericProfile vertices permutation) :=
  endpoint_actual_selection_profile_sum vertices permutation _
    (fun a b c d ab cd => degree_endpoint_four_profile_weight_inventory_invariant loops isolated isolated source source a b c d rfl rfl ab cd)

noncomputable def degreeEndpointActualNestedSourceSinkWeight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (isolated : NumericCycleProfile) (data : EndpointNestedDisjointSelections permutation) : Int :=
  let afterSourceVertices := subtypeListing vertices (fun v => ¬ data.fst.val v)
  let afterSourcePermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation data.fst)
  degreeEndpointFourProfileWeight loops isolated (actualMarkedNumericProfile vertices permutation data.fst)
    (actualMarkedNumericProfile afterSourceVertices afterSourcePermutation data.snd)
    (actualUnmarkedNumericProfile afterSourceVertices afterSourcePermutation data.snd)

theorem degree_endpoint_whole_actual_source_sink_cycle_selection (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (isolated : NumericCycleProfile) :
    ((endpointNestedDisjointSelectionsListing vertices permutation).elements.map
      (degreeEndpointActualNestedSourceSinkWeight vertices permutation loops isolated)).sum =
      degreeEndpointSourceProfileSelectionSum loops isolated (actualPermutationNumericProfile vertices permutation) := by
  have expanded := weighted_sigma_sum_integer (invariantPredicateListing vertices permutation)
    (fun source => invariantPredicateListing (subtypeListing vertices (fun v => ¬ source.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)))
    (degreeEndpointActualNestedSourceSinkWeight vertices permutation loops isolated)
  have rows := congrArg List.sum (List.map_congr_left (l := (invariantPredicateListing vertices permutation).elements)
    (fun source _ => degree_endpoint_whole_actual_sink_cycle_selection (subtypeListing vertices (fun v => ¬ source.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)) loops isolated
      (actualMarkedNumericProfile vertices permutation source)))
  exact expanded.trans (rows.trans (endpoint_actual_selection_profile_sum vertices permutation _
    (fun a b c d ab cd => degree_endpoint_sink_profile_selection_inventory_invariant loops isolated isolated a b c d rfl ab cd)))

theorem degree_endpoint_whole_actual_nested_cycle_selection (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    ((endpointNestedInvariantFrameListing vertices permutation).elements.map
      (degreeEndpointActualNestedProfileWeight vertices permutation loops)).sum =
      degreeEndpointFourRegionProfileSelectionSum loops (actualPermutationNumericProfile vertices permutation) := by
  have expanded := weighted_sigma_sum_integer (invariantPredicateListing vertices permutation)
    (fun isolated => endpointNestedDisjointSelectionsListing (subtypeListing vertices (fun v => ¬ isolated.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation isolated)))
    (degreeEndpointActualNestedProfileWeight vertices permutation loops)
  have rows := congrArg List.sum (List.map_congr_left (l := (invariantPredicateListing vertices permutation).elements)
    (fun isolated _ => degree_endpoint_whole_actual_source_sink_cycle_selection (subtypeListing vertices (fun v => ¬ isolated.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation isolated)) loops
      (actualMarkedNumericProfile vertices permutation isolated)))
  exact expanded.trans (rows.trans (endpoint_actual_selection_profile_sum vertices permutation _
    (fun a b c d ab cd => degree_endpoint_source_profile_selection_inventory_invariant loops a b c d ab cd)))

theorem degree_source_sink_entire_cycle_vector_count (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    (finiteCardinality ⟨degreeSourceSinkPlainFixedGraphListing vertices permutation loops⟩ : Int) =
      degreeEndpointFourRegionProfileSelectionSum loops (actualPermutationNumericProfile vertices permutation) :=
  (degree_source_sink_entire_actual_nested_profiles vertices permutation loops).trans
    (degree_endpoint_whole_actual_nested_cycle_selection vertices permutation loops)

theorem degree_source_sink_entire_profile_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (profile : NumericCycleProfile) (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    (finiteCardinality ⟨degreeSourceSinkPlainFixedGraphListing vertices permutation loops⟩ : Int) =
      degreeEndpointFourRegionProfileSelectionSum loops profile :=
  (degree_source_sink_entire_cycle_vector_count vertices permutation loops).trans
    (degree_endpoint_four_region_selection_inventory_invariant loops _ _ inventory)

noncomputable def degreeEndpointFourRegionProfileCell (loops : Bool) (profile : NumericCycleProfile) : Int :=
  (arithmeticCycleClassWeight profile : Int) * degreeEndpointFourRegionProfileSelectionSum loops profile

theorem degree_source_sink_entire_permutation_profile_class_count (vertices : FiniteListing V) (loops : Bool)
    (profile : NumericCycleProfile) (size : vertices.elements.length = numericCycleProfileWeight profile) :
    ((tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) profile.multiplicity).elements.map (fun permutation =>
      (finiteCardinality ⟨degreeSourceSinkPlainFixedGraphListing vertices permutation.val loops⟩ : Int))).sum =
      degreeEndpointFourRegionProfileCell loops profile := by
  let permutations := tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) profile.multiplicity
  have rows := congrArg List.sum (List.map_congr_left (l := permutations.elements) (fun permutation _ =>
    degree_source_sink_entire_profile_count vertices permutation.val loops profile permutation.property))
  refine rows.trans ?_
  rw [finite_listing_constant_integer, cardinality_from_listing _ permutations]
  have count := permutation_inventory_weight_of_profile_size vertices profile size
  change permutations.elements.length = arithmeticCycleClassWeight profile at count
  rw [count]
  exact Int.mul_comm _ _

end ReducibleFlow.Formal

