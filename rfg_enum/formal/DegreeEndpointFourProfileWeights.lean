module
public import DegreeEndpointPlacementNumericWeights

@[expose] public section

/-! Complete original degree-endpoint frame weight. Every physical mark
is summed: source/sink, source/isolated, isolated/sink, TWO distinct ordered
isolated marks, and coincidence ONE. Counts are actual region inventories. -/
namespace ReducibleFlow.Formal

noncomputable def degreeEndpointFourProfileWeight (loops : Bool) (isolated source sink middle : NumericCycleProfile) : Int :=
  let a := source.multiplicity 1
  let b := sink.multiplicity 1
  let c := isolated.multiplicity 1
  let f := degreeEndpointProfileFreeFactor loops source sink middle
  let eA := sccSourceProfileFixedSigned loops source
  let eB := sccSourceProfileFixedSigned loops sink
  let xA := -sccSourceProfileFixedSigned loops (numericCycleProfileRemoveUnit source)
  let xB := -sccSourceProfileFixedSigned loops (numericCycleProfileRemoveUnit sink)
  let fi := (endpointPositiveStrongSetProfileCount loops isolated : Int)
  let xI := (endpointPositiveStrongSetProfileCount loops (numericCycleProfileRemoveUnit isolated) : Int)
  let xxI := (endpointPositiveStrongSetProfileCount loops (numericCycleProfileRemoveUnit (numericCycleProfileRemoveUnit isolated)) : Int)
  (fi * xA * xB * f) * (a * b : Nat) +
    ((xI * xA * eB * f) * (a * c : Nat) +
    ((xI * eA * xB * f) * (c * b : Nat) +
    ((xI * eA * eB * f) * (c : Nat) + (xxI * eA * eB * f) * (c * (c - 1) : Nat))))

theorem degree_endpoint_entire_frame_mark_profile_weight {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (frame : EndpointUnmarkedFrame permutation)
    (profiles : EndpointFrameProfiles vertices permutation frame) :
    ((degreeEndpointPlacementDataListing vertices permutation frame).elements.map
      (degreeEndpointPlacementNumericWeight loops frame profiles)).sum =
      degreeEndpointFourProfileWeight loops profiles.isolatedProfile profiles.regionProfiles.sourceProfile
        profiles.regionProfiles.sinkProfile profiles.regionProfiles.middleProfile := by
  classical
  let a := endpointRegionFixedPointListing vertices permutation frame.sourceOnly
  let b := endpointRegionFixedPointListing vertices permutation frame.sinkOnly
  let c := endpointRegionFixedPointListing vertices permutation frame.isolated
  have aSize : a.elements.length = profiles.regionProfiles.sourceProfile.multiplicity 1 :=
    (cardinality_from_listing ⟨a⟩ a).symm.trans ((endpoint_region_fixed_point_whole_count vertices permutation frame.sourceOnly).trans
      (congrFun (endpoint_frame_original_source_profile_inventory vertices permutation frame profiles) 1))
  have bSize : b.elements.length = profiles.regionProfiles.sinkProfile.multiplicity 1 :=
    (cardinality_from_listing ⟨b⟩ b).symm.trans ((endpoint_region_fixed_point_whole_count vertices permutation frame.sinkOnly).trans
      (congrFun (endpoint_frame_original_sink_profile_inventory vertices permutation frame profiles) 1))
  have cSize : c.elements.length = profiles.isolatedProfile.multiplicity 1 :=
    (cardinality_from_listing ⟨c⟩ c).symm.trans ((endpoint_region_fixed_point_whole_count vertices permutation frame.isolated).trans
      (congrFun profiles.isolatedInventory 1))
  let free := degreeEndpointProfileFreeFactor loops profiles.regionProfiles.sourceProfile profiles.regionProfiles.sinkProfile profiles.regionProfiles.middleProfile
  let rest := sccSourceProfileFixedSigned loops profiles.regionProfiles.sourceProfile * sccSourceProfileFixedSigned loops profiles.regionProfiles.sinkProfile * free
  let one := (endpointPositiveStrongSetProfileCount loops (numericCycleProfileRemoveUnit profiles.isolatedProfile) : Int)
  let two := (endpointPositiveStrongSetProfileCount loops (numericCycleProfileRemoveUnit (numericCycleProfileRemoveUnit profiles.isolatedProfile)) : Int)
  have paired : ((degreePermutationFixedPairListing (subtypeListing vertices frame.isolated.val)
      (invariantSubsetPermutation permutation frame.isolated)).elements.map (fun pair =>
        (if pair.val.snd = pair.val.fst then one else two) * rest)).sum =
      (one * (profiles.isolatedProfile.multiplicity 1 : Int) +
        two * (profiles.isolatedProfile.multiplicity 1 * (profiles.isolatedProfile.multiplicity 1 - 1) : Nat)) * rest := by
    have choices : ∀ pair : DegreePermutationFixedPair (invariantSubsetPermutation permutation frame.isolated),
        (if pair.val.snd = pair.val.fst then one else two) =
          @ite Int (pair.val.snd = pair.val.fst) (Classical.propDecidable _) one two := by
      intro pair
      by_cases same : pair.val.snd = pair.val.fst <;> simp only [same, ite_true, ite_false]
    rw [sum_map_mul_right_integer, congrArg List.sum (List.map_congr_left (fun pair _ => choices pair)),
      degree_fixed_pair_entire_one_two_weight (subtypeListing vertices frame.isolated.val)
        (invariantSubsetPermutation permutation frame.isolated) one two, congrFun profiles.isolatedInventory 1]
  have normalized : ∀ pair : DegreePermutationFixedPair (invariantSubsetPermutation permutation frame.isolated),
      degreeEndpointPlacementNumericWeight loops frame profiles (.inr (.inr (.inr pair))) =
        (if pair.val.snd = pair.val.fst then one else two) * rest := by
    intro pair
    dsimp only [degreeEndpointPlacementNumericWeight, one, two, rest, free]
    simp only [Int.mul_assoc]
  unfold degreeEndpointPlacementDataListing
  simp only [sumListing, List.map_append, List.sum_append, List.map_map]
  change ((productListing a b).elements.map (fun data => degreeEndpointPlacementNumericWeight loops frame profiles (.inl data))).sum +
    (((productListing a c).elements.map (fun data => degreeEndpointPlacementNumericWeight loops frame profiles (.inr (.inl data)))).sum +
    (((productListing c b).elements.map (fun data => degreeEndpointPlacementNumericWeight loops frame profiles (.inr (.inr (.inl data))))).sum +
    ((degreePermutationFixedPairListing (subtypeListing vertices frame.isolated.val) (invariantSubsetPermutation permutation frame.isolated)).elements.map
      (fun pair => degreeEndpointPlacementNumericWeight loops frame profiles (.inr (.inr (.inr pair))))).sum)) = _
  rw [congrArg List.sum (List.map_congr_left (fun pair _ => normalized pair)), paired]
  dsimp only [degreeEndpointPlacementNumericWeight]
  rw [finite_listing_constant_integer (productListing a b), finite_listing_constant_integer (productListing a c),
    finite_listing_constant_integer (productListing c b),
    cardinality_from_listing ⟨productListing a b⟩ (productListing a b),
    cardinality_from_listing ⟨productListing a c⟩ (productListing a c),
    cardinality_from_listing ⟨productListing c b⟩ (productListing c b),
    show (productListing a b).elements.length = a.elements.length * b.elements.length from listProduct_length _ _,
    show (productListing a c).elements.length = a.elements.length * c.elements.length from listProduct_length _ _,
    show (productListing c b).elements.length = c.elements.length * b.elements.length from listProduct_length _ _]
  rw [aSize, bSize, cSize]
  unfold degreeEndpointFourProfileWeight
  dsimp only [one, two, rest, free]
  simp only [Int.mul_add, Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem degree_source_sink_entire_unpointed_four_profile_frames {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) :
    (finiteCardinality ⟨degreeSourceSinkPlainFixedGraphListing vertices permutation loops⟩ : Int) =
      ((endpointUnmarkedFrameListing vertices permutation).elements.map (fun frame =>
        degreeEndpointFourProfileWeight loops (endpointActualFrameProfiles vertices permutation frame).isolatedProfile
          (endpointActualFrameProfiles vertices permutation frame).regionProfiles.sourceProfile
          (endpointActualFrameProfiles vertices permutation frame).regionProfiles.sinkProfile
          (endpointActualFrameProfiles vertices permutation frame).regionProfiles.middleProfile)).sum := by
  rw [degree_source_sink_entire_unpointed_numeric_placements vertices permutation loops]
  exact congrArg List.sum (List.map_congr_left (l := (endpointUnmarkedFrameListing vertices permutation).elements)
    (fun frame _ => degree_endpoint_entire_frame_mark_profile_weight vertices permutation loops frame _))

end ReducibleFlow.Formal

