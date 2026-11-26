module
public import EndpointSourceSinkProfiles

@[expose] public section

/-! Every original frame supplies ALL four region profiles and full nested
rest profile. Both point and distinct-pair factors retain original vertices.
The ENTIRE original endpoint count is bound to these actual profile inputs. -/
namespace ReducibleFlow.Formal

variable {V : Type}

structure EndpointFrameProfiles (vertices : FiniteListing V) (permutation : LabelIso V V)
    (frame : EndpointUnmarkedFrame permutation) where
  isolatedProfile : NumericCycleProfile
  regionProfiles : EndpointSourceSinkProfiles (subtypeListing vertices (fun v => ¬ frame.isolated.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation frame.isolated))
    (endpointSinkInSourceComplement permutation frame.isolated frame.sourceOnly)
    (endpointSinkInSourceComplement permutation frame.isolated frame.sinkOnly)
  isolatedInventory : PermutationOrbitInventory (subtypeListing vertices frame.isolated.val)
    (invariantSubsetPermutation permutation frame.isolated) = isolatedProfile.multiplicity

noncomputable def endpointActualFrameProfiles (vertices : FiniteListing V) (permutation : LabelIso V V)
    (frame : EndpointUnmarkedFrame permutation) : EndpointFrameProfiles vertices permutation frame :=
  ⟨actualPermutationNumericProfile (subtypeListing vertices frame.isolated.val) (invariantSubsetPermutation permutation frame.isolated),
    endpointActualSourceSinkProfiles (subtypeListing vertices (fun v => ¬ frame.isolated.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation frame.isolated))
      (endpointSinkInSourceComplement permutation frame.isolated frame.sourceOnly)
      (endpointSinkInSourceComplement permutation frame.isolated frame.sinkOnly), rfl⟩

noncomputable def endpointFrameProfileFactor (loops : Bool) {vertices : FiniteListing V} {permutation : LabelIso V V}
    {frame : EndpointUnmarkedFrame permutation} (profiles : EndpointFrameProfiles vertices permutation frame) : Int :=
  (endpointPositiveStrongSetProfileCount loops profiles.isolatedProfile : Int) *
    endpointSourceSinkProfileFactor loops profiles.regionProfiles.sourceProfile profiles.regionProfiles.sinkProfile
      profiles.regionProfiles.middleProfile profiles.regionProfiles.restProfile

theorem endpoint_frame_independent_profile_factor (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (frame : EndpointUnmarkedFrame permutation) (profiles : EndpointFrameProfiles vertices permutation frame) :
    endpointUnmarkedFrameIndependentCount vertices permutation loops frame = endpointFrameProfileFactor loops profiles := by
  have one := congrArg (fun n : Nat => (n : Int))
    (endpoint_positive_strong_set_profile_count (subtypeListing vertices frame.isolated.val)
      (invariantSubsetPermutation permutation frame.isolated) loops profiles.isolatedProfile profiles.isolatedInventory)
  have rest := endpoint_source_sink_independent_profile_factor (subtypeListing vertices (fun v => ¬ frame.isolated.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation frame.isolated)) loops
    (endpointSinkInSourceComplement permutation frame.isolated frame.sourceOnly)
    (endpointSinkInSourceComplement permutation frame.isolated frame.sinkOnly) profiles.regionProfiles
  exact (congrArg (fun n : Int => n * endpointSourceSinkSignedIndependentCount
    (subtypeListing vertices (fun v => ¬ frame.isolated.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation frame.isolated)) loops
    (endpointSinkInSourceComplement permutation frame.isolated frame.sourceOnly)
    (endpointSinkInSourceComplement permutation frame.isolated frame.sinkOnly)) one).trans
      (congrArg (fun n : Int => (endpointPositiveStrongSetProfileCount loops profiles.isolatedProfile : Int) * n) rest)

theorem endpoint_frame_original_source_profile_inventory (vertices : FiniteListing V) (permutation : LabelIso V V)
    (frame : EndpointUnmarkedFrame permutation) (profiles : EndpointFrameProfiles vertices permutation frame) :
    PermutationOrbitInventory (subtypeListing vertices frame.sourceOnly.val) (invariantSubsetPermutation permutation frame.sourceOnly) =
      profiles.regionProfiles.sourceProfile.multiplicity :=
  (endpoint_nested_complement_inventory vertices permutation frame.isolated frame.sourceOnly
    (fun v isolated source => frame.sourceIsolatedDisjoint v source isolated)).symm.trans profiles.regionProfiles.sourceInventory

theorem endpoint_frame_original_sink_profile_inventory (vertices : FiniteListing V) (permutation : LabelIso V V)
    (frame : EndpointUnmarkedFrame permutation) (profiles : EndpointFrameProfiles vertices permutation frame) :
    PermutationOrbitInventory (subtypeListing vertices frame.sinkOnly.val) (invariantSubsetPermutation permutation frame.sinkOnly) =
      profiles.regionProfiles.sinkProfile.multiplicity :=
  ((endpoint_nested_complement_inventory (subtypeListing vertices (fun v => ¬ frame.isolated.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation frame.isolated))
    (endpointSinkInSourceComplement permutation frame.isolated frame.sourceOnly)
    (endpointSinkInSourceComplement permutation frame.isolated frame.sinkOnly)
    (fun v source sink => frame.sourceSinkDisjoint v.val source sink)).trans
      (endpoint_nested_complement_inventory vertices permutation frame.isolated frame.sinkOnly
        (fun v isolated sink => frame.sinkIsolatedDisjoint v sink isolated))).symm.trans profiles.regionProfiles.sinkInventory

noncomputable def endpointFrameProfileMarkMultiplicity {vertices : FiniteListing V} {permutation : LabelIso V V}
    {frame : EndpointUnmarkedFrame permutation} (profiles : EndpointFrameProfiles vertices permutation frame) : Nat :=
  let a := profiles.regionProfiles.sourceProfile.multiplicity 1
  let b := profiles.regionProfiles.sinkProfile.multiplicity 1
  let c := profiles.isolatedProfile.multiplicity 1
  a * b + (a * c + (c * b + c * (c - 1)))

theorem endpoint_frame_mark_multiplicity_actual_profiles (vertices : FiniteListing V) (permutation : LabelIso V V)
    (frame : EndpointUnmarkedFrame permutation) (profiles : EndpointFrameProfiles vertices permutation frame) :
    endpointFrameMarkMultiplicity vertices permutation frame = endpointFrameProfileMarkMultiplicity profiles := by
  have one := congrArg (fun f : Nat → Nat => f 1) (endpoint_frame_original_source_profile_inventory vertices permutation frame profiles)
  have two := congrArg (fun f : Nat → Nat => f 1) (endpoint_frame_original_sink_profile_inventory vertices permutation frame profiles)
  have isolated := congrArg (fun f : Nat → Nat => f 1) profiles.isolatedInventory
  unfold endpointFrameMarkMultiplicity endpointRegionFixedCount endpointFrameProfileMarkMultiplicity
  rw [one, two, isolated]

theorem endpoint_frame_whole_actual_profile_weight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (frame : EndpointUnmarkedFrame permutation) :
    endpointUnmarkedFrameIndependentCount vertices permutation loops frame * (endpointFrameMarkMultiplicity vertices permutation frame : Int) =
      endpointFrameProfileFactor loops (endpointActualFrameProfiles vertices permutation frame) *
        (endpointFrameProfileMarkMultiplicity (endpointActualFrameProfiles vertices permutation frame) : Int) := by
  have one := endpoint_frame_independent_profile_factor vertices permutation loops frame (endpointActualFrameProfiles vertices permutation frame)
  have two := congrArg (fun n : Nat => (n : Int))
    (endpoint_frame_mark_multiplicity_actual_profiles vertices permutation frame (endpointActualFrameProfiles vertices permutation frame))
  exact (congrArg (fun n : Int => n * (endpointFrameMarkMultiplicity vertices permutation frame : Int)) one).trans
    (congrArg (fun n : Int => endpointFrameProfileFactor loops (endpointActualFrameProfiles vertices permutation frame) * n) two)

theorem endpoint_whole_distinct_pair_actual_profile_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) :
    (finiteCardinality ⟨doublePointedEndpointFixedGraphListing vertices permutation loops⟩ : Int) =
      ((endpointUnmarkedFrameListing vertices permutation).elements.map (fun frame =>
        endpointFrameProfileFactor loops (endpointActualFrameProfiles vertices permutation frame) *
          (endpointFrameProfileMarkMultiplicity (endpointActualFrameProfiles vertices permutation frame) : Int))).sum :=
  (endpoint_whole_distinct_pair_four_placement_count vertices permutation loops).trans
    (congrArg List.sum (List.map_congr_left (l := (endpointUnmarkedFrameListing vertices permutation).elements)
      (fun frame _ => endpoint_frame_whole_actual_profile_weight vertices permutation loops frame)))

theorem endpoint_frame_profile_whole_inventory (vertices : FiniteListing V) (permutation : LabelIso V V)
    (frame : EndpointUnmarkedFrame permutation) (profiles : EndpointFrameProfiles vertices permutation frame) :
    PermutationOrbitInventory vertices permutation =
      (numericCycleProfileSum profiles.isolatedProfile
        (numericCycleProfileSum profiles.regionProfiles.sourceProfile
          (numericCycleProfileSum profiles.regionProfiles.sinkProfile profiles.regionProfiles.middleProfile))).multiplicity := by
  funext length
  have inner := invariant_selection_cycle_inventory_split (subtypeListing vertices (fun v => ¬ frame.isolated.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation frame.isolated))
    (endpointSinkInSourceComplement permutation frame.isolated frame.sourceOnly) length
  rw [profiles.regionProfiles.sourceInventory, profiles.regionProfiles.restInventory] at inner
  have restSum := endpoint_source_sink_rest_profile_complete_sum (subtypeListing vertices (fun v => ¬ frame.isolated.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation frame.isolated))
    (endpointSinkInSourceComplement permutation frame.isolated frame.sourceOnly)
    (endpointSinkInSourceComplement permutation frame.isolated frame.sinkOnly) profiles.regionProfiles
  rw [restSum] at inner
  have outer := invariant_selection_cycle_inventory_split vertices permutation frame.isolated length
  rw [profiles.isolatedInventory, inner] at outer
  exact outer

theorem endpoint_frame_profile_complete_source_column (vertices : FiniteListing V) (permutation : LabelIso V V)
    (frame : EndpointUnmarkedFrame permutation) (profiles : EndpointFrameProfiles vertices permutation frame) :
    sortedMassList (unrestrictedCycleProfileWord profiles.isolatedProfile ++
      sortedMassList (unrestrictedCycleProfileWord profiles.regionProfiles.sourceProfile ++
        sortedMassList (unrestrictedCycleProfileWord profiles.regionProfiles.sinkProfile ++
          unrestrictedCycleProfileWord profiles.regionProfiles.middleProfile))) =
      unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices permutation) := by
  rw [ggf_source_sorted_profile_column, ggf_source_sorted_profile_column, ggf_source_sorted_profile_column]
  exact ggf_profile_word_inventory_equal _ _ (endpoint_frame_profile_whole_inventory vertices permutation frame profiles).symm

end ReducibleFlow.Formal

