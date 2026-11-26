module
public import DegreeEndpointFourPlacementReindex
public import DegreeEndpointRemovedProfileCounts

@[expose] public section

/-! ENTIRE actual normalized frame count on its FOUR supplied numeric
profiles. Existing mandatory-factor theorems supply all masks; original
full source/sink carriers remain in BOTH free cross-matrix exponents. -/
namespace ReducibleFlow.Formal

variable {V : Type} {permutation : LabelIso V V} {entry exit : V}

noncomputable def degreeEndpointFrameProfileContent (loops : Bool)
    (frame : EndpointRegionFrame permutation entry exit) {vertices : FiniteListing V}
    (profiles : EndpointFrameProfiles vertices permutation (endpointFrameUnmark frame)) : Int := by
  classical
  let i := profiles.isolatedProfile
  let a := profiles.regionProfiles.sourceProfile
  let b := profiles.regionProfiles.sinkProfile
  let m := profiles.regionProfiles.middleProfile
  let source := if frame.sourceOnly.val entry then -sccSourceProfileFixedSigned loops (numericCycleProfileRemoveUnit a)
    else sccSourceProfileFixedSigned loops a
  let sink := if frame.sinkOnly.val exit then -sccSourceProfileFixedSigned loops (numericCycleProfileRemoveUnit b)
    else sccSourceProfileFixedSigned loops b
  let isolated := if frame.isolated.val entry then
    if frame.isolated.val exit then
      if exit = entry then (endpointPositiveStrongSetProfileCount loops (numericCycleProfileRemoveUnit i) : Int)
      else (endpointPositiveStrongSetProfileCount loops (numericCycleProfileRemoveUnit (numericCycleProfileRemoveUnit i)) : Int)
    else (endpointPositiveStrongSetProfileCount loops (numericCycleProfileRemoveUnit i) : Int)
    else if frame.isolated.val exit then (endpointPositiveStrongSetProfileCount loops (numericCycleProfileRemoveUnit i) : Int)
    else (endpointPositiveStrongSetProfileCount loops i : Int)
  exact isolated * (source * (sink *
    (2 ^ unrestrictedGraphSourceExponent loops (unrestrictedCycleProfileWord m) : Nat) *
    (2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord m) (unrestrictedCycleProfileWord b) : Nat)) *
    (2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord a)
      (unrestrictedCycleProfileWord (numericCycleProfileSum b m)) : Nat))

theorem degree_endpoint_entire_normalized_frame_profile_content (vertices : FiniteListing V) (loops : Bool)
    (frame : EndpointRegionFrame permutation entry exit)
    (profiles : EndpointFrameProfiles vertices permutation (endpointFrameUnmark frame))
    (entryFixed : permutation.forward entry = entry) (exitFixed : permutation.forward exit = exit) :
    degreeEndpointNormalizedFrameCount (loops := loops) frame vertices entryFixed exitFixed =
      degreeEndpointFrameProfileContent loops frame profiles := by
  classical
  let restVertices := subtypeListing vertices (fun v => ¬ frame.isolated.val v)
  let restPerm := invariantSubsetPermutation permutation (complementInvariantPredicate permutation frame.isolated)
  let source := endpointSinkInSourceComplement permutation frame.isolated frame.sourceOnly
  let sink := endpointSinkInSourceComplement permutation frame.isolated frame.sinkOnly
  let afterSourceVertices := subtypeListing restVertices (fun v => ¬ source.val v)
  let afterSourcePerm := invariantSubsetPermutation restPerm (complementInvariantPredicate restPerm source)
  let afterSourceSink := endpointSinkInSourceComplement restPerm source sink
  let sinkVertices := subtypeListing afterSourceVertices afterSourceSink.val
  let sinkPerm := invariantSubsetPermutation afterSourcePerm afterSourceSink
  let middleVertices := subtypeListing afterSourceVertices (fun v => ¬ afterSourceSink.val v)
  let middlePerm := invariantSubsetPermutation afterSourcePerm (complementInvariantPredicate afterSourcePerm afterSourceSink)
  have sourceModel : degreeEndpointSourceFactorSum (loops := loops) frame vertices =
      if frame.sourceOnly.val entry then
        -sccSourceProfileFixedSigned loops (numericCycleProfileRemoveUnit profiles.regionProfiles.sourceProfile)
      else sccSourceProfileFixedSigned loops profiles.regionProfiles.sourceProfile := by
    by_cases inside : frame.sourceOnly.val entry
    · rw [ite_eq_left inside]
      exact degree_endpoint_source_mandatory_profile frame vertices _ profiles.regionProfiles.sourceInventory inside entryFixed
    · rw [ite_eq_right inside]
      exact degree_endpoint_source_absent_profile frame vertices _ profiles.regionProfiles.sourceInventory inside
  have sinkModel : degreeEndpointSinkFactorSum (loops := loops) frame vertices =
      if frame.sinkOnly.val exit then
        -sccSourceProfileFixedSigned loops (numericCycleProfileRemoveUnit profiles.regionProfiles.sinkProfile)
      else sccSourceProfileFixedSigned loops profiles.regionProfiles.sinkProfile := by
    by_cases inside : frame.sinkOnly.val exit
    · rw [ite_eq_left inside]
      exact degree_endpoint_sink_mandatory_profile frame vertices _ profiles.regionProfiles.sinkInventory inside exitFixed
    · rw [ite_eq_right inside]
      exact degree_endpoint_sink_absent_profile frame vertices _ profiles.regionProfiles.sinkInventory inside
  have isolatedModel : degreeEndpointIsolatedFactorSum (loops := loops) frame vertices =
      if frame.isolated.val entry then
        if frame.isolated.val exit then
          if exit = entry then (endpointPositiveStrongSetProfileCount loops (numericCycleProfileRemoveUnit profiles.isolatedProfile) : Int)
          else (endpointPositiveStrongSetProfileCount loops (numericCycleProfileRemoveUnit (numericCycleProfileRemoveUnit profiles.isolatedProfile)) : Int)
        else (endpointPositiveStrongSetProfileCount loops (numericCycleProfileRemoveUnit profiles.isolatedProfile) : Int)
      else if frame.isolated.val exit then (endpointPositiveStrongSetProfileCount loops (numericCycleProfileRemoveUnit profiles.isolatedProfile) : Int)
      else (endpointPositiveStrongSetProfileCount loops profiles.isolatedProfile : Int) := by
    by_cases first : frame.isolated.val entry
    · rw [ite_eq_left first]
      by_cases last : frame.isolated.val exit
      · rw [ite_eq_left last]
        by_cases same : exit = entry
        · rw [ite_eq_left same]
          exact degree_endpoint_isolated_coincident_atom_profile frame vertices _ profiles.isolatedInventory first same entryFixed
        · rw [ite_eq_right same]
          exact degree_endpoint_isolated_two_ordered_atoms_profile frame vertices _ profiles.isolatedInventory first last entryFixed exitFixed same
      · rw [ite_eq_right last]
        exact degree_endpoint_isolated_entry_atom_profile frame vertices _ profiles.isolatedInventory first last entryFixed
    · rw [ite_eq_right first]
      by_cases last : frame.isolated.val exit
      · rw [ite_eq_left last]
        exact degree_endpoint_isolated_exit_atom_profile frame vertices _ profiles.isolatedInventory last first exitFixed
      · rw [ite_eq_right last]
        exact degree_endpoint_isolated_zero_atoms_profile frame vertices _ profiles.isolatedInventory first last
  have middleModel := congrArg (fun n : Nat => (n : Int))
    (endpoint_unrestricted_profile_native_count middleVertices middlePerm loops profiles.regionProfiles.middleProfile profiles.regionProfiles.middleInventory)
  have middleSinkModel := congrArg (fun n : Nat => (n : Int))
    (endpoint_cross_profile_native_count middleVertices sinkVertices middlePerm sinkPerm
      profiles.regionProfiles.middleProfile profiles.regionProfiles.sinkProfile profiles.regionProfiles.middleInventory profiles.regionProfiles.sinkInventory)
  have sourceRestModel := congrArg (fun n : Nat => (n : Int))
    (endpoint_cross_profile_native_count (subtypeListing restVertices source.val) afterSourceVertices
      (invariantSubsetPermutation restPerm source) afterSourcePerm profiles.regionProfiles.sourceProfile profiles.regionProfiles.restProfile
      profiles.regionProfiles.sourceInventory profiles.regionProfiles.restInventory)
  have restWord := ggf_profile_word_inventory_equal profiles.regionProfiles.restProfile
    (numericCycleProfileSum profiles.regionProfiles.sinkProfile profiles.regionProfiles.middleProfile)
    (endpoint_source_sink_rest_profile_complete_sum restVertices restPerm source sink profiles.regionProfiles)
  rw [← degree_endpoint_entire_frame_count_normalized frame vertices entryFixed exitFixed]
  change degreeEndpointIsolatedFactorSum (loops := loops) frame vertices *
    (degreeEndpointSourceFactorSum (loops := loops) frame vertices *
      (degreeEndpointSinkFactorSum (loops := loops) frame vertices *
        (finiteCardinality ⟨rootedGraphInvariantListing middleVertices (sccSourceLoopFamily loops) middlePerm⟩ : Int) *
        (finiteCardinality ⟨invariantBipartiteEdgeListing middleVertices sinkVertices middlePerm sinkPerm⟩ : Int)) *
      (finiteCardinality ⟨invariantBipartiteEdgeListing (subtypeListing restVertices source.val) afterSourceVertices
        (invariantSubsetPermutation restPerm source) afterSourcePerm⟩ : Int)) = _
  rw [isolatedModel, sourceModel, sinkModel, middleModel, middleSinkModel, sourceRestModel, restWord]
  rfl

noncomputable def degreeEndpointPlacementActualProfileWeight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (frame : EndpointUnmarkedFrame permutation) (data : DegreeEndpointPlacementData frame) : Int :=
  let actual := degreeEndpointFrameMarksToPair (⟨frame, degreeEndpointMarksMerge data⟩ : DegreeEndpointFrameMarkPopulation permutation)
  degreeEndpointFrameProfileContent loops actual.snd (endpointActualFrameProfiles vertices permutation (endpointFrameUnmark actual.snd))

theorem degree_endpoint_placement_entire_actual_profile_weight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (frame : EndpointUnmarkedFrame permutation) (data : DegreeEndpointPlacementData frame) :
    degreeEndpointPlacementNormalizedWeight vertices permutation loops frame data =
      degreeEndpointPlacementActualProfileWeight vertices permutation loops frame data :=
  degree_endpoint_entire_normalized_frame_profile_content vertices loops _ _
    (degreeEndpointMarksMerge data).val.property.1 (degreeEndpointMarksMerge data).val.property.2

theorem degree_source_sink_entire_unpointed_four_placement_profiles (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) :
    (finiteCardinality ⟨degreeSourceSinkPlainFixedGraphListing vertices permutation loops⟩ : Int) =
      ((endpointUnmarkedFrameListing vertices permutation).elements.map (fun frame =>
        ((degreeEndpointPlacementDataListing vertices permutation frame).elements.map
          (degreeEndpointPlacementActualProfileWeight vertices permutation loops frame)).sum)).sum := by
  rw [degree_source_sink_entire_unpointed_four_placements vertices permutation loops]
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  exact congrArg List.sum (List.map_congr_left (l := (degreeEndpointPlacementDataListing vertices permutation frame).elements)
    (fun data _ => degree_endpoint_placement_entire_actual_profile_weight vertices permutation loops frame data))

end ReducibleFlow.Formal

