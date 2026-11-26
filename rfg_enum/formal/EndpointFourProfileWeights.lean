module
public import EndpointNestedFrameCoordinates
public import EquivariantRootedNumericVectorFormula

@[expose] public section

/-! The complete endpoint weight depends only on the FOUR actual profiles.
It is invariant under bounds and cycle naming and is instantiated against
EVERY original frame and actual nested subset, with FULL sink+middle key. -/
namespace ReducibleFlow.Formal

noncomputable def endpointFourProfileWeight (loops : Bool) (isolated source sink middle : NumericCycleProfile) : Int :=
  let a := source.multiplicity 1
  let b := sink.multiplicity 1
  let c := isolated.multiplicity 1
  (endpointPositiveStrongSetProfileCount loops isolated : Int) *
    endpointSourceSinkProfileFactor loops source sink middle (numericCycleProfileSum sink middle) *
      (a * b + (a * c + (c * b + c * (c - 1))) : Nat)

theorem endpoint_four_profile_weight_inventory_invariant (loops : Bool)
    (firstIsolated secondIsolated firstSource secondSource firstSink secondSink firstMiddle secondMiddle : NumericCycleProfile)
    (isolatedSame : firstIsolated.multiplicity = secondIsolated.multiplicity)
    (sourceSame : firstSource.multiplicity = secondSource.multiplicity)
    (sinkSame : firstSink.multiplicity = secondSink.multiplicity)
    (middleSame : firstMiddle.multiplicity = secondMiddle.multiplicity) :
    endpointFourProfileWeight loops firstIsolated firstSource firstSink firstMiddle =
      endpointFourProfileWeight loops secondIsolated secondSource secondSink secondMiddle := by
  have isolated := endpoint_positive_strong_set_profile_count (numericCycleProfileVertexListing firstIsolated)
    (numericCycleProfilePermutation firstIsolated) loops secondIsolated
    ((numeric_cycle_profile_permutation_inventory firstIsolated).trans isolatedSame)
  change endpointPositiveStrongSetProfileCount loops firstIsolated = endpointPositiveStrongSetProfileCount loops secondIsolated at isolated
  have source := scc_source_profile_fixed_signed_inventory_invariant loops firstSource secondSource sourceSame
  have sink := scc_source_profile_fixed_signed_inventory_invariant loops firstSink secondSink sinkSame
  have sourceWord := ggf_profile_word_inventory_equal firstSource secondSource sourceSame
  have sinkWord := ggf_profile_word_inventory_equal firstSink secondSink sinkSame
  have middleWord := ggf_profile_word_inventory_equal firstMiddle secondMiddle middleSame
  have restSame : (numericCycleProfileSum firstSink firstMiddle).multiplicity =
      (numericCycleProfileSum secondSink secondMiddle).multiplicity := by
    funext length
    exact (congrArg (fun n : Nat => n + firstMiddle.multiplicity length) (congrFun sinkSame length)).trans
      (congrArg (fun n : Nat => secondSink.multiplicity length + n) (congrFun middleSame length))
  have restWord := ggf_profile_word_inventory_equal _ _ restSame
  unfold endpointFourProfileWeight endpointSourceSinkProfileFactor
  change (endpointPositiveStrongSetProfileCount loops firstIsolated : Int) * _ * _ = _
  rw [isolated, source, sink, sourceWord, sinkWord, middleWord, restWord,
    congrFun sourceSame 1, congrFun sinkSame 1, congrFun isolatedSame 1]

theorem endpoint_frame_actual_four_profile_weight {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (frame : EndpointUnmarkedFrame permutation) (profiles : EndpointFrameProfiles vertices permutation frame) :
    endpointFrameProfileFactor loops profiles * (endpointFrameProfileMarkMultiplicity profiles : Int) =
      endpointFourProfileWeight loops profiles.isolatedProfile profiles.regionProfiles.sourceProfile
        profiles.regionProfiles.sinkProfile profiles.regionProfiles.middleProfile :=
  congrArg (fun n : Int => (endpointPositiveStrongSetProfileCount loops profiles.isolatedProfile : Int) * n *
    (endpointFrameProfileMarkMultiplicity profiles : Int))
      (endpoint_source_sink_profile_factor_full_rest_key (subtypeListing vertices (fun v => ¬ frame.isolated.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation frame.isolated)) loops
        (endpointSinkInSourceComplement permutation frame.isolated frame.sourceOnly)
        (endpointSinkInSourceComplement permutation frame.isolated frame.sinkOnly) profiles.regionProfiles)

noncomputable def endpointActualNestedProfileWeight {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (data : EndpointNestedInvariantFrame permutation) : Int :=
  let restVertices := subtypeListing vertices (fun v => ¬ data.fst.val v)
  let restPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation data.fst)
  let afterSourceVertices := subtypeListing restVertices (fun v => ¬ data.snd.fst.val v)
  let afterSourcePermutation := invariantSubsetPermutation restPermutation (complementInvariantPredicate restPermutation data.snd.fst)
  endpointFourProfileWeight loops (actualMarkedNumericProfile vertices permutation data.fst)
    (actualMarkedNumericProfile restVertices restPermutation data.snd.fst)
    (actualMarkedNumericProfile afterSourceVertices afterSourcePermutation data.snd.snd)
    (actualUnmarkedNumericProfile afterSourceVertices afterSourcePermutation data.snd.snd)

theorem endpoint_frame_actual_nested_profile_weight {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (frame : EndpointUnmarkedFrame permutation) :
    endpointFrameProfileFactor loops (endpointActualFrameProfiles vertices permutation frame) *
      (endpointFrameProfileMarkMultiplicity (endpointActualFrameProfiles vertices permutation frame) : Int) =
      endpointActualNestedProfileWeight vertices permutation loops (endpointNestedFrameSplit frame) :=
  endpoint_frame_actual_four_profile_weight vertices permutation loops frame (endpointActualFrameProfiles vertices permutation frame)

theorem endpoint_nested_actual_four_profile_weight {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (data : EndpointNestedInvariantFrame permutation) :
    endpointFrameProfileFactor loops (endpointActualFrameProfiles vertices permutation (endpointNestedFrameJoin data)) *
      (endpointFrameProfileMarkMultiplicity (endpointActualFrameProfiles vertices permutation (endpointNestedFrameJoin data)) : Int) =
      endpointActualNestedProfileWeight vertices permutation loops data :=
  (endpoint_frame_actual_nested_profile_weight vertices permutation loops (endpointNestedFrameJoin data)).trans
    (congrArg (endpointActualNestedProfileWeight vertices permutation loops) (endpoint_nested_frame_split_join data))

theorem endpoint_whole_distinct_pair_actual_nested_profiles {V : Type} (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) :
    (finiteCardinality ⟨doublePointedEndpointFixedGraphListing vertices permutation loops⟩ : Int) =
      ((endpointNestedInvariantFrameListing vertices permutation).elements.map
        (endpointActualNestedProfileWeight vertices permutation loops)).sum :=
  (endpoint_whole_distinct_pair_nested_profile_count vertices permutation loops).trans
    (congrArg List.sum (List.map_congr_left (l := (endpointNestedInvariantFrameListing vertices permutation).elements)
      (fun data _ => endpoint_nested_actual_four_profile_weight vertices permutation loops data)))

end ReducibleFlow.Formal

