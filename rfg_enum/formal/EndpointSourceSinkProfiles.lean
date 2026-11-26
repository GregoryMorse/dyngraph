module
public import EndpointProfileFactors

@[expose] public section

/-! Complete actual nested source/sink/middle/rest cycle-profile inputs.
Every frame supplies these inventories; the signed independent graph/matrix
count is exactly the numerical profile factor, retaining full rest keys. -/
namespace ReducibleFlow.Formal

variable {V : Type}

structure EndpointSourceSinkProfiles (vertices : FiniteListing V) (permutation : LabelIso V V)
    (source sink : InvariantPredicate permutation) where
  sourceProfile : NumericCycleProfile
  sinkProfile : NumericCycleProfile
  middleProfile : NumericCycleProfile
  restProfile : NumericCycleProfile
  sourceInventory : PermutationOrbitInventory (subtypeListing vertices source.val)
    (invariantSubsetPermutation permutation source) = sourceProfile.multiplicity
  sinkInventory : PermutationOrbitInventory
    (subtypeListing (subtypeListing vertices (fun v => ¬ source.val v)) (endpointSinkInSourceComplement permutation source sink).val)
    (invariantSubsetPermutation (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source))
      (endpointSinkInSourceComplement permutation source sink)) = sinkProfile.multiplicity
  middleInventory : PermutationOrbitInventory
    (subtypeListing (subtypeListing vertices (fun v => ¬ source.val v))
      (fun v => ¬ (endpointSinkInSourceComplement permutation source sink).val v))
    (invariantSubsetPermutation (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source))
      (complementInvariantPredicate (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source))
        (endpointSinkInSourceComplement permutation source sink))) = middleProfile.multiplicity
  restInventory : PermutationOrbitInventory (subtypeListing vertices (fun v => ¬ source.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)) = restProfile.multiplicity

noncomputable def endpointActualSourceSinkProfiles (vertices : FiniteListing V) (permutation : LabelIso V V)
    (source sink : InvariantPredicate permutation) : EndpointSourceSinkProfiles vertices permutation source sink :=
  let restVertices := subtypeListing vertices (fun v => ¬ source.val v)
  let restPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)
  let restSink := endpointSinkInSourceComplement permutation source sink
  ⟨actualPermutationNumericProfile (subtypeListing vertices source.val) (invariantSubsetPermutation permutation source),
    actualPermutationNumericProfile (subtypeListing restVertices restSink.val) (invariantSubsetPermutation restPermutation restSink),
    actualPermutationNumericProfile (subtypeListing restVertices (fun v => ¬ restSink.val v))
      (invariantSubsetPermutation restPermutation (complementInvariantPredicate restPermutation restSink)),
    actualPermutationNumericProfile restVertices restPermutation, rfl, rfl, rfl, rfl⟩

noncomputable def endpointSourceSinkProfileFactor (loops : Bool) (source sink middle rest : NumericCycleProfile) : Int :=
  sccSourceProfileFixedSigned loops source *
    (sccSourceProfileFixedSigned loops sink *
      (2 ^ unrestrictedGraphSourceExponent loops (unrestrictedCycleProfileWord middle) : Nat) *
      (2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord middle) (unrestrictedCycleProfileWord sink) : Nat)) *
    (2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord source) (unrestrictedCycleProfileWord rest) : Nat)

theorem endpoint_source_sink_independent_profile_factor (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (source sink : InvariantPredicate permutation)
    (profiles : EndpointSourceSinkProfiles vertices permutation source sink) :
    endpointSourceSinkSignedIndependentCount vertices permutation loops source sink =
      endpointSourceSinkProfileFactor loops profiles.sourceProfile profiles.sinkProfile profiles.middleProfile profiles.restProfile := by
  let restVertices := subtypeListing vertices (fun v => ¬ source.val v)
  let restPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)
  let restSink := endpointSinkInSourceComplement permutation source sink
  let sinkVertices := subtypeListing restVertices restSink.val
  let sinkPermutation := invariantSubsetPermutation restPermutation restSink
  let middleVertices := subtypeListing restVertices (fun v => ¬ restSink.val v)
  let middlePermutation := invariantSubsetPermutation restPermutation (complementInvariantPredicate restPermutation restSink)
  have sourceModel := scc_source_profile_fixed_signed_count (subtypeListing vertices source.val)
    (invariantSubsetPermutation permutation source) loops profiles.sourceProfile profiles.sourceInventory
  have sinkModel := scc_source_profile_fixed_signed_count sinkVertices sinkPermutation loops profiles.sinkProfile profiles.sinkInventory
  have middleModel := congrArg (fun n : Nat => (n : Int))
    (endpoint_unrestricted_profile_native_count middleVertices middlePermutation loops profiles.middleProfile profiles.middleInventory)
  have middleSinkModel := congrArg (fun n : Nat => (n : Int))
    (endpoint_cross_profile_native_count middleVertices sinkVertices middlePermutation sinkPermutation
      profiles.middleProfile profiles.sinkProfile profiles.middleInventory profiles.sinkInventory)
  have sourceRestModel := congrArg (fun n : Nat => (n : Int))
    (endpoint_cross_profile_native_count (subtypeListing vertices source.val) restVertices
      (invariantSubsetPermutation permutation source) restPermutation profiles.sourceProfile profiles.restProfile
      profiles.sourceInventory profiles.restInventory)
  change sccSourceDiscreteSignedCount (subtypeListing vertices source.val) (invariantSubsetPermutation permutation source) loops *
    (sccSourceDiscreteSignedCount sinkVertices sinkPermutation loops *
      (finiteCardinality ⟨rootedGraphInvariantListing middleVertices (sccSourceLoopFamily loops) middlePermutation⟩ : Int) *
      (finiteCardinality ⟨invariantBipartiteEdgeListing middleVertices sinkVertices middlePermutation sinkPermutation⟩ : Int)) *
    (finiteCardinality ⟨invariantBipartiteEdgeListing (subtypeListing vertices source.val) restVertices
      (invariantSubsetPermutation permutation source) restPermutation⟩ : Int) = _
  unfold endpointSourceSinkProfileFactor
  rw [sourceModel, sinkModel, middleModel, middleSinkModel, sourceRestModel]

theorem endpoint_source_sink_actual_profile_factor (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (source sink : InvariantPredicate permutation) :
    endpointSourceSinkSignedIndependentCount vertices permutation loops source sink =
      endpointSourceSinkProfileFactor loops (endpointActualSourceSinkProfiles vertices permutation source sink).sourceProfile
        (endpointActualSourceSinkProfiles vertices permutation source sink).sinkProfile
        (endpointActualSourceSinkProfiles vertices permutation source sink).middleProfile
        (endpointActualSourceSinkProfiles vertices permutation source sink).restProfile :=
  endpoint_source_sink_independent_profile_factor vertices permutation loops source sink _

theorem endpoint_source_sink_rest_profile_complete_sum (vertices : FiniteListing V) (permutation : LabelIso V V)
    (source sink : InvariantPredicate permutation) (profiles : EndpointSourceSinkProfiles vertices permutation source sink) :
    profiles.restProfile.multiplicity = (numericCycleProfileSum profiles.sinkProfile profiles.middleProfile).multiplicity := by
  funext length
  change profiles.restProfile.multiplicity length = profiles.sinkProfile.multiplicity length + profiles.middleProfile.multiplicity length
  have one := congrArg (fun f : Nat → Nat => f length) profiles.sinkInventory
  have two := congrArg (fun f : Nat → Nat => f length) profiles.middleInventory
  exact (congrArg (fun f : Nat → Nat => f length) profiles.restInventory).symm.trans
    ((invariant_selection_cycle_inventory_split (subtypeListing vertices (fun v => ¬ source.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source))
      (endpointSinkInSourceComplement permutation source sink) length).trans
      ((congrArg (fun n : Nat => n + _) one).trans
        (congrArg (fun n : Nat => profiles.sinkProfile.multiplicity length + n) two)))

theorem endpoint_source_sink_profile_factor_full_rest_key (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (source sink : InvariantPredicate permutation)
    (profiles : EndpointSourceSinkProfiles vertices permutation source sink) :
    endpointSourceSinkProfileFactor loops profiles.sourceProfile profiles.sinkProfile profiles.middleProfile profiles.restProfile =
      endpointSourceSinkProfileFactor loops profiles.sourceProfile profiles.sinkProfile profiles.middleProfile
        (numericCycleProfileSum profiles.sinkProfile profiles.middleProfile) :=
  congrArg (fun key => sccSourceProfileFixedSigned loops profiles.sourceProfile *
    (sccSourceProfileFixedSigned loops profiles.sinkProfile *
      (2 ^ unrestrictedGraphSourceExponent loops (unrestrictedCycleProfileWord profiles.middleProfile) : Nat) *
      (2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord profiles.middleProfile) (unrestrictedCycleProfileWord profiles.sinkProfile) : Nat)) *
    (2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord profiles.sourceProfile) key : Nat))
      (ggf_profile_word_inventory_equal _ _ (endpoint_source_sink_rest_profile_complete_sum vertices permutation source sink profiles))

end ReducibleFlow.Formal

