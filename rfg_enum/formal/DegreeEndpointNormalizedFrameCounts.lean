module
public import DegreeEndpointIsolatedFactorCounts

@[expose] public section

/-! WHOLE original unpointed fixed cardinality using only exact
signed E/positive F complement counts and the original free matrices.
Every physical placement and coincidence is normalized; no optional
degree mask or assumed class/native count remains in this frame model. -/
namespace ReducibleFlow.Formal

variable {V : Type} {permutation : LabelIso V V} {loops : Bool} {entry exit : V}
  (frame : EndpointRegionFrame permutation entry exit) (vertices : FiniteListing V)
local notation "isolatedPerm" => invariantSubsetPermutation permutation frame.isolated
local notation "isolatedVertices" => subtypeListing vertices frame.isolated.val
local notation "restPerm" => invariantSubsetPermutation permutation (complementInvariantPredicate permutation frame.isolated)
local notation "restVertices" => subtypeListing vertices (fun v => ¬ frame.isolated.val v)
local notation "restSource" => endpointSinkInSourceComplement permutation frame.isolated frame.sourceOnly
local notation "restSink" => endpointSinkInSourceComplement permutation frame.isolated frame.sinkOnly
local notation "sourcePerm" => invariantSubsetPermutation restPerm restSource
local notation "sourceVertices" => subtypeListing restVertices (Subtype.val restSource)
local notation "afterSourcePerm" => invariantSubsetPermutation restPerm (complementInvariantPredicate restPerm restSource)
local notation "afterSourceVertices" => subtypeListing restVertices (fun v => ¬ (Subtype.val restSource) v)
local notation "afterSourceSink" => endpointSinkInSourceComplement restPerm restSource restSink
local notation "sinkPerm" => invariantSubsetPermutation afterSourcePerm afterSourceSink
local notation "sinkVertices" => subtypeListing afterSourceVertices (Subtype.val afterSourceSink)
local notation "middlePerm" => invariantSubsetPermutation afterSourcePerm (complementInvariantPredicate afterSourcePerm afterSourceSink)
local notation "middleVertices" => subtypeListing afterSourceVertices (fun v => ¬ (Subtype.val afterSourceSink) v)

noncomputable def degreeEndpointNormalizedSourceCount (fixed : permutation.forward entry = entry) : Int := by
  classical
  exact if inside : frame.sourceOnly.val entry then
    -sccSourceDiscreteSignedCount
      (subtypeListing sourceVertices (fun v => v ≠ ⟨⟨entry, frame.sourceIsolatedDisjoint entry inside⟩, inside⟩))
      (fixedRootComplementPermutation sourcePerm ⟨⟨entry, frame.sourceIsolatedDisjoint entry inside⟩, inside⟩
        (Subtype.ext (Subtype.ext fixed))) loops
  else sccSourceDiscreteSignedCount sourceVertices sourcePerm loops

noncomputable def degreeEndpointNormalizedSinkCount (fixed : permutation.forward exit = exit) : Int := by
  classical
  exact if inside : frame.sinkOnly.val exit then
    -sccSourceDiscreteSignedCount
      (subtypeListing sinkVertices (fun v => v ≠ ⟨⟨⟨exit, frame.sinkIsolatedDisjoint exit inside⟩,
        fun source => frame.sourceSinkDisjoint exit source inside⟩, inside⟩))
      (fixedRootComplementPermutation sinkPerm
        ⟨⟨⟨exit, frame.sinkIsolatedDisjoint exit inside⟩, fun source => frame.sourceSinkDisjoint exit source inside⟩, inside⟩
        (Subtype.ext (Subtype.ext (Subtype.ext fixed)))) loops
  else sccSourceDiscreteSignedCount sinkVertices sinkPerm loops

noncomputable def degreeEndpointNormalizedIsolatedCount
    (entryFixed : permutation.forward entry = entry) (exitFixed : permutation.forward exit = exit) : Int := by
  classical
  exact if entryInside : frame.isolated.val entry then
    if exitInside : frame.isolated.val exit then
      if same : exit = entry then
        (finiteCardinality ⟨rootedGraphInvariantListing
          (subtypeListing isolatedVertices (fun v => v ≠ ⟨entry, entryInside⟩)) (sccSourceDiscreteFamily loops)
          (fixedRootComplementPermutation isolatedPerm ⟨entry, entryInside⟩ (Subtype.ext entryFixed))⟩ : Int)
      else
        let first : {v // frame.isolated.val v} := ⟨entry, entryInside⟩
        let last : {v // frame.isolated.val v} := ⟨exit, exitInside⟩
        let apart : last ≠ first := fun equal => same (congrArg Subtype.val equal)
        (finiteCardinality ⟨rootedGraphInvariantListing
          (subtypeListing (subtypeListing isolatedVertices (fun v => v ≠ first))
            (fun v => v ≠ (⟨last, apart⟩ : RootComplement first))) (sccSourceDiscreteFamily loops)
          (fixedRootComplementPermutation (fixedRootComplementPermutation isolatedPerm first (Subtype.ext entryFixed))
            ⟨last, apart⟩ (Subtype.ext (Subtype.ext exitFixed)))⟩ : Int)
    else
      (finiteCardinality ⟨rootedGraphInvariantListing
        (subtypeListing isolatedVertices (fun v => v ≠ ⟨entry, entryInside⟩)) (sccSourceDiscreteFamily loops)
        (fixedRootComplementPermutation isolatedPerm ⟨entry, entryInside⟩ (Subtype.ext entryFixed))⟩ : Int)
  else if exitInside : frame.isolated.val exit then
    (finiteCardinality ⟨rootedGraphInvariantListing
      (subtypeListing isolatedVertices (fun v => v ≠ ⟨exit, exitInside⟩)) (sccSourceDiscreteFamily loops)
      (fixedRootComplementPermutation isolatedPerm ⟨exit, exitInside⟩ (Subtype.ext exitFixed))⟩ : Int)
  else (finiteCardinality ⟨rootedGraphInvariantListing isolatedVertices (sccSourceDiscreteFamily loops) isolatedPerm⟩ : Int)

theorem degree_endpoint_source_factor_normalized (fixed : permutation.forward entry = entry) :
    degreeEndpointSourceFactorSum (loops := loops) frame vertices = degreeEndpointNormalizedSourceCount (loops := loops) frame vertices fixed := by
  classical
  unfold degreeEndpointNormalizedSourceCount
  by_cases inside : frame.sourceOnly.val entry
  · rw [dite_eq_left inside]
    exact degree_endpoint_source_factor_mandatory frame vertices inside fixed
  · rw [dite_eq_right inside]
    exact degree_endpoint_source_factor_absent frame vertices inside

theorem degree_endpoint_sink_factor_normalized (fixed : permutation.forward exit = exit) :
    degreeEndpointSinkFactorSum (loops := loops) frame vertices = degreeEndpointNormalizedSinkCount (loops := loops) frame vertices fixed := by
  classical
  unfold degreeEndpointNormalizedSinkCount
  by_cases inside : frame.sinkOnly.val exit
  · rw [dite_eq_left inside]
    exact degree_endpoint_sink_factor_mandatory frame vertices inside fixed
  · rw [dite_eq_right inside]
    exact degree_endpoint_sink_factor_absent frame vertices inside

theorem degree_endpoint_isolated_factor_normalized
    (entryFixed : permutation.forward entry = entry) (exitFixed : permutation.forward exit = exit) :
    degreeEndpointIsolatedFactorSum (loops := loops) frame vertices =
      degreeEndpointNormalizedIsolatedCount (loops := loops) frame vertices entryFixed exitFixed := by
  classical
  unfold degreeEndpointNormalizedIsolatedCount
  by_cases entryInside : frame.isolated.val entry
  · rw [dite_eq_left entryInside]
    by_cases exitInside : frame.isolated.val exit
    · rw [dite_eq_left exitInside]
      by_cases same : exit = entry
      · rw [dite_eq_left same]
        exact degree_endpoint_isolated_factor_coincident_atom frame vertices entryInside same entryFixed
      · rw [dite_eq_right same]
        exact degree_endpoint_isolated_factor_two_ordered_atoms frame vertices entryInside exitInside entryFixed exitFixed same
    · rw [dite_eq_right exitInside]
      exact degree_endpoint_isolated_factor_entry_atom frame vertices entryInside exitInside entryFixed
  · rw [dite_eq_right entryInside]
    by_cases exitInside : frame.isolated.val exit
    · rw [dite_eq_left exitInside]
      exact degree_endpoint_isolated_factor_exit_atom frame vertices exitInside entryInside exitFixed
    · rw [dite_eq_right exitInside]
      exact degree_endpoint_isolated_factor_no_atoms frame vertices entryInside exitInside

noncomputable def degreeEndpointNormalizedFrameCount
    (entryFixed : permutation.forward entry = entry) (exitFixed : permutation.forward exit = exit) : Int :=
  degreeEndpointNormalizedIsolatedCount (loops := loops) frame vertices entryFixed exitFixed *
    (degreeEndpointNormalizedSourceCount (loops := loops) frame vertices entryFixed *
      (degreeEndpointNormalizedSinkCount (loops := loops) frame vertices exitFixed *
        (finiteCardinality ⟨rootedGraphInvariantListing middleVertices (sccSourceLoopFamily loops) middlePerm⟩ : Int) *
        (finiteCardinality ⟨invariantBipartiteEdgeListing middleVertices sinkVertices middlePerm sinkPerm⟩ : Int)) *
      (finiteCardinality ⟨invariantBipartiteEdgeListing sourceVertices afterSourceVertices sourcePerm afterSourcePerm⟩ : Int))

theorem degree_endpoint_entire_frame_count_normalized
    (entryFixed : permutation.forward entry = entry) (exitFixed : permutation.forward exit = exit) :
    degreeEndpointFrameIndependentCount (loops := loops) frame vertices =
      degreeEndpointNormalizedFrameCount (loops := loops) frame vertices entryFixed exitFixed := by
  change degreeEndpointIsolatedFactorSum (loops := loops) frame vertices *
    (degreeEndpointSourceFactorSum (loops := loops) frame vertices *
      (degreeEndpointSinkFactorSum (loops := loops) frame vertices *
        (finiteCardinality ⟨rootedGraphInvariantListing middleVertices (sccSourceLoopFamily loops) middlePerm⟩ : Int) *
        (finiteCardinality ⟨invariantBipartiteEdgeListing middleVertices sinkVertices middlePerm sinkPerm⟩ : Int)) *
      (finiteCardinality ⟨invariantBipartiteEdgeListing sourceVertices afterSourceVertices sourcePerm afterSourcePerm⟩ : Int)) = _
  rw [degree_endpoint_isolated_factor_normalized frame vertices entryFixed exitFixed,
    degree_endpoint_source_factor_normalized frame vertices entryFixed,
    degree_endpoint_sink_factor_normalized frame vertices exitFixed]
  rfl

theorem degree_source_sink_entire_unpointed_normalized_frames (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) :
    (finiteCardinality ⟨degreeSourceSinkPlainFixedGraphListing vertices permutation loops⟩ : Int) =
      ((degreePermutationFixedPairListing vertices permutation).elements.map (fun pair =>
        ((endpointRegionFrameListing vertices permutation pair.val.fst pair.val.snd).elements.map (fun selected =>
          degreeEndpointNormalizedFrameCount (loops := loops) selected vertices pair.property.1 pair.property.2)).sum)).sum := by
  rw [degree_source_sink_entire_unpointed_independent_frames vertices permutation loops]
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair _
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact degree_endpoint_entire_frame_count_normalized selected vertices pair.property.1 pair.property.2

end ReducibleFlow.Formal

