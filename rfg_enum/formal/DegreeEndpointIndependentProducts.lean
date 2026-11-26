module
public import EndpointIndependentWeightedCounts

@[expose] public section

/-! ENTIRE degree-zero four-region signed count as independent guarded
positive isolated/signed source/signed sink graphs and both original free
edge matrices. ALL physical endpoint placements, including coincidence,
are retained in literal optional internal degree guards. -/
namespace ReducibleFlow.Formal

variable {V : Type} {permutation : LabelIso V V} {loops : Bool} {entry exit : V}
  (frame : EndpointRegionFrame permutation entry exit)
local notation "restPerm" => invariantSubsetPermutation permutation (complementInvariantPredicate permutation frame.isolated)
local notation "restSource" => endpointSinkInSourceComplement permutation frame.isolated frame.sourceOnly
local notation "restSink" => endpointSinkInSourceComplement permutation frame.isolated frame.sinkOnly
local notation "afterSourcePerm" => invariantSubsetPermutation restPerm (complementInvariantPredicate restPerm restSource)
local notation "afterSourceSink" => endpointSinkInSourceComplement restPerm restSource restSink
local notation "sourcePerm" => invariantSubsetPermutation restPerm restSource
local notation "sinkPerm" => invariantSubsetPermutation afterSourcePerm afterSourceSink
local notation "split" => endpointFourRegionSplit frame.sourceIsolatedDisjoint frame.sinkIsolatedDisjoint
local notation "sourceSplit" => endpointSourceSinkGraphSplit (fun (v : {v : V // ¬ frame.isolated.val v}) one two => frame.sourceSinkDisjoint (Subtype.val v) one two)

def degreeEndpointIsolatedFactorGuard
    (graph : StrongSetFixedGraph (invariantSubsetPermutation permutation frame.isolated) loops) : Prop :=
  (∀ inside : frame.isolated.val entry, Source graph.val.val ⟨entry, inside⟩) ∧
    (∀ inside : frame.isolated.val exit, Sink graph.val.val ⟨exit, inside⟩)

def degreeEndpointSourceFactorGuard (graph : StrongSetFixedGraph sourcePerm loops) : Prop :=
  ∀ (outside : ¬ frame.isolated.val entry) (inside : frame.sourceOnly.val entry),
    Source graph.val.val ⟨⟨entry, outside⟩, inside⟩

def degreeEndpointSinkFactorGuard (graph : StrongSetFixedGraph sinkPerm loops) : Prop :=
  ∀ (outside : ¬ frame.isolated.val exit) (outsideSource : ¬ frame.sourceOnly.val exit) (inside : frame.sinkOnly.val exit),
    Sink graph.val.val ⟨⟨⟨exit, outside⟩, outsideSource⟩, inside⟩

theorem degree_endpoint_frame_independent_guard_iff
    (graph : EndpointFourRegionFixedGraph permutation loops frame.sourceOnly frame.sinkOnly frame.isolated) :
    (Source graph.val.val.val entry ∧ Sink graph.val.val.val exit) ↔
      degreeEndpointIsolatedFactorGuard frame (split graph).fst ∧
        degreeEndpointSourceFactorGuard frame (sourceSplit (split graph).snd).fst ∧
        degreeEndpointSinkFactorGuard frame (endpointSinkGraphSplit (sourceSplit (split graph).snd).snd.fst).fst := by
  classical
  constructor
  · intro degrees
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro inside v
      exact degrees.1 v.val
    · intro inside v
      exact degrees.2 v.val
    · intro outside inside v
      exact degrees.1 v.val.val
    · intro outside outsideSource inside v
      exact degrees.2 v.val.val.val
  · intro guards
    constructor
    · intro v edge
      by_cases atIsolated : frame.isolated.val entry
      · by_cases inside : frame.isolated.val v
        · exact guards.1.1 atIsolated ⟨v, inside⟩ edge
        · exact graph.property.2.2.1.2 v entry inside atIsolated edge
      · have atSource := frame.entrySelected.resolve_right atIsolated
        by_cases inside : frame.sourceOnly.val v
        · exact guards.2.1 atIsolated atSource
            ⟨⟨v, frame.sourceIsolatedDisjoint v inside⟩, inside⟩ edge
        · exact graph.property.1.2 v entry inside atSource edge
    · intro v edge
      by_cases atIsolated : frame.isolated.val exit
      · by_cases inside : frame.isolated.val v
        · exact guards.1.2 atIsolated ⟨v, inside⟩ edge
        · exact graph.property.2.2.2.2 exit v atIsolated inside edge
      · have atSink := frame.exitSelected.resolve_right atIsolated
        have outsideSource : ¬ frame.sourceOnly.val exit := fun source => frame.sourceSinkDisjoint exit source atSink
        by_cases inside : frame.sinkOnly.val v
        · exact guards.2.2 atIsolated outsideSource atSink
            ⟨⟨⟨v, frame.sinkIsolatedDisjoint v inside⟩, fun source => frame.sourceSinkDisjoint v source inside⟩, inside⟩ edge
        · exact graph.property.2.1.2 exit v atSink inside edge

noncomputable def degreeEndpointIsolatedFactorWeight
    (graph : StrongSetFixedGraph (invariantSubsetPermutation permutation frame.isolated) loops) : Int := by
  classical
  exact if degreeEndpointIsolatedFactorGuard frame graph then 1 else 0

noncomputable def degreeEndpointSourceFactorSign (vertices : FiniteListing V)
    (graph : StrongSetFixedGraph sourcePerm loops) : Int :=
  AlternatingSign (sccSourceGraphOrbitCount
    (subtypeListing (subtypeListing vertices (fun v => ¬ frame.isolated.val v)) (restSource).val)
    sourcePerm graph.val.val graph.property)

noncomputable def degreeEndpointSinkFactorSign (vertices : FiniteListing V)
    (graph : StrongSetFixedGraph sinkPerm loops) : Int :=
  AlternatingSign (sccSourceGraphOrbitCount
    (subtypeListing (subtypeListing (subtypeListing vertices (fun v => ¬ frame.isolated.val v))
      (fun v => ¬ (restSource).val v)) (afterSourceSink).val)
    sinkPerm graph.val.val graph.property)

noncomputable def degreeEndpointSourceFactorWeight (vertices : FiniteListing V)
    (graph : StrongSetFixedGraph sourcePerm loops) : Int := by
  classical
  exact if degreeEndpointSourceFactorGuard frame graph then degreeEndpointSourceFactorSign frame vertices graph else 0

noncomputable def degreeEndpointSinkFactorWeight (vertices : FiniteListing V)
    (graph : StrongSetFixedGraph sinkPerm loops) : Int := by
  classical
  exact if degreeEndpointSinkFactorGuard frame graph then degreeEndpointSinkFactorSign frame vertices graph else 0

theorem degree_endpoint_frame_actual_independent_sign (vertices : FiniteListing V)
    (graph : EndpointFourRegionFixedGraph permutation loops frame.sourceOnly frame.sinkOnly frame.isolated) :
    endpointFrameGraphSign vertices permutation loops entry exit frame graph =
      degreeEndpointSourceFactorSign frame vertices (sourceSplit (split graph).snd).fst *
        degreeEndpointSinkFactorSign frame vertices (endpointSinkGraphSplit (sourceSplit (split graph).snd).snd.fst).fst := by
  rw [endpoint_frame_actual_restricted_sign vertices permutation loops entry exit frame graph,
    endpoint_source_sink_actual_split_sign (subtypeListing vertices (fun v => ¬ frame.isolated.val v))
      restPerm loops restSource restSink (fun (v : {v : V // ¬ frame.isolated.val v}) one two => frame.sourceSinkDisjoint v.val one two) (split graph).snd]
  rfl

theorem degree_endpoint_frame_actual_independent_weight (vertices : FiniteListing V)
    (graph : EndpointFourRegionFixedGraph permutation loops frame.sourceOnly frame.sinkOnly frame.isolated) :
    degreeEndpointFrameGraphSign vertices permutation loops entry exit frame graph =
      degreeEndpointIsolatedFactorWeight frame (split graph).fst *
        (degreeEndpointSourceFactorWeight frame vertices (sourceSplit (split graph).snd).fst *
          degreeEndpointSinkFactorWeight frame vertices (endpointSinkGraphSplit (sourceSplit (split graph).snd).snd.fst).fst) := by
  classical
  rw [degree_endpoint_frame_sign_literal_guards,
    propext (degree_endpoint_frame_independent_guard_iff frame graph),
    degree_endpoint_frame_actual_independent_sign frame vertices graph]
  by_cases isolated : degreeEndpointIsolatedFactorGuard frame (split graph).fst <;>
    by_cases source : degreeEndpointSourceFactorGuard frame (sourceSplit (split graph).snd).fst <;>
    by_cases sink : degreeEndpointSinkFactorGuard frame (endpointSinkGraphSplit (sourceSplit (split graph).snd).snd.fst).fst <;>
    simp only [degreeEndpointIsolatedFactorWeight, degreeEndpointSourceFactorWeight, degreeEndpointSinkFactorWeight,
      isolated, source, sink, and_true, and_false, ite_true, ite_false, Int.one_mul, Int.zero_mul, Int.mul_zero]

noncomputable def degreeEndpointFrameIndependentCount (vertices : FiniteListing V) : Int :=
  ((rootedGraphInvariantListing (subtypeListing vertices frame.isolated.val) (sccSourceDiscreteFamily loops)
    (invariantSubsetPermutation permutation frame.isolated)).elements.map (degreeEndpointIsolatedFactorWeight frame)).sum *
    endpointSourceSinkWeightedIndependentCount (subtypeListing vertices (fun v => ¬ frame.isolated.val v))
      restPerm loops restSource restSink (degreeEndpointSourceFactorWeight frame vertices) (degreeEndpointSinkFactorWeight frame vertices)

theorem degree_endpoint_frame_whole_independent_product (vertices : FiniteListing V) :
    ((endpointFourRegionFixedGraphListing vertices permutation loops frame.sourceOnly frame.sinkOnly frame.isolated).elements.map
      (degreeEndpointFrameGraphSign vertices permutation loops entry exit frame)).sum =
      degreeEndpointFrameIndependentCount (loops := loops) frame vertices := by
  have weights := congrArg List.sum (List.map_congr_left
    (l := (endpointFourRegionFixedGraphListing vertices permutation loops frame.sourceOnly frame.sinkOnly frame.isolated).elements)
    (fun graph _ => degree_endpoint_frame_actual_independent_weight frame vertices graph))
  exact weights.trans (endpoint_frame_entire_weighted_independent_count permutation loops entry exit frame vertices
    (degreeEndpointIsolatedFactorWeight frame) (degreeEndpointSourceFactorWeight frame vertices) (degreeEndpointSinkFactorWeight frame vertices))

theorem degree_endpoint_whole_fixed_graph_independent_frames (vertices : FiniteListing V)
    (entryFixed : permutation.forward entry = entry) (exitFixed : permutation.forward exit = exit) :
    (finiteCardinality ⟨degreeEndpointFixedGraphListing vertices permutation loops entry exit⟩ : Int) =
      ((endpointRegionFrameListing vertices permutation entry exit).elements.map
        (fun frame => degreeEndpointFrameIndependentCount (loops := loops) frame vertices)).sum := by
  rw [degree_endpoint_entire_fixed_graph_frame_count vertices permutation loops entry exit entryFixed exitFixed]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact degree_endpoint_frame_whole_independent_product selected vertices

theorem degree_source_sink_entire_unpointed_independent_frames (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) :
    (finiteCardinality ⟨degreeSourceSinkPlainFixedGraphListing vertices permutation loops⟩ : Int) =
      ((degreePermutationFixedPairListing vertices permutation).elements.map (fun pair =>
        ((endpointRegionFrameListing vertices permutation pair.val.fst pair.val.snd).elements.map
          (fun frame => degreeEndpointFrameIndependentCount (loops := loops) frame vertices)).sum)).sum := by
  rw [degree_source_sink_complete_fixed_pair_sum vertices permutation loops]
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair _
  exact degree_endpoint_whole_fixed_graph_independent_frames (vertices := vertices) pair.property.1 pair.property.2

end ReducibleFlow.Formal

