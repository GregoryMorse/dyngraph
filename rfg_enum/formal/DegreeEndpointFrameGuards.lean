module
public import DegreeEndpointSingletonSigns

@[expose] public section

/-! The literal degree guards on the ENTIRE signed SCC population
transport to ALL four-region frames. Each physical source/sink guard is
exactly the internal guard on its actual source/sink/isolated factor. -/
namespace ReducibleFlow.Formal

variable {V : Type}

theorem degree_source_cut_internal_guard_iff {E : V → V → Prop} {selected : V → Prop}
    (cut : SccSourceCut E selected) (root : {v // selected v}) :
    Source E root.val ↔ Source (inducedRelation E selected) root := by
  classical
  constructor
  · intro source v
    exact source v.val
  · intro source v edge
    by_cases inside : selected v
    · exact source ⟨v, inside⟩ edge
    · exact cut.2 v root.val inside root.property edge

theorem degree_sink_cut_internal_guard_iff {E : V → V → Prop} {selected : V → Prop}
    (cut : SccSinkCut E selected) (root : {v // selected v}) :
    Sink E root.val ↔ Sink (inducedRelation E selected) root := by
  classical
  constructor
  · intro sink v
    exact sink v.val
  · intro sink v edge
    by_cases inside : selected v
    · exact sink ⟨v, inside⟩ edge
    · exact cut.2 root.val v root.property inside edge

noncomputable def degreeEndpointFrameSourceGuard {permutation : LabelIso V V} {loops : Bool} {entry exit : V}
    (frame : EndpointRegionFrame permutation entry exit)
    (graph : EndpointFourRegionFixedGraph permutation loops frame.sourceOnly frame.sinkOnly frame.isolated) : Prop := by
  classical
  exact if inside : frame.sourceOnly.val entry then
    Source (inducedRelation graph.val.val.val frame.sourceOnly.val) ⟨entry, inside⟩
  else Source (endpointFourRegionSplit frame.sourceIsolatedDisjoint frame.sinkIsolatedDisjoint graph).fst.val.val
    ⟨entry, frame.entrySelected.resolve_left inside⟩

noncomputable def degreeEndpointFrameSinkGuard {permutation : LabelIso V V} {loops : Bool} {entry exit : V}
    (frame : EndpointRegionFrame permutation entry exit)
    (graph : EndpointFourRegionFixedGraph permutation loops frame.sourceOnly frame.sinkOnly frame.isolated) : Prop := by
  classical
  exact if inside : frame.sinkOnly.val exit then
    Sink (inducedRelation graph.val.val.val frame.sinkOnly.val) ⟨exit, inside⟩
  else Sink (endpointFourRegionSplit frame.sourceIsolatedDisjoint frame.sinkIsolatedDisjoint graph).fst.val.val
    ⟨exit, frame.exitSelected.resolve_left inside⟩

theorem degree_endpoint_frame_source_guard_iff {permutation : LabelIso V V} {loops : Bool} {entry exit : V}
    (frame : EndpointRegionFrame permutation entry exit)
    (graph : EndpointFourRegionFixedGraph permutation loops frame.sourceOnly frame.sinkOnly frame.isolated) :
    Source graph.val.val.val entry ↔ degreeEndpointFrameSourceGuard frame graph := by
  classical
  unfold degreeEndpointFrameSourceGuard
  by_cases inside : frame.sourceOnly.val entry
  · rw [dite_eq_left inside]
    exact degree_source_cut_internal_guard_iff graph.property.1 ⟨entry, inside⟩
  · rw [dite_eq_right inside]
    exact degree_source_cut_internal_guard_iff graph.property.2.2.1 ⟨entry, frame.entrySelected.resolve_left inside⟩

theorem degree_endpoint_frame_sink_guard_iff {permutation : LabelIso V V} {loops : Bool} {entry exit : V}
    (frame : EndpointRegionFrame permutation entry exit)
    (graph : EndpointFourRegionFixedGraph permutation loops frame.sourceOnly frame.sinkOnly frame.isolated) :
    Sink graph.val.val.val exit ↔ degreeEndpointFrameSinkGuard frame graph := by
  classical
  unfold degreeEndpointFrameSinkGuard
  by_cases inside : frame.sinkOnly.val exit
  · rw [dite_eq_left inside]
    exact degree_sink_cut_internal_guard_iff graph.property.2.1 ⟨exit, inside⟩
  · rw [dite_eq_right inside]
    exact degree_sink_cut_internal_guard_iff graph.property.2.2.2 ⟨exit, frame.exitSelected.resolve_left inside⟩

noncomputable def degreeEndpointFrameGraphSign (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) (frame : EndpointRegionFrame permutation entry exit)
    (graph : EndpointFourRegionFixedGraph permutation loops frame.sourceOnly frame.sinkOnly frame.isolated) : Int := by
  classical
  exact if degreeEndpointFrameSourceGuard frame graph ∧ degreeEndpointFrameSinkGuard frame graph then
    endpointFrameGraphSign vertices permutation loops entry exit frame graph else 0

theorem degree_endpoint_frame_sign_literal_guards (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) (frame : EndpointRegionFrame permutation entry exit)
    (graph : EndpointFourRegionFixedGraph permutation loops frame.sourceOnly frame.sinkOnly frame.isolated) :
    degreeEndpointFrameGraphSign vertices permutation loops entry exit frame graph =
      @ite Int (Source graph.val.val.val entry ∧ Sink graph.val.val.val exit) (Classical.propDecidable _)
        (endpointFrameGraphSign vertices permutation loops entry exit frame graph) 0 := by
  classical
  unfold degreeEndpointFrameGraphSign
  rw [← propext (degree_endpoint_frame_source_guard_iff frame graph),
    ← propext (degree_endpoint_frame_sink_guard_iff frame graph)]
  by_cases degrees : Source graph.val.val.val entry ∧ Sink graph.val.val.val exit <;>
    simp only [degrees, ite_false]

theorem degree_endpoint_entire_fixed_graph_frame_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) (entryFixed : permutation.forward entry = entry) (exitFixed : permutation.forward exit = exit) :
    (finiteCardinality ⟨degreeEndpointFixedGraphListing vertices permutation loops entry exit⟩ : Int) =
      ((endpointRegionFrameListing vertices permutation entry exit).elements.map (fun frame =>
        ((endpointFourRegionFixedGraphListing vertices permutation loops frame.sourceOnly frame.sinkOnly frame.isolated).elements.map
          (degreeEndpointFrameGraphSign vertices permutation loops entry exit frame)).sum)).sum := by
  classical
  let graphs := rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation
  let weight : EndpointFramePopulation permutation loops entry exit → Int :=
    fun population => @ite Int (Source population.snd.val.val.val entry ∧ Sink population.snd.val.val.val exit)
      (Classical.propDecidable _) (endpointFrameGraphSign vertices permutation loops entry exit population.fst population.snd) 0
  have reindex := endpoint_entire_population_frame_reindex vertices permutation loops entry exit weight
  rw [endpointSeparatedPopulationListing, weighted_sigma_sum_integer,
    endpointFramePopulationListing, weighted_sigma_sum_integer] at reindex
  have fromGraphs : (finiteCardinality ⟨degreeEndpointFixedGraphListing vertices permutation loops entry exit⟩ : Int) =
      (graphs.elements.map (fun graph =>
        ((endpointSeparatedCutListing vertices permutation graph.val.val entry exit).elements.map (fun cuts =>
          weight (endpointSeparatedToFrame ⟨graph, cuts⟩))).sum)).sum := by
    rw [degree_endpoint_entire_fixed_graph_signed_count vertices permutation loops entry exit entryFixed exitFixed]
    apply congrArg List.sum
    apply List.map_congr_left
    intro graph _
    by_cases degrees : Source graph.val.val entry ∧ Sink graph.val.val exit
    · simp only [degrees, weight, endpointSeparatedToFrame, endpointSeparatedFourRegionGraph]
      exact (double_marked_cut_whole_endpoint_indicator vertices permutation graph.val.val graph.property entry exit entryFixed exitFixed).trans
        (endpoint_whole_separated_positive_intersection_indicator vertices permutation graph.val.val graph.property entry exit entryFixed exitFixed).symm
    · simp only [degrees, ite_false, weight, endpointSeparatedToFrame, endpointSeparatedFourRegionGraph]
      exact (sum_map_zero_integer _).symm
  refine fromGraphs.trans (reindex.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro frame _
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  exact (degree_endpoint_frame_sign_literal_guards vertices permutation loops entry exit frame graph).symm

theorem degree_source_sink_entire_unpointed_frame_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) :
    (finiteCardinality ⟨degreeSourceSinkPlainFixedGraphListing vertices permutation loops⟩ : Int) =
      ((degreePermutationFixedPairListing vertices permutation).elements.map (fun pair =>
        ((endpointRegionFrameListing vertices permutation pair.val.fst pair.val.snd).elements.map (fun frame =>
          ((endpointFourRegionFixedGraphListing vertices permutation loops frame.sourceOnly frame.sinkOnly frame.isolated).elements.map
            (degreeEndpointFrameGraphSign vertices permutation loops pair.val.fst pair.val.snd frame)).sum)).sum)).sum := by
  rw [degree_source_sink_complete_fixed_pair_sum vertices permutation loops]
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair _
  exact degree_endpoint_entire_fixed_graph_frame_count vertices permutation loops pair.val.fst pair.val.snd
    pair.property.1 pair.property.2

end ReducibleFlow.Formal

