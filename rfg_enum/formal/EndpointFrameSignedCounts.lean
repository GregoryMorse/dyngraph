module
public import EndpointRegionFrames

@[expose] public section

/-! The ENTIRE original signed endpoint graph count, regrouped over every
invariant region frame and all compatible original graphs. No mark placement,
empty region, loop choice or permutation is omitted. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def endpointFrameGraphSign (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) (frame : EndpointRegionFrame permutation entry exit)
    (graph : EndpointFourRegionFixedGraph permutation loops frame.sourceOnly frame.sinkOnly frame.isolated) : Int :=
  AlternatingSign (endpointSelectedSccOrbitCount vertices permutation graph.val.val.val graph.val.property frame.sourceOnly) *
    AlternatingSign (endpointSelectedSccOrbitCount vertices permutation graph.val.val.val graph.val.property frame.sinkOnly)

theorem endpoint_entire_population_frame_reindex (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) (weight : EndpointFramePopulation permutation loops entry exit → Int) :
    ((endpointSeparatedPopulationListing vertices permutation loops entry exit).elements.map
      (fun population => weight (endpointSeparatedToFrame population))).sum =
      ((endpointFramePopulationListing vertices permutation loops entry exit).elements.map weight).sum :=
  weighted_sum_relabel_integer _ _ (endpointFramePopulationLabels permutation loops entry exit) _ _ (fun _ => rfl)

theorem endpoint_entire_signed_frame_reindex (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) :
    ((rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation).elements.map (fun graph =>
      ((endpointSeparatedCutListing vertices permutation graph.val.val entry exit).elements.map
        (endpointSeparatedCutSign vertices permutation graph.val.val graph.property entry exit)).sum)).sum =
      ((endpointRegionFrameListing vertices permutation entry exit).elements.map (fun frame =>
        ((endpointFourRegionFixedGraphListing vertices permutation loops frame.sourceOnly frame.sinkOnly frame.isolated).elements.map
          (endpointFrameGraphSign vertices permutation loops entry exit frame)).sum)).sum := by
  let weight : EndpointFramePopulation permutation loops entry exit → Int :=
    fun population => endpointFrameGraphSign vertices permutation loops entry exit population.fst population.snd
  have reindex := endpoint_entire_population_frame_reindex vertices permutation loops entry exit weight
  rw [endpointSeparatedPopulationListing, weighted_sigma_sum_integer,
    endpointFramePopulationListing, weighted_sigma_sum_integer] at reindex
  exact reindex

theorem endpoint_whole_fixed_graph_signed_frame_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) (entryFixed : permutation.forward entry = entry) (exitFixed : permutation.forward exit = exit) :
    (finiteCardinality ⟨endpointFixedGraphListing vertices permutation loops entry exit⟩ : Int) =
      ((endpointRegionFrameListing vertices permutation entry exit).elements.map (fun frame =>
        ((endpointFourRegionFixedGraphListing vertices permutation loops frame.sourceOnly frame.sinkOnly frame.isolated).elements.map
          (endpointFrameGraphSign vertices permutation loops entry exit frame)).sum)).sum :=
  (endpoint_whole_fixed_graph_positive_intersection_count vertices permutation loops entry exit entryFixed exitFixed).trans
    (endpoint_entire_signed_frame_reindex vertices permutation loops entry exit)

theorem endpoint_whole_distinct_pair_signed_frame_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) :
    (finiteCardinality ⟨doublePointedEndpointFixedGraphListing vertices permutation loops⟩ : Int) =
      ((distinctPermutationFixedPairListing vertices permutation).elements.map (fun pair =>
        ((endpointRegionFrameListing vertices permutation pair.fst.val pair.snd.val.val).elements.map (fun frame =>
          ((endpointFourRegionFixedGraphListing vertices permutation loops frame.sourceOnly frame.sinkOnly frame.isolated).elements.map
            (endpointFrameGraphSign vertices permutation loops pair.fst.val pair.snd.val.val frame)).sum)).sum)).sum := by
  rw [double_pointed_endpoint_whole_fixed_pair_count]
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair _
  exact endpoint_whole_fixed_graph_signed_frame_count vertices permutation loops pair.fst.val pair.snd.val.val
    pair.fst.property pair.snd.val.property

end ReducibleFlow.Formal

