module
public import EndpointSourceSinkGraphProduct

@[expose] public section

/-! Entire isolated/source/sink/middle graph decomposition on each actual
finite invariant frame. The positive isolated Strong SET is independent
of the full source/sink cut complement, with no omitted cross arcs. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem endpoint_source_cut_isolated_complement_iff (E : V → V → Prop) (isolated selected : V → Prop)
    (disjoint : ∀ v, isolated v → ¬ selected v) (isolatedSink : SccSinkCut E isolated) :
    SccSourceCut E selected ↔ SccSourceCut (inducedRelation E (fun v => ¬ isolated v)) (fun v => selected v.val) :=
  (marked_sink_actual_cut_iff (fun a b => E b a) selected).trans
    ((endpoint_sink_cut_source_complement_iff (fun a b => E b a) isolated selected disjoint
      ((marked_sink_actual_cut_iff E isolated).mpr isolatedSink)).trans
        (marked_sink_actual_cut_iff (inducedRelation (fun a b => E b a) (fun v => ¬ isolated v))
          (fun v => selected v.val)).symm)

abbrev EndpointFourRegionFixedGraph (permutation : LabelIso V V) (loops : Bool)
    (source sink isolated : InvariantPredicate permutation) :=
  {graph : SccSourceFixedGraph permutation loops //
    SccSourceCut graph.val.val source.val ∧ SccSinkCut graph.val.val sink.val ∧
      SccSourceCut graph.val.val isolated.val ∧ SccSinkCut graph.val.val isolated.val}

abbrev EndpointFourRegionData (permutation : LabelIso V V) (loops : Bool)
    (source sink isolated : InvariantPredicate permutation) :=
  StrongSetFixedGraph (invariantSubsetPermutation permutation isolated) loops ×
    EndpointSourceSinkFixedGraph (invariantSubsetPermutation permutation (complementInvariantPredicate permutation isolated)) loops
      (endpointSinkInSourceComplement permutation isolated source) (endpointSinkInSourceComplement permutation isolated sink)

def endpointFourRegionIsolatedData {permutation : LabelIso V V} {loops : Bool}
    {source sink isolated : InvariantPredicate permutation} (data : EndpointFourRegionData permutation loops source sink isolated) :
    EndpointIsolatedGraphData permutation loops isolated := (data.fst, data.snd.val)

noncomputable def endpointFourRegionJoin {permutation : LabelIso V V} {loops : Bool}
    {source sink isolated : InvariantPredicate permutation}
    (sourceIsolatedDisjoint : ∀ v, source.val v → ¬ isolated.val v)
    (sinkIsolatedDisjoint : ∀ v, sink.val v → ¬ isolated.val v)
    (data : EndpointFourRegionData permutation loops source sink isolated) :
    EndpointFourRegionFixedGraph permutation loops source sink isolated := by
  let joined := endpointIsolatedGraphJoin (endpointFourRegionIsolatedData data)
  have ownSplit : endpointIsolatedGraphSplit joined = endpointFourRegionIsolatedData data :=
    endpoint_isolated_graph_split_join _
  have rest : (endpointIsolatedGraphSplit joined).snd.val.val = data.snd.val.val.val := congrArg (fun d => d.snd.val.val) ownSplit
  have sourceRestricted : SccSourceCut (inducedRelation joined.val.val.val (fun v => ¬ isolated.val v)) (fun v => source.val v.val) := by
    change SccSourceCut (endpointIsolatedGraphSplit joined).snd.val.val _
    rw [rest]
    exact data.snd.property.1
  have sinkRestricted : SccSinkCut (inducedRelation joined.val.val.val (fun v => ¬ isolated.val v)) (fun v => sink.val v.val) := by
    change SccSinkCut (endpointIsolatedGraphSplit joined).snd.val.val _
    rw [rest]
    exact data.snd.property.2
  exact ⟨joined.val,
    (endpoint_source_cut_isolated_complement_iff joined.val.val.val isolated.val source.val
      (fun v inside outside => sourceIsolatedDisjoint v outside inside) joined.property.2).mpr sourceRestricted,
    (endpoint_sink_cut_source_complement_iff joined.val.val.val isolated.val sink.val
      (fun v inside outside => sinkIsolatedDisjoint v outside inside) joined.property.1).mpr sinkRestricted,
    joined.property.1, joined.property.2⟩

def endpointFourRegionSplit {permutation : LabelIso V V} {loops : Bool}
    {source sink isolated : InvariantPredicate permutation}
    (sourceIsolatedDisjoint : ∀ v, source.val v → ¬ isolated.val v)
    (sinkIsolatedDisjoint : ∀ v, sink.val v → ¬ isolated.val v)
    (graph : EndpointFourRegionFixedGraph permutation loops source sink isolated) : EndpointFourRegionData permutation loops source sink isolated :=
  let part := endpointIsolatedGraphSplit ⟨graph.val, graph.property.2.2⟩
  (part.fst, ⟨part.snd,
    (endpoint_source_cut_isolated_complement_iff graph.val.val.val isolated.val source.val
      (fun v inside outside => sourceIsolatedDisjoint v outside inside) graph.property.2.2.2).mp graph.property.1,
    (endpoint_sink_cut_source_complement_iff graph.val.val.val isolated.val sink.val
      (fun v inside outside => sinkIsolatedDisjoint v outside inside) graph.property.2.2.1).mp graph.property.2.1⟩)

theorem endpoint_four_region_join_split {permutation : LabelIso V V} {loops : Bool}
    {source sink isolated : InvariantPredicate permutation}
    (sourceIsolatedDisjoint : ∀ v, source.val v → ¬ isolated.val v)
    (sinkIsolatedDisjoint : ∀ v, sink.val v → ¬ isolated.val v)
    (graph : EndpointFourRegionFixedGraph permutation loops source sink isolated) :
    endpointFourRegionJoin sourceIsolatedDisjoint sinkIsolatedDisjoint
      (endpointFourRegionSplit sourceIsolatedDisjoint sinkIsolatedDisjoint graph) = graph := by
  apply Subtype.ext
  change (endpointIsolatedGraphJoin (endpointIsolatedGraphSplit
    (⟨graph.val, graph.property.2.2⟩ : EndpointIsolatedFixedGraph permutation loops isolated))).val = graph.val
  exact congrArg (fun value : EndpointIsolatedFixedGraph permutation loops isolated => value.val)
    (endpoint_isolated_graph_join_split ⟨graph.val, graph.property.2.2⟩)

theorem endpoint_four_region_split_join {permutation : LabelIso V V} {loops : Bool}
    {source sink isolated : InvariantPredicate permutation}
    (sourceIsolatedDisjoint : ∀ v, source.val v → ¬ isolated.val v)
    (sinkIsolatedDisjoint : ∀ v, sink.val v → ¬ isolated.val v)
    (data : EndpointFourRegionData permutation loops source sink isolated) :
    endpointFourRegionSplit sourceIsolatedDisjoint sinkIsolatedDisjoint
      (endpointFourRegionJoin sourceIsolatedDisjoint sinkIsolatedDisjoint data) = data := by
  have same := endpoint_isolated_graph_split_join (endpointFourRegionIsolatedData data)
  apply Prod.ext
  · change (endpointIsolatedGraphSplit (endpointIsolatedGraphJoin (endpointFourRegionIsolatedData data))).fst = data.fst
    exact congrArg Prod.fst same
  · apply Subtype.ext
    change (endpointIsolatedGraphSplit (endpointIsolatedGraphJoin (endpointFourRegionIsolatedData data))).snd = data.snd.val
    exact congrArg Prod.snd same

noncomputable def endpointFourRegionLabels (permutation : LabelIso V V) (loops : Bool)
    (source sink isolated : InvariantPredicate permutation)
    (sourceIsolatedDisjoint : ∀ v, source.val v → ¬ isolated.val v)
    (sinkIsolatedDisjoint : ∀ v, sink.val v → ¬ isolated.val v) :
    LabelIso (EndpointFourRegionFixedGraph permutation loops source sink isolated) (EndpointFourRegionData permutation loops source sink isolated) where
  forward := endpointFourRegionSplit sourceIsolatedDisjoint sinkIsolatedDisjoint
  backward := endpointFourRegionJoin sourceIsolatedDisjoint sinkIsolatedDisjoint
  left_inverse := endpoint_four_region_join_split sourceIsolatedDisjoint sinkIsolatedDisjoint
  right_inverse := endpoint_four_region_split_join sourceIsolatedDisjoint sinkIsolatedDisjoint

noncomputable def endpointFourRegionFixedGraphListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (source sink isolated : InvariantPredicate permutation) : FiniteListing (EndpointFourRegionFixedGraph permutation loops source sink isolated) :=
  subtypeListing (rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation) _

noncomputable def endpointFourRegionDataListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (source sink isolated : InvariantPredicate permutation) : FiniteListing (EndpointFourRegionData permutation loops source sink isolated) :=
  productListing (rootedGraphInvariantListing (subtypeListing vertices isolated.val) (sccSourceDiscreteFamily loops)
    (invariantSubsetPermutation permutation isolated))
    (endpointSourceSinkFixedGraphListing (subtypeListing vertices (fun v => ¬ isolated.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation isolated)) loops
      (endpointSinkInSourceComplement permutation isolated source) (endpointSinkInSourceComplement permutation isolated sink))

theorem endpoint_four_region_whole_product (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (source sink isolated : InvariantPredicate permutation)
    (sourceIsolatedDisjoint : ∀ v, source.val v → ¬ isolated.val v)
    (sinkIsolatedDisjoint : ∀ v, sink.val v → ¬ isolated.val v) :
    finiteCardinality ⟨endpointFourRegionFixedGraphListing vertices permutation loops source sink isolated⟩ =
      finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing vertices isolated.val) (sccSourceDiscreteFamily loops)
        (invariantSubsetPermutation permutation isolated)⟩ *
      finiteCardinality ⟨endpointSourceSinkFixedGraphListing (subtypeListing vertices (fun v => ¬ isolated.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation isolated)) loops
        (endpointSinkInSourceComplement permutation isolated source) (endpointSinkInSourceComplement permutation isolated sink)⟩ := by
  let labels := endpointFourRegionLabels permutation loops source sink isolated sourceIsolatedDisjoint sinkIsolatedDisjoint
  exact (cardinality_bijection _ ⟨endpointFourRegionDataListing vertices permutation loops source sink isolated⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans (cardinality_product _ _ _)

theorem endpoint_four_region_whole_independent_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (source sink isolated : InvariantPredicate permutation)
    (sourceSinkDisjoint : ∀ v, source.val v → ¬ sink.val v)
    (sourceIsolatedDisjoint : ∀ v, source.val v → ¬ isolated.val v)
    (sinkIsolatedDisjoint : ∀ v, sink.val v → ¬ isolated.val v) :
    finiteCardinality ⟨endpointFourRegionFixedGraphListing vertices permutation loops source sink isolated⟩ =
      finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing vertices isolated.val) (sccSourceDiscreteFamily loops)
        (invariantSubsetPermutation permutation isolated)⟩ *
      endpointSourceSinkIndependentCount (subtypeListing vertices (fun v => ¬ isolated.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation isolated)) loops
        (endpointSinkInSourceComplement permutation isolated source) (endpointSinkInSourceComplement permutation isolated sink) := by
  have whole := endpoint_four_region_whole_product vertices permutation loops source sink isolated sourceIsolatedDisjoint sinkIsolatedDisjoint
  have restModel := endpoint_source_sink_whole_independent_count (subtypeListing vertices (fun v => ¬ isolated.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation isolated)) loops
    (endpointSinkInSourceComplement permutation isolated source) (endpointSinkInSourceComplement permutation isolated sink)
    (fun v one two => sourceSinkDisjoint v.val one two)
  exact whole.trans (congrArg (fun count => finiteCardinality ⟨rootedGraphInvariantListing
    (subtypeListing vertices isolated.val) (sccSourceDiscreteFamily loops) (invariantSubsetPermutation permutation isolated)⟩ * count) restModel)

def endpointSeparatedFourRegionGraph {permutation : LabelIso V V} {loops : Bool} {entry exit : V}
    (graph : SccSourceFixedGraph permutation loops) (data : EndpointSeparatedCuts permutation graph.val.val entry exit) :
    EndpointFourRegionFixedGraph permutation loops data.sourceOnly data.sinkOnly data.isolated :=
  ⟨graph, data.sourceCut, data.sinkCut, data.isolatedSource, data.isolatedSink⟩

theorem endpoint_separated_actual_four_region_isolated_getter {permutation : LabelIso V V} {loops : Bool} {entry exit : V}
    (graph : SccSourceFixedGraph permutation loops) (data : EndpointSeparatedCuts permutation graph.val.val entry exit) :
    (endpointFourRegionSplit data.sourceIsolatedDisjoint data.sinkIsolatedDisjoint
      (endpointSeparatedFourRegionGraph graph data)).fst.val.val = inducedRelation graph.val.val data.isolated.val := rfl

theorem endpoint_separated_actual_four_region_source_sink_getter {permutation : LabelIso V V} {loops : Bool} {entry exit : V}
    (graph : SccSourceFixedGraph permutation loops) (data : EndpointSeparatedCuts permutation graph.val.val entry exit) :
    (endpointFourRegionSplit data.sourceIsolatedDisjoint data.sinkIsolatedDisjoint
      (endpointSeparatedFourRegionGraph graph data)).snd.val.val.val =
      inducedRelation graph.val.val (fun v => ¬ data.isolated.val v) := rfl

end ReducibleFlow.Formal

