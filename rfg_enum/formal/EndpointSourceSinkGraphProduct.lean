module
public import EndpointSourceSinkComplement

@[expose] public section

/-! Entire independent source-only/sink-only/middle graph product.
All original graph edges, loop flags, full permutations and both free
matrices are preserved. The sink matrix targets the physical sink region. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def endpointSinkInSourceComplement (permutation : LabelIso V V) (source sink : InvariantPredicate permutation) :
    InvariantPredicate (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)) :=
  invariantPredicateRestriction permutation (complementInvariantPredicate permutation source) sink

abbrev EndpointSourceSinkFixedGraph (permutation : LabelIso V V) (loops : Bool) (source sink : InvariantPredicate permutation) :=
  {graph : SccSourceFixedGraph permutation loops // SccSourceCut graph.val.val source.val ∧ SccSinkCut graph.val.val sink.val}

abbrev EndpointSourceSinkGraphData (permutation : LabelIso V V) (loops : Bool) (source sink : InvariantPredicate permutation) :=
  StrongSetFixedGraph (invariantSubsetPermutation permutation source) loops ×
    (EndpointSinkCutFixedGraph (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)) loops
      (endpointSinkInSourceComplement permutation source sink) ×
    InvariantBipartiteEdges (invariantSubsetPermutation permutation source)
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)))

def endpointSourceSinkGraphGgfData {permutation : LabelIso V V} {loops : Bool} {source sink : InvariantPredicate permutation}
    (data : EndpointSourceSinkGraphData permutation loops source sink) :
    GgfInvariantCutData permutation source (sccSourceDiscreteFamily loops)
      (fun E => sccSourceLoopFamily loops E ∧ SccSinkCut E (fun v => sink.val v.val)) :=
  (data.fst,
   ⟨⟨data.snd.fst.val.val.val, data.snd.fst.val.val.property, data.snd.fst.property⟩, data.snd.fst.val.property⟩,
   data.snd.snd)

noncomputable def endpointSourceSinkGraphJoin {permutation : LabelIso V V} {loops : Bool} {source sink : InvariantPredicate permutation}
    (disjoint : ∀ v, source.val v → ¬ sink.val v) (data : EndpointSourceSinkGraphData permutation loops source sink) :
    EndpointSourceSinkFixedGraph permutation loops source sink := by
  let joined := ggfInvariantCutJoin (endpointSourceSinkGraphGgfData data)
  have loopsWhole : sccSourceLoopFamily loops joined.val.val :=
    (scc_source_loop_family_cut_iff loops joined.val.val source.val).mpr
      ⟨joined.val.property.1.1, joined.val.property.2.1.1⟩
  have sourceCut : SccSourceCut joined.val.val source.val := ⟨joined.val.property.1.2, joined.val.property.2.2⟩
  exact ⟨⟨⟨joined.val.val, loopsWhole⟩, joined.property⟩, sourceCut,
    (endpoint_sink_cut_source_complement_iff joined.val.val source.val sink.val disjoint sourceCut).mpr joined.val.property.2.1.2⟩

def endpointSourceSinkGraphSplit {permutation : LabelIso V V} {loops : Bool} {source sink : InvariantPredicate permutation}
    (disjoint : ∀ v, source.val v → ¬ sink.val v) (graph : EndpointSourceSinkFixedGraph permutation loops source sink) :
    EndpointSourceSinkGraphData permutation loops source sink :=
  (⟨⟨inducedRelation graph.val.val.val source.val,
    ((scc_source_loop_family_cut_iff loops graph.val.val.val source.val).mp graph.val.val.property).1,
    graph.property.1.1⟩, sccSourceInducedInvariant graph.val.property source⟩,
   ⟨⟨⟨inducedRelation graph.val.val.val (fun v => ¬ source.val v),
    ((scc_source_loop_family_cut_iff loops graph.val.val.val source.val).mp graph.val.val.property).2⟩,
    sccSourceInducedInvariant graph.val.property (complementInvariantPredicate permutation source)⟩,
    (endpoint_sink_cut_source_complement_iff graph.val.val.val source.val sink.val disjoint graph.property.1).mp graph.property.2⟩,
   ⟨fun a b => graph.val.val.val a.val b.val, fun a b => graph.val.property a.val b.val⟩)

theorem endpoint_source_sink_graph_join_split {permutation : LabelIso V V} {loops : Bool} {source sink : InvariantPredicate permutation}
    (disjoint : ∀ v, source.val v → ¬ sink.val v) (graph : EndpointSourceSinkFixedGraph permutation loops source sink) :
    endpointSourceSinkGraphJoin disjoint (endpointSourceSinkGraphSplit disjoint graph) = graph := by
  classical
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext a b
  change (if first : source.val a then
    if last : source.val b then graph.val.val.val a b else graph.val.val.val a b
    else if last : source.val b then False else graph.val.val.val a b) = graph.val.val.val a b
  by_cases first : source.val a
  · rw [dite_eq_left first]
    split <;> rfl
  · rw [dite_eq_right first]
    by_cases last : source.val b
    · rw [dite_eq_left last]
      exact propext ⟨False.elim, fun edge => graph.property.1.2 a b first last edge⟩
    · rw [dite_eq_right last]

theorem endpoint_source_sink_graph_split_join {permutation : LabelIso V V} {loops : Bool} {source sink : InvariantPredicate permutation}
    (disjoint : ∀ v, source.val v → ¬ sink.val v) (data : EndpointSourceSinkGraphData permutation loops source sink) :
    endpointSourceSinkGraphSplit disjoint (endpointSourceSinkGraphJoin disjoint data) = data := by
  classical
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    exact ggf_cut_join_left (ggfInvariantCutForget (endpointSourceSinkGraphGgfData data))
  · apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      exact ggf_cut_join_right (ggfInvariantCutForget (endpointSourceSinkGraphGgfData data))
    · apply Subtype.ext
      funext a b
      change ggfCutJoinEdges (ggfInvariantCutForget (endpointSourceSinkGraphGgfData data)) a.val b.val = _
      unfold ggfCutJoinEdges
      rw [dite_eq_left a.property, dite_eq_right b.property]
      rfl

noncomputable def endpointSourceSinkGraphLabels (permutation : LabelIso V V) (loops : Bool) (source sink : InvariantPredicate permutation)
    (disjoint : ∀ v, source.val v → ¬ sink.val v) :
    LabelIso (EndpointSourceSinkFixedGraph permutation loops source sink) (EndpointSourceSinkGraphData permutation loops source sink) where
  forward := endpointSourceSinkGraphSplit disjoint
  backward := endpointSourceSinkGraphJoin disjoint
  left_inverse := endpoint_source_sink_graph_join_split disjoint
  right_inverse := endpoint_source_sink_graph_split_join disjoint

noncomputable def endpointSourceSinkFixedGraphListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (source sink : InvariantPredicate permutation) : FiniteListing (EndpointSourceSinkFixedGraph permutation loops source sink) :=
  subtypeListing (rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation) _

noncomputable def endpointSourceSinkGraphDataListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (source sink : InvariantPredicate permutation) : FiniteListing (EndpointSourceSinkGraphData permutation loops source sink) :=
  productListing (rootedGraphInvariantListing (subtypeListing vertices source.val) (sccSourceDiscreteFamily loops)
    (invariantSubsetPermutation permutation source))
    (productListing (endpointSinkCutFixedGraphListing (subtypeListing vertices (fun v => ¬ source.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)) loops
        (endpointSinkInSourceComplement permutation source sink))
      (invariantBipartiteEdgeListing (subtypeListing vertices source.val) (subtypeListing vertices (fun v => ¬ source.val v))
        (invariantSubsetPermutation permutation source)
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source))))

theorem endpoint_source_sink_graph_whole_product (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (source sink : InvariantPredicate permutation) (disjoint : ∀ v, source.val v → ¬ sink.val v) :
    finiteCardinality ⟨endpointSourceSinkFixedGraphListing vertices permutation loops source sink⟩ =
      finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing vertices source.val) (sccSourceDiscreteFamily loops)
        (invariantSubsetPermutation permutation source)⟩ *
      (finiteCardinality ⟨endpointSinkCutFixedGraphListing (subtypeListing vertices (fun v => ¬ source.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)) loops
        (endpointSinkInSourceComplement permutation source sink)⟩ *
      finiteCardinality ⟨invariantBipartiteEdgeListing (subtypeListing vertices source.val) (subtypeListing vertices (fun v => ¬ source.val v))
        (invariantSubsetPermutation permutation source)
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source))⟩) := by
  let labels := endpointSourceSinkGraphLabels permutation loops source sink disjoint
  let one := rootedGraphInvariantListing (subtypeListing vertices source.val) (sccSourceDiscreteFamily loops)
    (invariantSubsetPermutation permutation source)
  let other := endpointSinkCutFixedGraphListing (subtypeListing vertices (fun v => ¬ source.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)) loops (endpointSinkInSourceComplement permutation source sink)
  let cross := invariantBipartiteEdgeListing (subtypeListing vertices source.val) (subtypeListing vertices (fun v => ¬ source.val v))
    (invariantSubsetPermutation permutation source) (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source))
  have moved := cardinality_bijection ⟨endpointSourceSinkFixedGraphListing vertices permutation loops source sink⟩
    ⟨endpointSourceSinkGraphDataListing vertices permutation loops source sink⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact moved.trans ((cardinality_product ⟨one⟩ ⟨productListing other cross⟩ ⟨endpointSourceSinkGraphDataListing vertices permutation loops source sink⟩).trans
    (congrArg (fun count => finiteCardinality ⟨one⟩ * count) (cardinality_product ⟨other⟩ ⟨cross⟩ ⟨productListing other cross⟩)))

noncomputable def endpointSourceSinkIndependentCount (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (source sink : InvariantPredicate permutation) : Nat :=
  let restVertices := subtypeListing vertices (fun v => ¬ source.val v)
  let restPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)
  let sinkRest := endpointSinkInSourceComplement permutation source sink
  finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing vertices source.val) (sccSourceDiscreteFamily loops)
    (invariantSubsetPermutation permutation source)⟩ *
    ((finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing restVertices sinkRest.val) (sccSourceDiscreteFamily loops)
        (invariantSubsetPermutation restPermutation sinkRest)⟩ *
      (finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing restVertices (fun v => ¬ sinkRest.val v)) (sccSourceLoopFamily loops)
        (invariantSubsetPermutation restPermutation (complementInvariantPredicate restPermutation sinkRest))⟩ *
       finiteCardinality ⟨invariantBipartiteEdgeListing (subtypeListing restVertices (fun v => ¬ sinkRest.val v))
        (subtypeListing restVertices sinkRest.val)
        (invariantSubsetPermutation restPermutation (complementInvariantPredicate restPermutation sinkRest))
        (invariantSubsetPermutation restPermutation sinkRest)⟩)) *
     finiteCardinality ⟨invariantBipartiteEdgeListing (subtypeListing vertices source.val) restVertices
       (invariantSubsetPermutation permutation source) restPermutation⟩)

theorem endpoint_source_sink_whole_independent_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (source sink : InvariantPredicate permutation) (disjoint : ∀ v, source.val v → ¬ sink.val v) :
    finiteCardinality ⟨endpointSourceSinkFixedGraphListing vertices permutation loops source sink⟩ =
      endpointSourceSinkIndependentCount vertices permutation loops source sink := by
  have whole := endpoint_source_sink_graph_whole_product vertices permutation loops source sink disjoint
  have sinkModel := endpoint_sink_graph_whole_product (subtypeListing vertices (fun v => ¬ source.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source)) loops
    (endpointSinkInSourceComplement permutation source sink)
  unfold endpointSourceSinkIndependentCount
  exact whole.trans (congrArg (fun count =>
    finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing vertices source.val) (sccSourceDiscreteFamily loops)
      (invariantSubsetPermutation permutation source)⟩ *
      (count * finiteCardinality ⟨invariantBipartiteEdgeListing (subtypeListing vertices source.val)
        (subtypeListing vertices (fun v => ¬ source.val v)) (invariantSubsetPermutation permutation source)
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation source))⟩)) sinkModel)

end ReducibleFlow.Formal

