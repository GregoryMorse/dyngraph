module
public import EndpointIsolatedGraphProduct

@[expose] public section

/-! Whole literal sink-SCC graph cut and its independent graph/edge
product. The free matrix is COMPLEMENT -> SINK; the reused source-GGF
matrix is its explicit transpose, preserving full physical orientation. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem endpoint_loop_family_reverse_iff (loops : Bool) (E : V → V → Prop) :
    sccSourceLoopFamily loops (fun a b => E b a) ↔ sccSourceLoopFamily loops E := by
  cases loops <;> rfl

theorem endpoint_discrete_family_reverse_iff (loops : Bool) (E : V → V → Prop) :
    sccSourceDiscreteFamily loops (fun a b => E b a) ↔ sccSourceDiscreteFamily loops E :=
  and_congr (endpoint_loop_family_reverse_iff loops E) (endpoint_discrete_reverse_iff E)

abbrev EndpointSinkCutFixedGraph (permutation : LabelIso V V) (loops : Bool) (selected : InvariantPredicate permutation) :=
  {graph : SccSourceFixedGraph permutation loops // SccSinkCut graph.val.val selected.val}

abbrev EndpointSinkGraphData (permutation : LabelIso V V) (loops : Bool) (selected : InvariantPredicate permutation) :=
  StrongSetFixedGraph (invariantSubsetPermutation permutation selected) loops ×
    (SccSourceFixedGraph (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) loops ×
      InvariantBipartiteEdges (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
        (invariantSubsetPermutation permutation selected))

def endpointSinkGraphReverseGgfData {permutation : LabelIso V V} {loops : Bool} {selected : InvariantPredicate permutation}
    (data : EndpointSinkGraphData permutation loops selected) :
    GgfInvariantCutData permutation selected (sccSourceDiscreteFamily loops) (sccSourceLoopFamily loops) :=
  (⟨⟨fun a b => data.fst.val.val b a, (endpoint_discrete_family_reverse_iff loops data.fst.val.val).mpr data.fst.val.property⟩,
    endpoint_reverse_invariant _ _ data.fst.property⟩,
   ⟨⟨fun a b => data.snd.fst.val.val b a, (endpoint_loop_family_reverse_iff loops data.snd.fst.val.val).mpr data.snd.fst.val.property⟩,
    endpoint_reverse_invariant _ _ data.snd.fst.property⟩,
   ⟨fun sink other => data.snd.snd.val other sink, fun sink other => data.snd.snd.property other sink⟩)

noncomputable def endpointSinkGraphJoin {permutation : LabelIso V V} {loops : Bool} {selected : InvariantPredicate permutation}
    (data : EndpointSinkGraphData permutation loops selected) : EndpointSinkCutFixedGraph permutation loops selected := by
  let joined := ggfInvariantCutJoin (endpointSinkGraphReverseGgfData data)
  have loopsWhole : sccSourceLoopFamily loops joined.val.val :=
    (scc_source_loop_family_cut_iff loops joined.val.val selected.val).mpr
      ⟨joined.val.property.1.1, joined.val.property.2.1⟩
  exact ⟨⟨⟨fun a b => joined.val.val b a, (endpoint_loop_family_reverse_iff loops joined.val.val).mpr loopsWhole⟩,
    endpoint_reverse_invariant _ _ joined.property⟩,
    (marked_sink_actual_cut_iff (fun a b => joined.val.val b a) selected.val).mp
      ⟨joined.val.property.1.2, joined.val.property.2.2⟩⟩

def endpointSinkGraphSplit {permutation : LabelIso V V} {loops : Bool} {selected : InvariantPredicate permutation}
    (graph : EndpointSinkCutFixedGraph permutation loops selected) : EndpointSinkGraphData permutation loops selected :=
  (⟨⟨inducedRelation graph.val.val.val selected.val,
    ((scc_source_loop_family_cut_iff loops graph.val.val.val selected.val).mp graph.val.val.property).1,
    graph.property.1⟩, sccSourceInducedInvariant graph.val.property selected⟩,
   ⟨⟨inducedRelation graph.val.val.val (fun v => ¬ selected.val v),
    ((scc_source_loop_family_cut_iff loops graph.val.val.val selected.val).mp graph.val.val.property).2⟩,
    sccSourceInducedInvariant graph.val.property (complementInvariantPredicate permutation selected)⟩,
   ⟨fun other sink => graph.val.val.val other.val sink.val, fun other sink => graph.val.property other.val sink.val⟩)

theorem endpoint_sink_graph_join_split {permutation : LabelIso V V} {loops : Bool} {selected : InvariantPredicate permutation}
    (graph : EndpointSinkCutFixedGraph permutation loops selected) : endpointSinkGraphJoin (endpointSinkGraphSplit graph) = graph := by
  classical
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext a b
  change (if last : selected.val b then
    if first : selected.val a then graph.val.val.val a b else graph.val.val.val a b
    else if first : selected.val a then False else graph.val.val.val a b) = graph.val.val.val a b
  by_cases last : selected.val b
  · rw [dite_eq_left last]
    split <;> rfl
  · rw [dite_eq_right last]
    by_cases first : selected.val a
    · rw [dite_eq_left first]
      exact propext ⟨False.elim, fun edge => graph.property.2 a b first last edge⟩
    · rw [dite_eq_right first]

theorem endpoint_sink_graph_split_join {permutation : LabelIso V V} {loops : Bool} {selected : InvariantPredicate permutation}
    (data : EndpointSinkGraphData permutation loops selected) : endpointSinkGraphSplit (endpointSinkGraphJoin data) = data := by
  classical
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    funext a b
    exact congrFun (congrFun (ggf_cut_join_left (ggfInvariantCutForget (endpointSinkGraphReverseGgfData data))) b) a
  · apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      funext a b
      exact congrFun (congrFun (ggf_cut_join_right (ggfInvariantCutForget (endpointSinkGraphReverseGgfData data))) b) a
    · apply Subtype.ext
      funext other sink
      change ggfCutJoinEdges (ggfInvariantCutForget (endpointSinkGraphReverseGgfData data)) sink.val other.val = _
      unfold ggfCutJoinEdges
      rw [dite_eq_left sink.property, dite_eq_right other.property]
      rfl

noncomputable def endpointSinkGraphLabels (permutation : LabelIso V V) (loops : Bool) (selected : InvariantPredicate permutation) :
    LabelIso (EndpointSinkCutFixedGraph permutation loops selected) (EndpointSinkGraphData permutation loops selected) where
  forward := endpointSinkGraphSplit
  backward := endpointSinkGraphJoin
  left_inverse := endpoint_sink_graph_join_split
  right_inverse := endpoint_sink_graph_split_join

noncomputable def endpointSinkCutFixedGraphListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (selected : InvariantPredicate permutation) : FiniteListing (EndpointSinkCutFixedGraph permutation loops selected) :=
  subtypeListing (rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation) _

noncomputable def endpointSinkGraphDataListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (selected : InvariantPredicate permutation) : FiniteListing (EndpointSinkGraphData permutation loops selected) :=
  productListing (rootedGraphInvariantListing (subtypeListing vertices selected.val) (sccSourceDiscreteFamily loops)
    (invariantSubsetPermutation permutation selected))
    (productListing (rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v)) (sccSourceLoopFamily loops)
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))
      (invariantBipartiteEdgeListing (subtypeListing vertices (fun v => ¬ selected.val v)) (subtypeListing vertices selected.val)
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
        (invariantSubsetPermutation permutation selected)))

theorem endpoint_sink_graph_whole_product (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (selected : InvariantPredicate permutation) :
    finiteCardinality ⟨endpointSinkCutFixedGraphListing vertices permutation loops selected⟩ =
      finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing vertices selected.val) (sccSourceDiscreteFamily loops)
        (invariantSubsetPermutation permutation selected)⟩ *
      (finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v)) (sccSourceLoopFamily loops)
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))⟩ *
      finiteCardinality ⟨invariantBipartiteEdgeListing (subtypeListing vertices (fun v => ¬ selected.val v)) (subtypeListing vertices selected.val)
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
        (invariantSubsetPermutation permutation selected)⟩) := by
  let labels := endpointSinkGraphLabels permutation loops selected
  have moved := cardinality_bijection ⟨endpointSinkCutFixedGraphListing vertices permutation loops selected⟩ ⟨endpointSinkGraphDataListing vertices permutation loops selected⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  let one := rootedGraphInvariantListing (subtypeListing vertices selected.val) (sccSourceDiscreteFamily loops)
    (invariantSubsetPermutation permutation selected)
  let other := rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v)) (sccSourceLoopFamily loops)
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
  let cross := invariantBipartiteEdgeListing (subtypeListing vertices (fun v => ¬ selected.val v)) (subtypeListing vertices selected.val)
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) (invariantSubsetPermutation permutation selected)
  exact moved.trans ((cardinality_product ⟨one⟩ ⟨productListing other cross⟩ ⟨endpointSinkGraphDataListing vertices permutation loops selected⟩).trans
    (congrArg (fun count => finiteCardinality ⟨one⟩ * count)
      (cardinality_product ⟨other⟩ ⟨cross⟩ ⟨productListing other cross⟩)))

end ReducibleFlow.Formal

