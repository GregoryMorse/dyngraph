module
public import EndpointOverlapSignFactor

@[expose] public section

/-! Whole actual isolated-bundle graph product, retaining every internal
strong block, full invariant complement and BOTH loop conventions.
The intersection factor is a genuine positive Strong SET graph family. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev EndpointIsolatedFixedGraph (permutation : LabelIso V V) (loops : Bool) (selected : InvariantPredicate permutation) :=
  {graph : SccSourceFixedGraph permutation loops //
    SccSourceCut graph.val.val selected.val ∧ SccSinkCut graph.val.val selected.val}

abbrev EndpointIsolatedGraphData (permutation : LabelIso V V) (loops : Bool) (selected : InvariantPredicate permutation) :=
  StrongSetFixedGraph (invariantSubsetPermutation permutation selected) loops ×
    SccSourceFixedGraph (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) loops

def endpointIsolatedGraphGgfData {permutation : LabelIso V V} {loops : Bool} {selected : InvariantPredicate permutation}
    (data : EndpointIsolatedGraphData permutation loops selected) :
    GgfInvariantCutData permutation selected (sccSourceDiscreteFamily loops) (sccSourceLoopFamily loops) :=
  (data.fst, data.snd, ⟨fun _ _ => False, fun _ _ => Iff.rfl⟩)

noncomputable def endpointIsolatedGraphJoin {permutation : LabelIso V V} {loops : Bool} {selected : InvariantPredicate permutation}
    (data : EndpointIsolatedGraphData permutation loops selected) : EndpointIsolatedFixedGraph permutation loops selected := by
  let joined := ggfInvariantCutJoin (endpointIsolatedGraphGgfData data)
  have loopsWhole : sccSourceLoopFamily loops joined.val.val :=
    (scc_source_loop_family_cut_iff loops joined.val.val selected.val).mpr
      ⟨joined.val.property.1.1, joined.val.property.2.1⟩
  refine ⟨⟨⟨joined.val.val, loopsWhole⟩, joined.property⟩,
    ⟨joined.val.property.1.2, joined.val.property.2.2⟩, joined.val.property.1.2, ?_⟩
  classical
  intro a b inside outside
  change ¬ ggfCutJoinEdges (ggfInvariantCutForget (endpointIsolatedGraphGgfData data)) a b
  unfold ggfCutJoinEdges
  rw [dite_eq_left inside, dite_eq_right outside]
  exact fun impossible => impossible

def endpointIsolatedGraphSplit {permutation : LabelIso V V} {loops : Bool} {selected : InvariantPredicate permutation}
    (graph : EndpointIsolatedFixedGraph permutation loops selected) : EndpointIsolatedGraphData permutation loops selected :=
  (⟨⟨inducedRelation graph.val.val.val selected.val,
    ((scc_source_loop_family_cut_iff loops graph.val.val.val selected.val).mp graph.val.val.property).1,
    graph.property.1.1⟩, sccSourceInducedInvariant graph.val.property selected⟩,
   ⟨⟨inducedRelation graph.val.val.val (fun v => ¬ selected.val v),
    ((scc_source_loop_family_cut_iff loops graph.val.val.val selected.val).mp graph.val.val.property).2⟩,
    sccSourceInducedInvariant graph.val.property (complementInvariantPredicate permutation selected)⟩)

theorem endpoint_isolated_graph_join_split {permutation : LabelIso V V} {loops : Bool} {selected : InvariantPredicate permutation}
    (graph : EndpointIsolatedFixedGraph permutation loops selected) : endpointIsolatedGraphJoin (endpointIsolatedGraphSplit graph) = graph := by
  classical
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext a b
  change (if first : selected.val a then
    if last : selected.val b then graph.val.val.val a b else False
    else if last : selected.val b then False else graph.val.val.val a b) = graph.val.val.val a b
  by_cases first : selected.val a
  · rw [dite_eq_left first]
    by_cases last : selected.val b
    · rw [dite_eq_left last]
    · rw [dite_eq_right last]
      exact propext ⟨False.elim, fun edge => graph.property.2.2 a b first last edge⟩
  · rw [dite_eq_right first]
    by_cases last : selected.val b
    · rw [dite_eq_left last]
      exact propext ⟨False.elim, fun edge => graph.property.1.2 a b first last edge⟩
    · rw [dite_eq_right last]

theorem endpoint_isolated_graph_split_join {permutation : LabelIso V V} {loops : Bool} {selected : InvariantPredicate permutation}
    (data : EndpointIsolatedGraphData permutation loops selected) : endpointIsolatedGraphSplit (endpointIsolatedGraphJoin data) = data := by
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    exact ggf_cut_join_left (ggfInvariantCutForget (endpointIsolatedGraphGgfData data))
  · apply Subtype.ext
    apply Subtype.ext
    exact ggf_cut_join_right (ggfInvariantCutForget (endpointIsolatedGraphGgfData data))

noncomputable def endpointIsolatedGraphLabels (permutation : LabelIso V V) (loops : Bool) (selected : InvariantPredicate permutation) :
    LabelIso (EndpointIsolatedFixedGraph permutation loops selected) (EndpointIsolatedGraphData permutation loops selected) where
  forward := endpointIsolatedGraphSplit
  backward := endpointIsolatedGraphJoin
  left_inverse := endpoint_isolated_graph_join_split
  right_inverse := endpoint_isolated_graph_split_join

noncomputable def endpointIsolatedFixedGraphListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (selected : InvariantPredicate permutation) : FiniteListing (EndpointIsolatedFixedGraph permutation loops selected) :=
  subtypeListing (rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation) _

noncomputable def endpointIsolatedGraphDataListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (selected : InvariantPredicate permutation) : FiniteListing (EndpointIsolatedGraphData permutation loops selected) :=
  productListing (rootedGraphInvariantListing (subtypeListing vertices selected.val) (sccSourceDiscreteFamily loops)
    (invariantSubsetPermutation permutation selected))
    (rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v)) (sccSourceLoopFamily loops)
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))

theorem endpoint_isolated_graph_whole_positive_product (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (selected : InvariantPredicate permutation) :
    finiteCardinality ⟨endpointIsolatedFixedGraphListing vertices permutation loops selected⟩ =
      finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing vertices selected.val) (sccSourceDiscreteFamily loops)
        (invariantSubsetPermutation permutation selected)⟩ *
      finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v)) (sccSourceLoopFamily loops)
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))⟩ := by
  let labels := endpointIsolatedGraphLabels permutation loops selected
  exact (cardinality_bijection _ ⟨endpointIsolatedGraphDataListing vertices permutation loops selected⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans (cardinality_product _ _ _)

def endpointSeparatedIsolatedGraph {permutation : LabelIso V V} {loops : Bool} {entry exit : V}
    (graph : SccSourceFixedGraph permutation loops)
    (data : EndpointSeparatedCuts permutation graph.val.val entry exit) : EndpointIsolatedFixedGraph permutation loops data.isolated :=
  ⟨graph, data.isolatedSource, data.isolatedSink⟩

theorem endpoint_separated_actual_isolated_strong_set_getter {permutation : LabelIso V V} {loops : Bool} {entry exit : V}
    (graph : SccSourceFixedGraph permutation loops) (data : EndpointSeparatedCuts permutation graph.val.val entry exit) :
    (endpointIsolatedGraphSplit (endpointSeparatedIsolatedGraph graph data)).fst.val.val =
      inducedRelation graph.val.val data.isolated.val := rfl

theorem endpoint_separated_actual_isolated_strong_atoms_exact {permutation : LabelIso V V} {loops : Bool} {entry exit : V}
    (graph : SccSourceFixedGraph permutation loops) (data : EndpointSeparatedCuts permutation graph.val.val entry exit) :
    (strongSetEquivariantUnderlying (strongSetFixedExtract
      (endpointIsolatedGraphSplit (endpointSeparatedIsolatedGraph graph data)).fst)).relation =
      inducedRelation graph.val.val data.isolated.val := by
  rw [strong_set_equivariant_underlying_extract]
  exact strong_set_extract_relation _

end ReducibleFlow.Formal

