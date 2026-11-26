module
public import ReturnLeafEncoding
public import SumCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem valid_flat_graphs_finite (vertices : FiniteListing V) (h : V) :
    Nonempty (FiniteListing (ValidFlatGraph V h)) :=
  graph_family_finite vertices _

noncomputable def optionVertexListing (vertices : FiniteListing V) : FiniteListing (Option V) :=
  listingFromCover (attachReturnVertices vertices.elements)
    (attach_return_vertices_complete vertices.elements vertices.complete)

theorem return_leaf_graphs_finite (vertices : FiniteListing V) (h : V) :
    Nonempty (FiniteListing (ReturnLeafGraph V h)) :=
  graph_family_finite (optionVertexListing vertices) _

theorem flat_return_pairs_finite (vertices : FiniteListing V) (h : V) :
    Nonempty (FiniteListing (FlatReturnPair V h)) :=
  ⟨subtypeListing (productListing (Classical.choice (valid_flat_graphs_finite vertices h)) vertices) _⟩

def RootReturnPair (V : Type u) (h : V) := {pair : FlatReturnPair V h // pair.val.2 = h}
def NonRootReturnPair (V : Type u) (h : V) := {pair : FlatReturnPair V h // pair.val.2 ≠ h}

theorem root_return_pairs_finite (vertices : FiniteListing V) (h : V) :
    Nonempty (FiniteListing (RootReturnPair V h)) :=
  ⟨subtypeListing (Classical.choice (flat_return_pairs_finite vertices h)) _⟩

theorem nonroot_return_pairs_finite (vertices : FiniteListing V) (h : V) :
    Nonempty (FiniteListing (NonRootReturnPair V h)) :=
  ⟨subtypeListing (Classical.choice (flat_return_pairs_finite vertices h)) _⟩

def FlatAllUpPoint (vertices : FiniteListing V) (h : V) (graph : ValidFlatGraph V h) (point : V) : Prop :=
  ∀ x, x ≠ h → Dominates graph.val h x point →
    coneFocus (canonicalDominatorParents vertices.elements vertices.complete (graph.property.1 h))
      (canonicalConeEscapes vertices.elements vertices.complete graph.property.1 graph.property.2.1
        graph.property.2.2.2) x = none

def ChainMarkedFlatGraph (vertices : FiniteListing V) (h : V) :=
  {pair : ValidFlatGraph V h × V // pair.2 ≠ h ∧ FlatAllUpPoint vertices h pair.1 pair.2}

theorem chain_marked_flat_graphs_finite (vertices : FiniteListing V) (h : V) :
    Nonempty (FiniteListing (ChainMarkedFlatGraph vertices h)) :=
  ⟨subtypeListing (productListing (Classical.choice (valid_flat_graphs_finite vertices h)) vertices) _⟩

noncomputable def flatGraphToRootReturnPair (vertices : FiniteListing V) {h : V}
    (graph : ValidFlatGraph V h) : RootReturnPair V h := by
  have valid := (return_attachment_characterization vertices.elements vertices.complete graph.property.1
    graph.property.2.1 graph.property.2.2.1 graph.property.2.2.2).1
  exact ⟨⟨(graph, h), valid⟩, rfl⟩

def rootReturnPairToFlatGraph {h : V} (pair : RootReturnPair V h) : ValidFlatGraph V h := pair.val.val.1

theorem root_return_graph_root {h : V} (vertices : FiniteListing V) (pair : RootReturnPair V h) :
    flatGraphToRootReturnPair vertices (rootReturnPairToFlatGraph pair) = pair := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact pair.property.symm

theorem flat_graph_root_graph {h : V} (vertices : FiniteListing V) (graph : ValidFlatGraph V h) :
    rootReturnPairToFlatGraph (flatGraphToRootReturnPair vertices graph) = graph := rfl

noncomputable def nonrootReturnToChainMarked {h : V} (vertices : FiniteListing V)
    (pair : NonRootReturnPair V h) : ChainMarkedFlatGraph vertices h := by
  let graph := pair.val.val.1
  let point := pair.val.val.2
  have criterion := (return_attachment_characterization vertices.elements vertices.complete graph.property.1
    graph.property.2.1 graph.property.2.2.1 graph.property.2.2.2).2 point
  exact ⟨(graph, point), pair.property, criterion.mp pair.val.property⟩

noncomputable def chainMarkedToNonrootReturn {h : V} (vertices : FiniteListing V)
    (pair : ChainMarkedFlatGraph vertices h) : NonRootReturnPair V h := by
  let graph := pair.val.1
  let point := pair.val.2
  have criterion := (return_attachment_characterization vertices.elements vertices.complete graph.property.1
    graph.property.2.1 graph.property.2.2.1 graph.property.2.2.2).2 point
  exact ⟨⟨(graph, point), criterion.mpr pair.property.2⟩, pair.property.1⟩

theorem nonroot_chain_nonroot {h : V} (vertices : FiniteListing V) (pair : NonRootReturnPair V h) :
    chainMarkedToNonrootReturn vertices (nonrootReturnToChainMarked vertices pair) = pair := by
  apply Subtype.ext
  apply Subtype.ext
  rfl

theorem chain_nonroot_chain {h : V} (vertices : FiniteListing V) (pair : ChainMarkedFlatGraph vertices h) :
    nonrootReturnToChainMarked vertices (chainMarkedToNonrootReturn vertices pair) = pair := by
  apply Subtype.ext
  rfl

/-- Exact natural-number identity for the actual return-graph family:
the root attachment contributes one copy of the flat family, while the
other attachments are exactly the all-UP marked flat graphs. No formal
power-series substitution or coefficient evaluation is presumed here. -/
theorem return_leaf_count_split (vertices : FiniteListing V) (h : V) :
    finiteCardinality (return_leaf_graphs_finite vertices h) =
      finiteCardinality (valid_flat_graphs_finite vertices h) +
        finiteCardinality (chain_marked_flat_graphs_finite vertices h) := by
  have leafPair := cardinality_bijection (return_leaf_graphs_finite vertices h)
    (flat_return_pairs_finite vertices h) (returnLeafToPair vertices.elements vertices.complete) returnPairToLeaf
    (return_leaf_pair_leaf vertices.elements vertices.complete) (return_pair_leaf_pair vertices.elements vertices.complete)
  have split : finiteCardinality (flat_return_pairs_finite vertices h) =
      finiteCardinality (root_return_pairs_finite vertices h) +
        finiteCardinality (nonroot_return_pairs_finite vertices h) :=
    cardinality_predicate_split (flat_return_pairs_finite vertices h)
      (fun pair : FlatReturnPair V h => pair.val.2 = h)
      (root_return_pairs_finite vertices h) (nonroot_return_pairs_finite vertices h)
  have rootGraph := cardinality_bijection (root_return_pairs_finite vertices h)
    (valid_flat_graphs_finite vertices h) rootReturnPairToFlatGraph (flatGraphToRootReturnPair vertices)
    (root_return_graph_root vertices) (flat_graph_root_graph vertices)
  have marked := cardinality_bijection (nonroot_return_pairs_finite vertices h)
    (chain_marked_flat_graphs_finite vertices h) (nonrootReturnToChainMarked vertices) (chainMarkedToNonrootReturn vertices)
    (nonroot_chain_nonroot vertices) (chain_nonroot_chain vertices)
  rw [rootGraph, marked] at split
  exact leafPair.trans split

end ReducibleFlow.Formal

