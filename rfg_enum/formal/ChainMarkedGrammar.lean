module
public import ReturnLeafCounting
public import TreeCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def ChainMarkedGrammar (V : Type u) (h : V) :=
  {pair : FlatGrammarData V h × V // pair.2 ≠ h ∧ AllUpTreeChain pair.1.tree pair.1.focus pair.2}

theorem flat_all_up_extracted_chain (vertices : FiniteListing V) (h : V)
    (graph : ValidFlatGraph V h) (point : V) :
    FlatAllUpPoint vertices h graph point ↔
      AllUpTreeChain (flatGraphToGrammar vertices.elements vertices.complete graph).tree
        (flatGraphToGrammar vertices.elements vertices.complete graph).focus point := by
  let data := flatGraphToGrammar vertices.elements vertices.complete graph
  let resolved := resolveTreeFocus data.tree vertices.elements vertices.complete data.focus
  have compiled : grammarRelation data resolved = graph.val :=
    congrArg Subtype.val ((flat_grammar_bijection vertices.elements vertices.complete).2 graph)
  have grammarCriterion := grammar_return_attachment_iff (u := point) data vertices.elements vertices.complete resolved
  rw [compiled] at grammarCriterion
  have graphCriterion := (return_attachment_characterization vertices.elements vertices.complete
    graph.property.1 graph.property.2.1 graph.property.2.2.1 graph.property.2.2.2).2 point
  exact graphCriterion.symm.trans grammarCriterion

noncomputable def markedGraphToGrammar {h : V} (vertices : FiniteListing V)
    (pair : ChainMarkedFlatGraph vertices h) : ChainMarkedGrammar V h :=
  ⟨(flatGraphToGrammar vertices.elements vertices.complete pair.val.1, pair.val.2),
    pair.property.1, (flat_all_up_extracted_chain vertices h pair.val.1 pair.val.2).mp pair.property.2⟩

noncomputable def markedGrammarToGraph {h : V} (vertices : FiniteListing V)
    (pair : ChainMarkedGrammar V h) : ChainMarkedFlatGraph vertices h := by
  let graph := grammarToFlatGraph vertices.elements vertices.complete pair.val.1
  refine ⟨(graph, pair.val.2), pair.property.1, ?_⟩
  apply (flat_all_up_extracted_chain vertices h graph pair.val.2).mpr
  rw [(flat_grammar_bijection vertices.elements vertices.complete).1 pair.val.1]
  exact pair.property.2

theorem marked_graph_grammar_graph {h : V} (vertices : FiniteListing V)
    (pair : ChainMarkedFlatGraph vertices h) :
    markedGrammarToGraph vertices (markedGraphToGrammar vertices pair) = pair := by
  apply Subtype.ext
  apply Prod.ext
  · exact (flat_grammar_bijection vertices.elements vertices.complete).2 pair.val.1
  · rfl

theorem marked_grammar_graph_grammar {h : V} (vertices : FiniteListing V)
    (pair : ChainMarkedGrammar V h) :
    markedGraphToGrammar vertices (markedGrammarToGraph vertices pair) = pair := by
  apply Subtype.ext
  apply Prod.ext
  · exact (flat_grammar_bijection vertices.elements vertices.complete).1 pair.val.1
  · rfl

noncomputable def chainMarkedGrammarListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (ChainMarkedGrammar V h) :=
  subtypeListing (productListing (flatGrammarListing vertices h) vertices) _

theorem chain_marked_graph_grammar_count (vertices : FiniteListing V) (h : V) :
    finiteCardinality (chain_marked_flat_graphs_finite vertices h) =
      finiteCardinality ⟨chainMarkedGrammarListing vertices h⟩ :=
  cardinality_bijection _ _ (markedGraphToGrammar vertices) (markedGrammarToGraph vertices)
    (marked_graph_grammar_graph vertices) (marked_grammar_graph_grammar vertices)

end ReducibleFlow.Formal

