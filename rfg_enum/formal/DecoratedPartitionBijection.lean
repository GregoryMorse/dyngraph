module
public import GraftInjectivity

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def grammarToDecoratedPartition {h : V} (listing : FiniteListing V)
    (data : FlatGrammarData V h) : DecoratedPartition V h :=
  extractDecoratedPartition listing (extractTreeLocals listing data)

theorem graft_extract_decorated {h : V} (listing : FiniteListing V) (data : FlatGrammarData V h) :
    graftDecoratedGrammar (grammarToDecoratedPartition listing data) = data :=
  (graft_extracted_grammar listing (extractTreeLocals listing data)).trans
    (assemble_extract_tree_locals listing data)

theorem extract_graft_decorated {h : V} (listing : FiniteListing V) (inputs : DecoratedPartition V h) :
    grammarToDecoratedPartition listing (graftDecoratedGrammar inputs) = inputs := by
  apply decorated_graft_grammar_injective listing
  exact graft_extract_decorated listing (graftDecoratedGrammar inputs)

noncomputable def flatGraphToDecoratedPartition {h : V} (listing : FiniteListing V)
    (graph : ValidFlatGraph V h) : DecoratedPartition V h :=
  grammarToDecoratedPartition listing (flatGraphToGrammar listing.elements listing.complete graph)

theorem decorated_graph_decorated {h : V} (listing : FiniteListing V) (inputs : DecoratedPartition V h) :
    flatGraphToDecoratedPartition listing (graftDecoratedGraph listing inputs) = inputs := by
  unfold flatGraphToDecoratedPartition graftDecoratedGraph
  rw [(flat_grammar_bijection listing.elements listing.complete).1]
  exact extract_graft_decorated listing inputs

theorem graph_decorated_graph {h : V} (listing : FiniteListing V) (graph : ValidFlatGraph V h) :
    graftDecoratedGraph listing (flatGraphToDecoratedPartition listing graph) = graph := by
  unfold graftDecoratedGraph flatGraphToDecoratedPartition
  rw [graft_extract_decorated]
  exact (flat_grammar_bijection listing.elements listing.complete).2 graph

/-- All-orders child-cone decomposition and assembly, on the original graph
family, with no supplied validity certificates on the independent decorations. -/
theorem decorated_partition_graph_bijection {h : V} (listing : FiniteListing V) :
    (∀ inputs : DecoratedPartition V h,
      flatGraphToDecoratedPartition listing (graftDecoratedGraph listing inputs) = inputs) ∧
    (∀ graph : ValidFlatGraph V h,
      graftDecoratedGraph listing (flatGraphToDecoratedPartition listing graph) = graph) :=
  ⟨decorated_graph_decorated listing, graph_decorated_graph listing⟩

noncomputable def decoratedPartitionListing (listing : FiniteListing V) (h : V) :
    FiniteListing (DecoratedPartition V h) :=
  listingFromCover ((validFlatGraphListing listing h).elements.map (flatGraphToDecoratedPartition listing)) (by
    intro inputs
    exact List.mem_map.mpr ⟨graftDecoratedGraph listing inputs,
      (validFlatGraphListing listing h).complete _, decorated_graph_decorated listing inputs⟩)

theorem flat_graph_decorated_partition_count (listing : FiniteListing V) (h : V) :
    finiteCardinality ⟨validFlatGraphListing listing h⟩ =
      finiteCardinality ⟨decoratedPartitionListing listing h⟩ :=
  cardinality_bijection _ _ (flatGraphToDecoratedPartition listing) (graftDecoratedGraph listing)
    (graph_decorated_graph listing) (decorated_graph_decorated listing)

end ReducibleFlow.Formal

