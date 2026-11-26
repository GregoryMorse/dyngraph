module
public import ChainLocalChoices

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev AllChainTreeData (V : Type u) (h : V) := Sigma (fun tree : RootedParentTree V h =>
  Sigma (fun point : {v : V // v ≠ h} => ChainTreeLocalData tree point.val))

noncomputable def chainGrammarToTreeData {h : V} (vertices : FiniteListing V)
    (pair : ChainMarkedGrammar V h) : AllChainTreeData V h := by
  let inputs := extractTreeLocals vertices pair.val.1
  have sameFocus := congrArg FlatGrammarData.focus (assemble_extract_tree_locals vertices pair.val.1)
  change assembledFocus inputs = pair.val.1.focus at sameFocus
  have chain : AllUpTreeChain pair.val.1.tree (assembledFocus inputs) pair.val.2 := by
    rw [sameFocus]
    exact pair.property.2
  exact ⟨pair.val.1.tree, ⟨⟨pair.val.2, pair.property.1⟩, ⟨inputs, chain⟩⟩⟩

noncomputable def chainTreeDataToGrammar {h : V} (inputs : AllChainTreeData V h) : ChainMarkedGrammar V h :=
  ⟨(assembleTreeGrammar inputs.snd.snd.val, inputs.snd.fst.val),
    inputs.snd.fst.property, inputs.snd.snd.property⟩

theorem chain_tree_grammar_tree {h : V} (vertices : FiniteListing V) (inputs : AllChainTreeData V h) :
    chainGrammarToTreeData vertices (chainTreeDataToGrammar inputs) = inputs := by
  rcases inputs with ⟨tree, point, inputs⟩
  apply congrArg (fun changed : ChainTreeLocalData tree point.val =>
    (⟨tree, ⟨point, changed⟩⟩ : AllChainTreeData V h))
  exact Subtype.ext (extract_assemble_tree_locals vertices inputs.val)

theorem chain_grammar_tree_grammar {h : V} (vertices : FiniteListing V) (pair : ChainMarkedGrammar V h) :
    chainTreeDataToGrammar (chainGrammarToTreeData vertices pair) = pair := by
  apply Subtype.ext
  apply Prod.ext
  · exact assemble_extract_tree_locals vertices pair.val.1
  · rfl

noncomputable def nonrootPointListing (vertices : FiniteListing V) (h : V) : FiniteListing {v : V // v ≠ h} :=
  subtypeListing vertices _

noncomputable def chainPointDataListing {h : V} (vertices : FiniteListing V) (tree : RootedParentTree V h) :
    FiniteListing (Sigma (fun point : {v : V // v ≠ h} => ChainTreeLocalData tree point.val)) :=
  sigmaListing (nonrootPointListing vertices h) (fun point => chainTreeLocalListing vertices tree point.val)

noncomputable def allChainTreeListing (vertices : FiniteListing V) (h : V) : FiniteListing (AllChainTreeData V h) :=
  sigmaListing (rootedParentTreeListing vertices h) (chainPointDataListing vertices)

theorem chain_point_data_count {h : V} (vertices : FiniteListing V) (tree : RootedParentTree V h) :
    finiteCardinality ⟨chainPointDataListing vertices tree⟩ =
      ((nonrootPointListing vertices h).elements.map (fun point => chainTreeWeight vertices tree point.val)).sum := by
  rw [cardinality_sigma (nonrootPointListing vertices h)
    (fun point => ⟨chainTreeLocalListing vertices tree point.val⟩) ⟨chainPointDataListing vertices tree⟩]
  apply congrArg List.sum
  apply List.map_congr_left
  intro point _
  exact chain_tree_local_count vertices tree point.val

theorem chain_marked_grammar_tree_weighted_count (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨chainMarkedGrammarListing vertices h⟩ =
      ((rootedParentTreeListing vertices h).elements.map (fun tree =>
        ((nonrootPointListing vertices h).elements.map (fun point => chainTreeWeight vertices tree point.val)).sum)).sum := by
  rw [cardinality_bijection _ ⟨allChainTreeListing vertices h⟩ (chainGrammarToTreeData vertices)
    chainTreeDataToGrammar (chain_grammar_tree_grammar vertices) (chain_tree_grammar_tree vertices)]
  rw [cardinality_sigma (rootedParentTreeListing vertices h)
    (fun tree => ⟨chainPointDataListing vertices tree⟩) ⟨allChainTreeListing vertices h⟩]
  apply congrArg List.sum
  apply List.map_congr_left
  intro tree _
  exact chain_point_data_count vertices tree

/-- All-orders count of actual marked flat graphs by independent local
forest-root constraints and the original escape-bit factors. -/
theorem chain_marked_graph_tree_weighted_count (vertices : FiniteListing V) (h : V) :
    finiteCardinality (chain_marked_flat_graphs_finite vertices h) =
      ((rootedParentTreeListing vertices h).elements.map (fun tree =>
        ((nonrootPointListing vertices h).elements.map (fun point => chainTreeWeight vertices tree point.val)).sum)).sum :=
  (chain_marked_graph_grammar_count vertices h).trans (chain_marked_grammar_tree_weighted_count vertices h)

theorem return_leaf_count_tree_expansion (vertices : FiniteListing V) (h : V) :
    finiteCardinality (return_leaf_graphs_finite vertices h) =
      ((rootedParentTreeListing vertices h).elements.map (flatTreeWeight vertices)).sum +
      ((rootedParentTreeListing vertices h).elements.map (fun tree =>
        ((nonrootPointListing vertices h).elements.map (fun point => chainTreeWeight vertices tree point.val)).sum)).sum := by
  rw [return_leaf_count_split, chain_marked_graph_tree_weighted_count]
  apply congrArg (fun count => count + _)
  exact flat_graph_tree_weighted_count vertices h

end ReducibleFlow.Formal

