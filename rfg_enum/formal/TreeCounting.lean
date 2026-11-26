module
public import TreeLocalCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def RootedParentCode (V : Type u) (h : V) := {parent : V → V //
  parent h = h ∧ Acyclic (fun a b => b ≠ h ∧ a = parent b) ∧
    Flow (fun a b => b ≠ h ∧ a = parent b) h}

def parentCodeToTree {h : V} (code : RootedParentCode V h) : RootedParentTree V h where
  parent := code.val
  root := code.property.1
  acyclic := code.property.2.1
  flow := code.property.2.2

def treeToParentCode {h : V} (tree : RootedParentTree V h) : RootedParentCode V h :=
  ⟨tree.parent, tree.root, tree.acyclic, tree.flow⟩

theorem parent_code_tree_code {h : V} (code : RootedParentCode V h) :
    treeToParentCode (parentCodeToTree code) = code := by
  cases code
  rfl

theorem parent_tree_code_tree {h : V} (tree : RootedParentTree V h) :
    parentCodeToTree (treeToParentCode tree) = tree := by
  cases tree
  rfl

noncomputable def rootedParentCodeListing (listing : FiniteListing V) (h : V) :
    FiniteListing (RootedParentCode V h) := subtypeListing (functionListing listing listing h) _

noncomputable def rootedParentTreeListing (listing : FiniteListing V) (h : V) :
    FiniteListing (RootedParentTree V h) :=
  listingFromCover ((rootedParentCodeListing listing h).elements.map parentCodeToTree) (by
    intro tree
    exact List.mem_map.mpr ⟨treeToParentCode tree, (rootedParentCodeListing listing h).complete _,
      parent_tree_code_tree tree⟩)

def AllTreeLocalData (V : Type u) (h : V) := Sigma (fun tree : RootedParentTree V h => TreeLocalData tree)

noncomputable def allTreeLocalToGrammar {h : V} (inputs : AllTreeLocalData V h) : FlatGrammarData V h :=
  assembleTreeGrammar inputs.snd

noncomputable def grammarToAllTreeLocal {h : V} (listing : FiniteListing V)
    (data : FlatGrammarData V h) : AllTreeLocalData V h :=
  ⟨data.tree, extractTreeLocals listing data⟩

theorem grammar_all_tree_grammar {h : V} (listing : FiniteListing V) (data : FlatGrammarData V h) :
    allTreeLocalToGrammar (grammarToAllTreeLocal listing data) = data :=
  assemble_extract_tree_locals listing data

theorem all_tree_grammar_all_tree {h : V} (listing : FiniteListing V) (inputs : AllTreeLocalData V h) :
    grammarToAllTreeLocal listing (allTreeLocalToGrammar inputs) = inputs := by
  obtain ⟨tree, locals⟩ := inputs
  change Sigma.mk tree (extractTreeLocals listing (assembleTreeGrammar locals)) = Sigma.mk tree locals
  exact congrArg (Sigma.mk tree) (extract_assemble_tree_locals listing locals)

noncomputable def allTreeLocalListing (listing : FiniteListing V) (h : V) :
    FiniteListing (AllTreeLocalData V h) :=
  sigmaListing (rootedParentTreeListing listing h) (treeLocalDataListing listing)

noncomputable def flatGrammarListing (listing : FiniteListing V) (h : V) :
    FiniteListing (FlatGrammarData V h) :=
  listingFromCover ((allTreeLocalListing listing h).elements.map allTreeLocalToGrammar) (by
    intro data
    exact List.mem_map.mpr ⟨grammarToAllTreeLocal listing data,
      (allTreeLocalListing listing h).complete _, grammar_all_tree_grammar listing data⟩)

noncomputable def validFlatGraphListing (listing : FiniteListing V) (h : V) :
    FiniteListing (ValidFlatGraph V h) := subtypeListing (relationListing listing.elements listing.complete) _

noncomputable def flatTreeWeight {h : V} (listing : FiniteListing V) (tree : RootedParentTree V h) : Nat :=
  (listing.elements.map (fun p =>
    finiteCardinality ⟨focusAssemblyListing (treeChildListing listing tree p)⟩)).prod *
    2 ^ (treeEscapeFreeListing listing tree).elements.length

/-- An all-orders cardinality bridge on actual labeled graphs. The sum is over
all actual parent trees, and every factor counts independent local choices. -/
theorem flat_graph_tree_weighted_count (listing : FiniteListing V) (h : V) :
    finiteCardinality ⟨validFlatGraphListing listing h⟩ =
      ((rootedParentTreeListing listing h).elements.map (flatTreeWeight listing)).sum := by
  calc
    finiteCardinality ⟨validFlatGraphListing listing h⟩ =
        finiteCardinality ⟨flatGrammarListing listing h⟩ :=
      cardinality_bijection ⟨validFlatGraphListing listing h⟩ ⟨flatGrammarListing listing h⟩
        (flatGraphToGrammar listing.elements listing.complete)
        (grammarToFlatGraph listing.elements listing.complete)
        (flat_grammar_bijection listing.elements listing.complete).2
        (flat_grammar_bijection listing.elements listing.complete).1
    _ = finiteCardinality ⟨allTreeLocalListing listing h⟩ :=
      cardinality_bijection ⟨flatGrammarListing listing h⟩ ⟨allTreeLocalListing listing h⟩
        (grammarToAllTreeLocal listing) allTreeLocalToGrammar
        (grammar_all_tree_grammar listing) (all_tree_grammar_all_tree listing)
    _ = ((rootedParentTreeListing listing h).elements.map (fun tree =>
        finiteCardinality ⟨treeLocalDataListing listing tree⟩)).sum :=
      cardinality_sigma (rootedParentTreeListing listing h)
        (fun tree => ⟨treeLocalDataListing listing tree⟩) ⟨allTreeLocalListing listing h⟩
    _ = _ :=
      congrArg (fun weight => ((rootedParentTreeListing listing h).elements.map weight).sum)
        (funext (tree_local_data_count listing))

end ReducibleFlow.Formal

