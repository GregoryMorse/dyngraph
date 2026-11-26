module
public import ChainMarkedGrammar
public import TreeLocalCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def ChainLocalAssembly {h : V} (tree : RootedParentTree V h) (point p : V) :=
  {assembly : FocusAssembly (SiblingVertex tree p) //
    ∀ child : SiblingVertex tree p, TreeCone tree child.val point → assembly.val.fst.val child = none}

def ChainTreeLocalData {h : V} (tree : RootedParentTree V h) (point : V) :=
  {inputs : TreeLocalData tree // AllUpTreeChain tree (assembledFocus inputs) point}

def ChainLocalChoices {h : V} (tree : RootedParentTree V h) (point : V) :=
  (∀ p, ChainLocalAssembly tree point p) × TreeEscapeSet tree

theorem option_subtype_map_none {P : V → Prop} (value : Option {v // P v}) :
    Option.map Subtype.val value = none ↔ value = none := by
  cases value <;> simp [Option.map]

/-- The all-UP condition is local at each sibling assembly. It forces
the chain's child to be a forest root but does not constrain escape bits. -/
theorem all_up_tree_locals_iff {h : V} {tree : RootedParentTree V h}
    (inputs : TreeLocalData tree) (point : V) :
    AllUpTreeChain tree (assembledFocus inputs) point ↔
      ∀ p (child : SiblingVertex tree p), TreeCone tree child.val point →
        (inputs.assemblies p).val.fst.val child = none := by
  constructor
  · intro chain p child member
    have up := chain child.val member child.property.1
    rw [assembled_focus_child inputs child.property] at up
    exact (option_subtype_map_none _).mp up
  · intro constraints p member notRoot
    let child : SiblingVertex tree (tree.parent p) := ⟨p, notRoot, rfl⟩
    have up := constraints (tree.parent p) child member
    rw [assembled_focus_child inputs child.property, up]
    rfl

def chainLocalsToChoices {h : V} {tree : RootedParentTree V h} {point : V}
    (inputs : ChainTreeLocalData tree point) : ChainLocalChoices tree point :=
  ((fun p => ⟨inputs.val.assemblies p, (all_up_tree_locals_iff inputs.val point).mp inputs.property p⟩),
    ⟨inputs.val.escape, inputs.val.rootEscape, inputs.val.childlessEscape⟩)

def chainChoicesToLocals {h : V} {tree : RootedParentTree V h} {point : V}
    (choices : ChainLocalChoices tree point) : ChainTreeLocalData tree point := by
  let inputs : TreeLocalData tree := {
    assemblies := fun p => (choices.fst p).val
    escape := choices.snd.val
    rootEscape := choices.snd.property.1
    childlessEscape := choices.snd.property.2 }
  exact ⟨inputs, (all_up_tree_locals_iff inputs point).mpr (fun p => (choices.fst p).property)⟩

theorem chain_choices_locals_choices {h : V} {tree : RootedParentTree V h} {point : V}
    (choices : ChainLocalChoices tree point) : chainLocalsToChoices (chainChoicesToLocals choices) = choices := by
  apply Prod.ext
  · funext p
    exact Subtype.ext rfl
  · exact Subtype.ext rfl

theorem chain_locals_choices_locals {h : V} {tree : RootedParentTree V h} {point : V}
    (inputs : ChainTreeLocalData tree point) : chainChoicesToLocals (chainLocalsToChoices inputs) = inputs := by
  apply Subtype.ext
  apply tree_local_data_ext <;> rfl

def discreteChainLocalAssembly {h : V} (tree : RootedParentTree V h) (point p : V) :
    ChainLocalAssembly tree point p := ⟨discreteFocusAssembly _, fun _ _ => rfl⟩

noncomputable def chainLocalAssemblyListing {h : V} (vertices : FiniteListing V)
    (tree : RootedParentTree V h) (point p : V) : FiniteListing (ChainLocalAssembly tree point p) :=
  subtypeListing (focusAssemblyListing (treeChildListing vertices tree p)) _

noncomputable def chainAssembliesListing {h : V} (vertices : FiniteListing V)
    (tree : RootedParentTree V h) (point : V) : FiniteListing (∀ p, ChainLocalAssembly tree point p) :=
  piListing vertices (chainLocalAssemblyListing vertices tree point) (discreteChainLocalAssembly tree point)

noncomputable def chainLocalChoicesListing {h : V} (vertices : FiniteListing V)
    (tree : RootedParentTree V h) (point : V) : FiniteListing (ChainLocalChoices tree point) :=
  productListing (chainAssembliesListing vertices tree point) (treeEscapeListing vertices tree)

noncomputable def chainTreeLocalListing {h : V} (vertices : FiniteListing V)
    (tree : RootedParentTree V h) (point : V) : FiniteListing (ChainTreeLocalData tree point) :=
  subtypeListing (treeLocalDataListing vertices tree) _

noncomputable def chainTreeWeight {h : V} (vertices : FiniteListing V)
    (tree : RootedParentTree V h) (point : V) : Nat :=
  (vertices.elements.map (fun p =>
    finiteCardinality ⟨chainLocalAssemblyListing vertices tree point p⟩)).prod *
      2 ^ (treeEscapeFreeListing vertices tree).elements.length

theorem chain_tree_local_count {h : V} (vertices : FiniteListing V)
    (tree : RootedParentTree V h) (point : V) :
    finiteCardinality ⟨chainTreeLocalListing vertices tree point⟩ = chainTreeWeight vertices tree point := by
  rw [cardinality_bijection _ ⟨chainLocalChoicesListing vertices tree point⟩
    chainLocalsToChoices chainChoicesToLocals chain_locals_choices_locals chain_choices_locals_choices]
  have product : finiteCardinality ⟨chainLocalChoicesListing vertices tree point⟩ =
      finiteCardinality ⟨chainAssembliesListing vertices tree point⟩ *
        finiteCardinality ⟨treeEscapeListing vertices tree⟩ :=
    cardinality_product _ _ _
  have assemblies : finiteCardinality ⟨chainAssembliesListing vertices tree point⟩ =
      (vertices.elements.map (fun p => finiteCardinality ⟨chainLocalAssemblyListing vertices tree point p⟩)).prod :=
    cardinality_pi vertices (fun p => ⟨chainLocalAssemblyListing vertices tree point p⟩)
      (discreteChainLocalAssembly tree point) _
  rw [product, assemblies, tree_escape_count]
  rfl

end ReducibleFlow.Formal

