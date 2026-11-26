module
public import TreeEscapeCounting
public import PiCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def TreeLocalChoices {h : V} (tree : RootedParentTree V h) :=
  (∀ p, FocusAssembly (SiblingVertex tree p)) × TreeEscapeSet tree

def treeLocalsToChoices {h : V} {tree : RootedParentTree V h} (inputs : TreeLocalData tree) :
    TreeLocalChoices tree :=
  (inputs.assemblies, ⟨inputs.escape, inputs.rootEscape, inputs.childlessEscape⟩)

def treeChoicesToLocals {h : V} {tree : RootedParentTree V h} (choices : TreeLocalChoices tree) :
    TreeLocalData tree where
  assemblies := choices.fst
  escape := choices.snd.val
  rootEscape := choices.snd.property.1
  childlessEscape := choices.snd.property.2

theorem tree_choices_locals_choices {h : V} {tree : RootedParentTree V h}
    (choices : TreeLocalChoices tree) : treeLocalsToChoices (treeChoicesToLocals choices) = choices := by
  cases choices
  rfl

theorem tree_locals_choices_locals {h : V} {tree : RootedParentTree V h}
    (inputs : TreeLocalData tree) : treeChoicesToLocals (treeLocalsToChoices inputs) = inputs := by
  cases inputs
  rfl

noncomputable def treeChildListing {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) (p : V) : FiniteListing (SiblingVertex tree p) :=
  subtypeListing listing _

noncomputable def treeAssembliesListing {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) : FiniteListing (∀ p, FocusAssembly (SiblingVertex tree p)) :=
  piListing listing (fun p => focusAssemblyListing (treeChildListing listing tree p))
    (fun p => discreteFocusAssembly (SiblingVertex tree p))

noncomputable def treeLocalChoicesListing {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) : FiniteListing (TreeLocalChoices tree) :=
  productListing (treeAssembliesListing listing tree) (treeEscapeListing listing tree)

noncomputable def treeLocalDataListing {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) : FiniteListing (TreeLocalData tree) :=
  listingFromCover ((treeLocalChoicesListing listing tree).elements.map treeChoicesToLocals) (by
    intro inputs
    exact List.mem_map.mpr ⟨treeLocalsToChoices inputs,
      (treeLocalChoicesListing listing tree).complete _, tree_locals_choices_locals inputs⟩)

/-- Cardinality on a fixed tree: independent sibling assemblies times precisely
the free escape bits, with the original grammar constraints retained. -/
theorem tree_local_data_count {h : V} (listing : FiniteListing V) (tree : RootedParentTree V h) :
    finiteCardinality ⟨treeLocalDataListing listing tree⟩ =
      (listing.elements.map (fun p =>
        finiteCardinality ⟨focusAssemblyListing (treeChildListing listing tree p)⟩)).prod *
      2 ^ (treeEscapeFreeListing listing tree).elements.length := by
  rw [cardinality_bijection ⟨treeLocalDataListing listing tree⟩ ⟨treeLocalChoicesListing listing tree⟩
    treeLocalsToChoices treeChoicesToLocals tree_locals_choices_locals tree_choices_locals_choices]
  have product : finiteCardinality ⟨treeLocalChoicesListing listing tree⟩ =
      finiteCardinality ⟨treeAssembliesListing listing tree⟩ *
      finiteCardinality ⟨treeEscapeListing listing tree⟩ :=
    cardinality_product ⟨treeAssembliesListing listing tree⟩ ⟨treeEscapeListing listing tree⟩
      ⟨treeLocalChoicesListing listing tree⟩
  have choices : finiteCardinality ⟨treeAssembliesListing listing tree⟩ =
      (listing.elements.map (fun p =>
        finiteCardinality ⟨focusAssemblyListing (treeChildListing listing tree p)⟩)).prod :=
    cardinality_pi listing (fun p => ⟨focusAssemblyListing (treeChildListing listing tree p)⟩)
      (fun p => discreteFocusAssembly (SiblingVertex tree p)) ⟨treeAssembliesListing listing tree⟩
  rw [product, choices, tree_escape_count]

end ReducibleFlow.Formal

