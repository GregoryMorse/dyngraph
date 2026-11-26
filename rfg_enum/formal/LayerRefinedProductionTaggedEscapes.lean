module
public import LayerRefinedProductionClassSources

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {F : Type u} {G : Type w}

open Classical

abbrev LayerRefinedProductionTaggedEscape (tag : F → Nat × Bool) :=
  {bits : F → Bool // ∀ source, (tag source).fst = 0 → bits source = true}

noncomputable def layerRefinedProductionTaggedEscapeListing (frees : FiniteListing F)
    (tag : F → Nat × Bool) : FiniteListing (LayerRefinedProductionTaggedEscape tag) :=
  subtypeListing (generalPiListing frees (fun _ => boolListing)) _

def layerRefinedProductionTaggedEscapeKey (tag : F → Nat × Bool)
    (escape : LayerRefinedProductionTaggedEscape tag) (source : F) : Nat × Bool :=
  ((tag source).fst + bitValue (escape.val source), (tag source).snd)

noncomputable def layerRefinedProductionTaggedEscapeHistogram (frees : FiniteListing F)
    (tag : F → Nat × Bool) (escape : LayerRefinedProductionTaggedEscape tag) : (Nat × Bool) → Nat :=
  fun output => selectionSize frees.elements
    (fun source => layerRefinedProductionTaggedEscapeKey tag escape source = output)

/-- Transport all Boolean exit choices, including their forced-zero
condition, through an actual tag-preserving source bijection. -/
def layerRefinedProductionTaggedEscapeLabels (firstTag : F → Nat × Bool) (secondTag : G → Nat × Bool)
    (labels : ColoredLabelIso firstTag secondTag) :
    LabelIso (LayerRefinedProductionTaggedEscape firstTag) (LayerRefinedProductionTaggedEscape secondTag) where
  forward escape := ⟨fun source => escape.val (labels.val.backward source), fun source zero =>
    escape.property (labels.val.backward source)
      ((congrArg Prod.fst (colored_label_inverse_tag firstTag secondTag labels source)).trans zero)⟩
  backward escape := ⟨fun source => escape.val (labels.val.forward source), fun source zero =>
    escape.property (labels.val.forward source)
      ((congrArg Prod.fst (labels.property source)).trans zero)⟩
  left_inverse escape := Subtype.ext (funext (fun source => congrArg escape.val (labels.val.left_inverse source)))
  right_inverse escape := Subtype.ext (funext (fun source => congrArg escape.val (labels.val.right_inverse source)))

theorem layer_refined_production_tagged_escape_key_transport
    (firstTag : F → Nat × Bool) (secondTag : G → Nat × Bool)
    (labels : ColoredLabelIso firstTag secondTag) (escape : LayerRefinedProductionTaggedEscape firstTag)
    (source : F) :
    layerRefinedProductionTaggedEscapeKey secondTag
      ((layerRefinedProductionTaggedEscapeLabels firstTag secondTag labels).forward escape)
      (labels.val.forward source) = layerRefinedProductionTaggedEscapeKey firstTag escape source := by
  change ((secondTag (labels.val.forward source)).fst +
    bitValue (escape.val (labels.val.backward (labels.val.forward source))),
    (secondTag (labels.val.forward source)).snd) = _
  rw [labels.property, labels.val.left_inverse]
  rfl

theorem layer_refined_production_tagged_escape_histogram_transport
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (firstTag : F → Nat × Bool) (secondTag : G → Nat × Bool)
    (labels : ColoredLabelIso firstTag secondTag) (escape : LayerRefinedProductionTaggedEscape firstTag) :
    layerRefinedProductionTaggedEscapeHistogram firstFrees firstTag escape =
      layerRefinedProductionTaggedEscapeHistogram secondFrees secondTag
        ((layerRefinedProductionTaggedEscapeLabels firstTag secondTag labels).forward escape) := by
  funext output
  exact selection_size_marked_relabel firstFrees secondFrees labels.val _ _
    (fun source => by rw [layer_refined_production_tagged_escape_key_transport])

theorem layer_refined_production_tagged_escape_weighted_transport
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (firstTag : F → Nat × Bool) (secondTag : G → Nat × Bool)
    (labels : ColoredLabelIso firstTag secondTag) (observe : ((Nat × Bool) → Nat) → Int) :
    ((layerRefinedProductionTaggedEscapeListing firstFrees firstTag).elements.map (fun escape =>
      observe (layerRefinedProductionTaggedEscapeHistogram firstFrees firstTag escape))).sum =
    ((layerRefinedProductionTaggedEscapeListing secondFrees secondTag).elements.map (fun escape =>
      observe (layerRefinedProductionTaggedEscapeHistogram secondFrees secondTag escape))).sum :=
  weighted_sum_relabel_integer _ _ (layerRefinedProductionTaggedEscapeLabels firstTag secondTag labels)
    _ _ (fun escape => congrArg observe
      (layer_refined_production_tagged_escape_histogram_transport firstFrees secondFrees
        firstTag secondTag labels escape))

end ReducibleFlow.Formal

