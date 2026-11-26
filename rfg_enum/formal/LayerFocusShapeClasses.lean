module
public import LayerFocusShapeRealization
public import LayerRefinedProductionFocusWeights

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def layerFocusShapeUpBit (code : LayerFocusShapeCode) (vertex : LayerFocusShapeVertex code) : Bool :=
  decide (vertex.val.length = 1)

def layerFocusShapeTargetedBit (code : LayerFocusShapeCode) (vertex : LayerFocusShapeVertex code) : Bool :=
  (layerFocusShapeNonrootAddresses code).any (fun child => decide (child.dropLast = vertex.val))

def layerFocusShapeClassTag (code : LayerFocusShapeCode) (vertex : LayerFocusShapeVertex code) : Bool × Bool :=
  (layerFocusShapeUpBit code vertex, layerFocusShapeTargetedBit code vertex)

def layerFocusShapeClassPopulation (code : LayerFocusShapeCode) (tag : Bool × Bool) : Nat :=
  ((layerFocusShapeVertexListing code).elements.filter
    (fun vertex => decide (layerFocusShapeClassTag code vertex = tag))).length

/-- Computable numerator of the manuscript's marked-shape orbit weight.
The native denominator is proved separately in LayerFocusShapeAutomorphismWeight. -/
def layerFocusShapeFactorialNumerator (code : LayerFocusShapeCode) : Nat :=
  (focusChartClassListing.elements.map (fun tag => Factorial (layerFocusShapeClassPopulation code tag))).prod

theorem layer_focus_shape_up_bit (code : LayerFocusShapeCode) (vertex : LayerFocusShapeVertex code) :
    layerFocusShapeUpBit code vertex = true ↔ FocusIsUp (layerFocusShapeForest code) vertex := by
  simp only [layerFocusShapeUpBit, decide_eq_true_eq, FocusIsUp]
  exact (layer_focus_shape_focus_none code vertex).symm

theorem layer_focus_shape_targeted_bit (code : LayerFocusShapeCode) (vertex : LayerFocusShapeVertex code) :
    layerFocusShapeTargetedBit code vertex = true ↔ FocusHasChild (layerFocusShapeForest code) vertex := by
  simp only [layerFocusShapeTargetedBit, List.any_eq_true, decide_eq_true_eq, FocusHasChild, ForestArc]
  constructor
  · intro ⟨child, member, parent⟩
    exact ⟨⟨child, member⟩, (layer_focus_shape_focus_some code _ vertex).mpr parent⟩
  · intro ⟨child, edge⟩
    exact ⟨child.val, child.property, (layer_focus_shape_focus_some code child vertex).mp edge⟩

open Classical

/-- The native two-bit code is exactly the actual grafted rooted-tree
UP/has-child classification, including repeated isomorphic child subtrees. -/
theorem layer_focus_shape_class_tag (code : LayerFocusShapeCode) (vertex : LayerFocusShapeVertex code) :
    layerFocusShapeClassTag code vertex = focusChartTag (layerFocusShapeForest code) vertex := by
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simp only [layerFocusShapeClassTag, focusChartTag, decide_eq_true_eq]
    exact layer_focus_shape_up_bit code vertex
  · apply Bool.eq_iff_iff.mpr
    simp only [layerFocusShapeClassTag, focusChartTag, decide_eq_true_eq]
    exact layer_focus_shape_targeted_bit code vertex

theorem layer_focus_shape_class_population (code : LayerFocusShapeCode) (tag : Bool × Bool) :
    layerFocusShapeClassPopulation code tag =
      (tagFiberListing (layerFocusShapeVertexListing code)
        (focusChartTag (layerFocusShapeForest code)) tag).elements.length := by
  exact (layer_plain_chosen_cone_count (layerFocusShapeVertexListing code)
    (fun vertex => focusChartTag (layerFocusShapeForest code) vertex = tag)
    (fun vertex => decide (layerFocusShapeClassTag code vertex = tag))
    (fun vertex => by simp only [decide_eq_true_eq, layer_focus_shape_class_tag])).symm.trans
      (selection_size_listing (layerFocusShapeVertexListing code)
        (fun vertex => focusChartTag (layerFocusShapeForest code) vertex = tag)).symm

theorem layer_focus_shape_factorial_numerator (code : LayerFocusShapeCode) :
    layerFocusShapeFactorialNumerator code =
      (focusChartClassListing.elements.map (fun tag => Factorial
        (tagFiberListing (layerFocusShapeVertexListing code)
          (focusChartTag (layerFocusShapeForest code)) tag).elements.length)).prod := by
  unfold layerFocusShapeFactorialNumerator
  apply congrArg List.prod
  apply List.map_congr_left
  intro tag _
  rw [layer_focus_shape_class_population]

/-- Exact marked-shape weight numerator for the literal code realization.
No automorphism computation is presumed by this identity. -/
theorem layer_focus_shape_label_multiplicity_numerator (code : LayerFocusShapeCode) :
    focusShapeLabelMultiplicity (layerFocusShapeVertexListing code) (layerFocusShapeForest code) =
      layerFocusShapeFactorialNumerator code /
        (graftedTreeAutomorphismListing (layerFocusShapeVertexListing code) (layerFocusShapeForest code)).elements.length := by
  unfold focusShapeLabelMultiplicity
  rw [layer_focus_shape_factorial_numerator]

end ReducibleFlow.Formal

