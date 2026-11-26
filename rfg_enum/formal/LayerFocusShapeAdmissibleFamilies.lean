module
public import LayerFocusShapeForestCoordinates
public import LayerFocusShapePortalFamilies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

def layerFocusShapeInsideTargetCount (code : LayerFocusShapeCode) : Nat :=
  layerFocusShapeClassPopulation code (true, true)

def layerFocusShapeOutsideTargetCount (code : LayerFocusShapeCode) : Nat :=
  layerFocusShapeClassPopulation code (false, true)

def LayerFocusShapeAdmissible (allowed up : C → Bool) (forest : RootedFocusForest C) : Prop :=
  (∀ vertex, ¬ allowed vertex = true → FocusHasChild forest vertex) ∧
    (fun vertex => FocusIsUp forest vertex) = (fun vertex => up vertex = true)

abbrev LayerFocusShapeAdmissibleForest (code : LayerFocusShapeCode) (allowed up : C → Bool) :=
  {forest : LayerFocusShapeRepresentedForest code C // LayerFocusShapeAdmissible allowed up forest.val}

noncomputable def layerFocusShapeAdmissibleForestListing (cones : FiniteListing C) (code : LayerFocusShapeCode)
    (allowed up : C → Bool) : FiniteListing (LayerFocusShapeAdmissibleForest code allowed up) :=
  subtypeListing (layerFocusShapeRepresentedForestListing cones code) (fun forest => LayerFocusShapeAdmissible allowed up forest.val)

abbrev LayerFocusShapePortalForestCoordinates (cones : FiniteListing C) (code : LayerFocusShapeCode)
    (allowed up : C → Bool) :=
  Sigma (fun targeted : PortalTargetSet cones (fun vertex => up vertex = true) (fun vertex => ¬ allowed vertex = true)
      (layerFocusShapeInsideTargetCount code) (layerFocusShapeOutsideTargetCount code) =>
    FocusMarkedShapeFamily (layerFocusShapeForest code) (portalTargetTag (fun vertex => up vertex = true) targeted.val))

theorem layer_focus_shape_represented_class_population (cones : FiniteListing C) (code : LayerFocusShapeCode)
    (forest : LayerFocusShapeRepresentedForest code C) (color : Bool × Bool) :
    layerFocusShapeClassPopulation code color =
      (tagFiberListing cones (focusChartTag forest.val) color).elements.length := by
  obtain ⟨labels, carried⟩ := forest.property
  let chart : ColoredLabelIso (focusChartTag (layerFocusShapeForest code)) (focusChartTag forest.val) :=
    ⟨labels, fun vertex => (congrArg (fun tree => focusChartTag tree (labels.forward vertex)) carried).symm.trans
      (transported_focus_chart_tag labels (layerFocusShapeForest code) vertex)⟩
  exact (layer_focus_shape_class_population code color).trans
    (colored_label_fiber_sizes (layerFocusShapeVertexListing code) cones _ _ chart color)

theorem layer_focus_shape_admissible_portal_tag (code : LayerFocusShapeCode) (allowed up : C → Bool)
    (forest : LayerFocusShapeAdmissibleForest code allowed up) (vertex : C) :
    focusChartTag forest.val.val vertex =
      portalTargetTag (fun vertex => up vertex = true) (FocusHasChild forest.val.val) vertex := by
  change portalTargetTag (FocusIsUp forest.val.val) (FocusHasChild forest.val.val) vertex = _
  exact congrArg (fun predicate : C → Prop => portalTargetTag predicate (FocusHasChild forest.val.val) vertex) forest.property.2

/-- Each admissible represented forest determines its actual targeted
set. Its two populations are derived from the literal transported classes. -/
noncomputable def layerFocusShapePortalOfAdmissibleForest (cones : FiniteListing C) (code : LayerFocusShapeCode)
    (allowed up : C → Bool) (forest : LayerFocusShapeAdmissibleForest code allowed up) :
    LayerFocusShapePortalForestCoordinates cones code allowed up := by
  let tags := funext (layer_focus_shape_admissible_portal_tag code allowed up forest)
  have modeled : ∀ color, (tagFiberListing cones (focusChartTag forest.val.val) color).elements.length =
      (tagFiberListing cones (portalTargetTag (fun vertex => up vertex = true) (FocusHasChild forest.val.val)) color).elements.length :=
    fun color => congrArg (fun tag : C → Bool × Bool => (tagFiberListing cones tag color).elements.length) tags
  let targeted : PortalTargetSet cones (fun vertex => up vertex = true) (fun vertex => ¬ allowed vertex = true)
      (layerFocusShapeInsideTargetCount code) (layerFocusShapeOutsideTargetCount code) :=
    ⟨FocusHasChild forest.val.val, forest.property.1,
      ((layer_focus_shape_represented_class_population cones code forest.val (true, true)).trans
        ((modeled (true, true)).trans
          (portal_target_class_restrict cones (fun vertex => up vertex = true) (FocusHasChild forest.val.val) true true))).symm,
      ((layer_focus_shape_represented_class_population cones code forest.val (false, true)).trans
        ((modeled (false, true)).trans
          (portal_target_class_restrict cones (fun vertex => up vertex = true) (FocusHasChild forest.val.val) false true))).symm⟩
  exact ⟨targeted, ⟨forest.val.val, forest.val.property, layer_focus_shape_admissible_portal_tag code allowed up forest⟩⟩

def layerFocusShapeAdmissibleForestOfPortal (cones : FiniteListing C) (code : LayerFocusShapeCode)
    (allowed up : C → Bool) (coordinates : LayerFocusShapePortalForestCoordinates cones code allowed up) :
    LayerFocusShapeAdmissibleForest code allowed up :=
  ⟨⟨coordinates.snd.val, coordinates.snd.property.1⟩,
    (fun vertex forbidden => (focus_portal_tag_targeted coordinates.snd.val _ coordinates.fst.val
      coordinates.snd.property.2 vertex).mpr (coordinates.fst.property.1 vertex forbidden)),
    funext (fun vertex => propext (focus_portal_tag_up coordinates.snd.val _ coordinates.fst.val
      coordinates.snd.property.2 vertex))⟩

theorem layer_focus_shape_admissible_forest_of_portal_injective (cones : FiniteListing C) (code : LayerFocusShapeCode)
    (allowed up : C → Bool) : Function.Injective (layerFocusShapeAdmissibleForestOfPortal cones code allowed up) := by
  intro first second same
  obtain ⟨firstTarget, ⟨firstForest, firstProof⟩⟩ := first
  obtain ⟨secondTarget, ⟨secondForest, secondProof⟩⟩ := second
  have actual : firstForest = secondForest := congrArg (fun forest => forest.val.val) same
  cases actual
  have targeted : firstTarget = secondTarget := by
    apply Subtype.ext
    funext vertex
    apply propext
    exact (focus_portal_tag_targeted firstForest _ firstTarget.val firstProof.2 vertex).symm.trans
      (focus_portal_tag_targeted firstForest _ secondTarget.val secondProof.2 vertex)
  cases targeted
  rfl

theorem layer_focus_shape_admissible_portal_left_inverse (cones : FiniteListing C) (code : LayerFocusShapeCode)
    (allowed up : C → Bool) (forest : LayerFocusShapeAdmissibleForest code allowed up) :
    layerFocusShapeAdmissibleForestOfPortal cones code allowed up
      (layerFocusShapePortalOfAdmissibleForest cones code allowed up forest) = forest := by
  apply Subtype.ext
  apply Subtype.ext
  rfl

theorem layer_focus_shape_admissible_portal_right_inverse (cones : FiniteListing C) (code : LayerFocusShapeCode)
    (allowed up : C → Bool) (coordinates : LayerFocusShapePortalForestCoordinates cones code allowed up) :
    layerFocusShapePortalOfAdmissibleForest cones code allowed up
      (layerFocusShapeAdmissibleForestOfPortal cones code allowed up coordinates) = coordinates := by
  apply layer_focus_shape_admissible_forest_of_portal_injective cones code allowed up
  exact layer_focus_shape_admissible_portal_left_inverse cones code allowed up _

/-- Exact inverse maps identify the literal admissible focus maps of a
shape with all portal-targeted sets and their complete marked-focus fibers. -/
noncomputable def layerFocusShapeAdmissiblePortalLabels (cones : FiniteListing C) (code : LayerFocusShapeCode)
    (allowed up : C → Bool) :
    LabelIso (LayerFocusShapeAdmissibleForest code allowed up) (LayerFocusShapePortalForestCoordinates cones code allowed up) where
  forward := layerFocusShapePortalOfAdmissibleForest cones code allowed up
  backward := layerFocusShapeAdmissibleForestOfPortal cones code allowed up
  left_inverse := layer_focus_shape_admissible_portal_left_inverse cones code allowed up
  right_inverse := layer_focus_shape_admissible_portal_right_inverse cones code allowed up

end ReducibleFlow.Formal

