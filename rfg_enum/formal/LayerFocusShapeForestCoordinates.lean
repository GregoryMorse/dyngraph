module
public import LayerFocusShapeFocusCompleteness
public import NaturalFiniteImageSums

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

abbrev LayerFocusShapeGeneratedCode (size : Nat) :=
  {code : LayerFocusShapeCode // code ∈ layerFocusShapeCodes size}

def layerFocusShapeGeneratedCodeListing (size : Nat) : FiniteListing (LayerFocusShapeGeneratedCode size) where
  elements := (layerFocusShapeCodes size).attach
  nodup := by
    have mapped : ((layerFocusShapeCodes size).attach.map Subtype.val).Nodup := by
      rw [List.attach_map_subtype_val]
      exact layer_focus_shape_codes_nodup size
    exact List.Pairwise.of_map Subtype.val
      (fun a b different same => different (congrArg Subtype.val same)) mapped
  complete := List.mem_attach _

/-- Independent actual focus maps of one code's literal rooted shape. -/
abbrev LayerFocusShapeRepresentedForest (code : LayerFocusShapeCode) (C : Type u) :=
  {forest : RootedFocusForest C // ∃ labels : LabelIso (LayerFocusShapeVertex code) C,
    transportForest labels (layerFocusShapeForest code) = forest}

noncomputable def layerFocusShapeRepresentedForestListing (cones : FiniteListing C) (code : LayerFocusShapeCode) :
    FiniteListing (LayerFocusShapeRepresentedForest code C) :=
  subtypeListing (forestListing cones) (fun forest => ∃ labels : LabelIso (LayerFocusShapeVertex code) C,
    transportForest labels (layerFocusShapeForest code) = forest)

abbrev LayerFocusShapeForestCoordinates (cones : FiniteListing C) :=
  Sigma (fun code : LayerFocusShapeGeneratedCode (cones.elements.length + 1) =>
    LayerFocusShapeRepresentedForest code.val C)

def layerFocusShapeForestOfCoordinates (cones : FiniteListing C) (coordinates : LayerFocusShapeForestCoordinates cones) :
    RootedFocusForest C := coordinates.snd.val

/-- Actual-isomorphism uniqueness, rather than syntactic output
distinctness, proves that each independent focus map occurs only once. -/
theorem layer_focus_shape_forest_of_coordinates_injective (cones : FiniteListing C) :
    Function.Injective (layerFocusShapeForestOfCoordinates cones) := by
  intro first second same
  obtain ⟨⟨firstCode, firstGenerated⟩, ⟨firstForest, firstLabels, firstCarried⟩⟩ := first
  obtain ⟨⟨secondCode, secondGenerated⟩, ⟨secondForest, secondLabels, secondCarried⟩⟩ := second
  change firstForest = secondForest at same
  cases same
  have codes := layer_focus_shape_focus_representative_unique cones firstForest firstCode secondCode
    firstGenerated secondGenerated firstLabels secondLabels firstCarried secondCarried
  cases codes
  rfl

/-- Classification choices are confined to the mathematical inverse
for counting. The executable outer evaluator iterates the native code list. -/
noncomputable def layerFocusShapeCoordinatesOfForest (cones : FiniteListing C) (forest : RootedFocusForest C) :
    LayerFocusShapeForestCoordinates cones :=
  let available := layer_focus_shape_focus_complete cones forest
  let code := Classical.choose available
  ⟨⟨code, (Classical.choose_spec available).1⟩, ⟨forest, (Classical.choose_spec available).2⟩⟩

theorem layer_focus_shape_forest_coordinates_left_inverse (cones : FiniteListing C) (forest : RootedFocusForest C) :
    layerFocusShapeForestOfCoordinates cones (layerFocusShapeCoordinatesOfForest cones forest) = forest := rfl

theorem layer_focus_shape_forest_coordinates_right_inverse (cones : FiniteListing C)
    (coordinates : LayerFocusShapeForestCoordinates cones) :
    layerFocusShapeCoordinatesOfForest cones (layerFocusShapeForestOfCoordinates cones coordinates) = coordinates := by
  apply layer_focus_shape_forest_of_coordinates_injective cones
  rfl

noncomputable def layerFocusShapeForestCoordinateLabels (cones : FiniteListing C) :
    LabelIso (RootedFocusForest C) (LayerFocusShapeForestCoordinates cones) where
  forward := layerFocusShapeCoordinatesOfForest cones
  backward := layerFocusShapeForestOfCoordinates cones
  left_inverse := layer_focus_shape_forest_coordinates_left_inverse cones
  right_inverse := layer_focus_shape_forest_coordinates_right_inverse cones

/-- The complete independent focus-family sum reindexes exactly over
the actual native generated code list, for every integer observation. -/
theorem layer_focus_shape_generated_forest_sum (cones : FiniteListing C) (weight : RootedFocusForest C → Int) :
    ((forestListing cones).elements.map weight).sum =
      ((layerFocusShapeCodes (cones.elements.length + 1)).map (fun code =>
        ((layerFocusShapeRepresentedForestListing cones code).elements.map (fun forest => weight forest.val)).sum)).sum := by
  let codes := layerFocusShapeGeneratedCodeListing (cones.elements.length + 1)
  let fibers := fun code : LayerFocusShapeGeneratedCode (cones.elements.length + 1) =>
    layerFocusShapeRepresentedForestListing cones code.val
  let labels := layerFocusShapeForestCoordinateLabels cones
  have reindexed := weighted_sum_relabel_integer (forestListing cones) (sigmaListing codes fibers) labels
    weight (fun coordinate => weight coordinate.snd.val) (fun _ => rfl)
  have grouped := weighted_sigma_sum_integer codes fibers (fun coordinate => weight coordinate.snd.val)
  refine reindexed.trans (grouped.trans ?_)
  apply congrArg List.sum
  change ((layerFocusShapeCodes (cones.elements.length + 1)).attach.map (fun code =>
    ((layerFocusShapeRepresentedForestListing cones code.val).elements.map (fun forest => weight forest.val)).sum)) = _
  exact List.attach_map_val (l := layerFocusShapeCodes (cones.elements.length + 1))
    (f := fun code : LayerFocusShapeCode =>
      ((layerFocusShapeRepresentedForestListing cones code).elements.map (fun forest => weight forest.val)).sum)

end ReducibleFlow.Formal

