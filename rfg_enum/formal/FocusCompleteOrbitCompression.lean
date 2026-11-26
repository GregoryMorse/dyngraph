module
public import FocusMarkedShapeAssemblyCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- Unlabeled focus shapes are defined by actual parent-map relabeling;
grafting identifies these classes with rooted-unlabeled tree shapes. -/
def focusShapeSetoid (C : Type u) : Setoid (RootedFocusForest C) where
  r first second := ∃ labels : LabelIso C C, transportForest labels first = second
  iseqv := {
    refl := fun forest => ⟨LabelIso.identity C, transport_forest_identity forest⟩
    symm := by
      rintro first second ⟨labels, carried⟩
      exact ⟨labels.symm, focus_transport_reverse labels first second carried⟩
    trans := by
      rintro first second third ⟨left, firstImage⟩ ⟨right, secondImage⟩
      exact ⟨left.trans right, (transport_forest_composition left right first).trans
        ((congrArg (transportForest right) firstImage).trans secondImage)⟩
  }

abbrev UnlabeledFocusShape (C : Type u) := Quotient (focusShapeSetoid C)

def focusShapeClass (forest : RootedFocusForest C) : UnlabeledFocusShape C := Quotient.mk _ forest

noncomputable def focusOrbitTag (forest : RootedFocusForest C) : UnlabeledFocusShape C × (C → Bool × Bool) :=
  (focusShapeClass forest, focusChartTag forest)

theorem focus_orbit_tag_level_mass_constant (cones : FiniteListing C) (frees : FiniteListing F)
    (first second : RootedFocusForest C) (same : focusOrbitTag first = focusOrbitTag second)
    (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyOrbitKey C → Nat) :
    fixedFocusLevelKeyMass cones frees first allowed ret weight =
      fixedFocusLevelKeyMass cones frees second allowed ret weight := by
  have shapes : focusShapeClass first = focusShapeClass second := congrArg Prod.fst same
  obtain ⟨labels, carried⟩ := Quotient.exact shapes
  have tags : focusChartTag first = focusChartTag second := congrArg Prod.snd same
  exact fixed_focus_level_key_mass_relabel cones frees labels first second carried allowed ret
    (fun c => focus_equal_chart_tag_child first second c (congrFun tags c))
    (fun c => focus_equal_chart_tag_up first second c (congrFun tags c)) weight

def focusOrbitImageFiberLabels (image : FiniteTagImage (@focusOrbitTag C)) :
    LabelIso (TagFiber (finiteTagImageTag (@focusOrbitTag C)) image)
      (FocusMarkedShapeFamily (finiteTagImageRepresentative (@focusOrbitTag C) image)
        (focusChartTag (finiteTagImageRepresentative (@focusOrbitTag C) image))) where
  forward := fun forest => ⟨forest.val, by
    have same : focusOrbitTag (finiteTagImageRepresentative (@focusOrbitTag C) image) = focusOrbitTag forest.val :=
      (finite_tag_image_representative_tag (@focusOrbitTag C) image).trans
        (congrArg Subtype.val forest.property).symm
    have shapes : focusShapeClass (finiteTagImageRepresentative (@focusOrbitTag C) image) =
        focusShapeClass forest.val := congrArg Prod.fst same
    exact ⟨Quotient.exact shapes, fun c => (congrFun (congrArg Prod.snd same) c).symm⟩⟩
  backward := fun forest => ⟨forest.val, by
    apply Subtype.ext
    have shapes : focusShapeClass forest.val =
        focusShapeClass (finiteTagImageRepresentative (@focusOrbitTag C) image) :=
      (Quotient.sound forest.property.1).symm
    have tags : focusChartTag forest.val =
        focusChartTag (finiteTagImageRepresentative (@focusOrbitTag C) image) := funext forest.property.2
    exact (Prod.ext shapes tags).trans (finite_tag_image_representative_tag (@focusOrbitTag C) image)⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => Subtype.ext rfl

theorem focus_orbit_image_fiber_count (cones : FiniteListing C)
    (image : FiniteTagImage (@focusOrbitTag C)) :
    (tagFiberListing (forestListing cones) (finiteTagImageTag (@focusOrbitTag C)) image).elements.length =
      ((focusChartClassListing.elements.map (fun i => Factorial
        (tagFiberListing cones (focusChartTag (finiteTagImageRepresentative (@focusOrbitTag C) image)) i).elements.length)).prod /
          (graftedTreeAutomorphismListing cones (finiteTagImageRepresentative (@focusOrbitTag C) image)).elements.length) := by
  let shape := finiteTagImageRepresentative (@focusOrbitTag C) image
  let labels := focusOrbitImageFiberLabels image
  rw [bijection_listing_length _ (focusMarkedShapeListing cones shape (focusChartTag shape))
    labels.forward labels.backward labels.left_inverse labels.right_inverse]
  exact focus_marked_shape_rooted_tree_formula cones cones shape (focusChartTag shape) (fun _ => rfl)

/-- Complete weighted focus-map sum, with one evaluation per actual
rooted shape and prescribed two-bit label classes. Invalid portal
patterns contribute zero through the independently specified family. -/
theorem complete_focus_orbit_compression (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyOrbitKey C → Nat) :
    ((forestListing cones).elements.map (fun forest =>
      fixedFocusLevelKeyMass cones frees forest allowed ret weight)).sum =
      ((finiteTagImageListing (forestListing cones) (@focusOrbitTag C)).elements.map (fun image =>
        ((focusChartClassListing.elements.map (fun i => Factorial
          (tagFiberListing cones (focusChartTag (finiteTagImageRepresentative (@focusOrbitTag C) image)) i).elements.length)).prod /
            (graftedTreeAutomorphismListing cones (finiteTagImageRepresentative (@focusOrbitTag C) image)).elements.length) *
              fixedFocusLevelKeyMass cones frees (finiteTagImageRepresentative (@focusOrbitTag C) image)
                allowed ret weight)).sum := by
  rw [finite_tag_image_weighted_sum (forestListing cones) (@focusOrbitTag C)
    (fun forest => fixedFocusLevelKeyMass cones frees forest allowed ret weight)
    (fun first second same => focus_orbit_tag_level_mass_constant cones frees first second same allowed ret weight)]
  exact congrArg List.sum (List.map_congr_left (fun image _ => by rw [focus_orbit_image_fiber_count cones image]))

end ReducibleFlow.Formal

