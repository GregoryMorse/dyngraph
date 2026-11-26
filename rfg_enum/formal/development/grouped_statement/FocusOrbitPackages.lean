module
public import FocusOrbitModels
public import MathlibAdapter

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u v

theorem focus_tag_card {C : Type u} (cones : FiniteListing C) (tag : C → Bool × Bool) (color : Bool × Bool) :
    Nat.card {c // tag c = color} = (tagFiberListing cones tag color).elements.length :=
  listing_nat_card (tagFiberListing cones tag color)

theorem focus_selected_card {C : Type u} (cones : FiniteListing C) (selected : C → Prop) :
    selectionSize cones.elements selected = Nat.card {c // selected c} :=
  (selection_size_listing cones selected).symm.trans (listing_nat_card _).symm

theorem focus_automorphism_card {C : Type u} (cones : FiniteListing C) (shape : RootedFocusForest C) :
    Nat.card (FocusAutomorphisms shape) = (graftedTreeAutomorphismListing cones shape).elements.length := by
  change Nat.card (ColoredSubgroupMember (focusForestAutomorphismSubgroup shape)) = _
  rw [listing_nat_card (coloredSubgroupListing cones (focusChartTag shape) (focusForestAutomorphismSubgroup shape)),
    focus_grafted_automorphism_count]

theorem focus_multiplicity_native {C : Type u} (cones : FiniteListing C) (shape : RootedFocusForest C) :
    focusMultiplicity shape = focusShapeLabelMultiplicity cones shape := by
  unfold focusMultiplicity focusShapeLabelMultiplicity
  rw [focus_automorphism_card cones shape, listing_product focusChartClassListing]
  congr 1
  apply congrArg List.prod
  apply List.map_congr_left
  intro color _
  rw [focus_tag_card cones (focusChartTag shape) color, native_factorial_eq]

theorem focus_key_native {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) :
    focusAssemblyKey cones frees data ret = levelAssemblyOrbitKey cones frees data ret := by
  cases ret <;> rfl

theorem focus_free_profile_native {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) :
    focusFreeProfile cones frees data escape ret = levelFreeRefinedMultiset cones frees data escape ret := by
  cases ret <;> rfl

theorem focus_mass_native {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) :
    focusAssemblyMass cones frees forest allowed ret weight = fixedFocusLevelRefinedMass cones frees forest allowed ret weight := by
  letI := focus_assemblies_finite cones frees forest allowed ret
  unfold focusAssemblyMass fixedFocusLevelRefinedMass
  rw [listing_sum (fixedFocusEscapeAssemblyListing cones frees forest allowed ret)]
  simp only [focus_key_native, focus_free_profile_native]

theorem focus_shape_mass_native {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (shape : RootedFocusForest C) (tag : C → Bool × Bool) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) :
    focusShapeMass cones frees shape tag allowed ret weight =
      ((focusMarkedShapeListing cones shape tag).elements.map (fun forest =>
        fixedFocusLevelRefinedMass cones frees forest.val allowed ret weight)).sum := by
  letI := focus_shape_finite cones shape tag
  unfold focusShapeMass
  rw [listing_sum (focusMarkedShapeListing cones shape tag)]
  simp only [focus_mass_native]

theorem focus_portal_count {C : Type u} (cones : FiniteListing C) (up portals : C → Prop) (inside outside : Nat) :
    Nat.card (PortalTargetSet cones up portals inside outside) = focusPortalFactor up portals inside outside := by
  rw [← native_card_eq_nat_card ⟨portalTargetSetListing cones up portals inside outside⟩, portal_target_set_count]
  unfold focusPortalFactor
  simp only [focus_selected_card, ← listing_nat_card, native_binomial_eq_choose]

theorem focus_parent_injective {C : Type u} (first second : RootedFocusForest C)
    (same : focusGraftParent first = focusGraftParent second) : first = second := by
  apply Subtype.ext
  funext c
  apply focus_root_value_injective
  exact congrFun same (.inr c)

theorem focus_orbit_package : FocusOrbitSpecification.{u, v} := by
  constructor
  · intro C cones forest
    exact ⟨focusTreeGraft cones forest, rfl⟩
  · intro C cones tree
    refine ⟨deletedTreeFocus tree, ?_, ?_⟩
    · exact congrArg (fun t => t.parent) (grafted_deleted_tree_inverse cones tree)
    · intro forest same
      apply focus_parent_injective
      exact same.trans (congrArg (fun t => t.parent) (grafted_deleted_tree_inverse cones tree)).symm
  · intro C cones shape tag same
    rw [listing_nat_card (focusMarkedShapeListing cones shape tag), focus_multiplicity_native cones shape]
    exact focus_marked_shape_rooted_tree_formula cones cones shape tag (fun color => by
      simpa only [← focus_tag_card] using same color)
  · intro C F cones frees shape tag base allowed ret weight same
    rw [focus_shape_mass_native, focus_multiplicity_native cones shape, focus_mass_native]
    exact focus_marked_shape_refined_weighted_factorial cones frees shape tag
      (fun color => by simpa only [← focus_tag_card] using same color) base allowed ret weight
  · intro C F cones frees allowed ret weight
    letI := focus_forests_finite cones
    letI := focus_images_finite cones
    unfold focusWholeMass focusCompressedMass
    rw [listing_sum (forestListing cones), listing_sum (finiteTagImageListing (forestListing cones) (@focusOrbitTag C))]
    simp only [focus_mass_native, focus_multiplicity_native cones]
    exact complete_focus_refined_orbit_compression cones frees allowed ret weight
  · exact focus_portal_count
  · intro C F cones frees up allowed inside outside base shape tags ret weight
    letI := focus_portals_finite cones up (fun c => ¬ allowed c) inside outside
    unfold focusPortalMass
    rw [listing_sum (portalTargetSetListing cones up (fun c => ¬ allowed c) inside outside)]
    simp only [focus_shape_mass_native]
    rw [portal_filtered_focus_refined_weighted_count cones frees up allowed inside outside base shape tags ret weight,
      native_card_eq_nat_card, focus_portal_count, focus_multiplicity_native cones shape, focus_mass_native]

#print axioms focus_orbit_package
end ReducibleFlow.Statement
