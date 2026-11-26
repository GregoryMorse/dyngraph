module
public import NativeCoverAllocation
public import LayerFocusShapeLabelAllocation
public import PortalTargetColorSizes

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

def nativePortalAllocationCheck (cones : FiniteListing C) (allowed up : C → Bool)
    (inside outside : Nat) : Bool :=
  decide (nativeForcedPopulation (nativeTagFiberListing cones up true) (fun vertex => allowed vertex.val) ≤ inside ∧
    inside ≤ (nativeTagFiberListing cones up true).elements.length ∧
    nativeForcedPopulation (nativeTagFiberListing cones up false) (fun vertex => allowed vertex.val) ≤ outside ∧
    outside ≤ (nativeTagFiberListing cones up false).elements.length)

def nativePortalTargetMask [DecidableEq C] (cones : FiniteListing C) (allowed up : C → Bool)
    (inside outside : Nat) (vertex : C) : Bool :=
  if first : up vertex = true then
    nativeCoverMask (V := {v : C // up v = true}) (nativeTagFiberListing cones up true)
      (fun vertex => allowed vertex.val) inside ⟨vertex, first⟩
  else nativeCoverMask (V := {v : C // up v = false}) (nativeTagFiberListing cones up false)
    (fun vertex => allowed vertex.val) outside ⟨vertex, Bool.eq_false_iff.mpr first⟩

theorem native_portal_target_mask_up [DecidableEq C] (cones : FiniteListing C) (allowed up : C → Bool)
    (inside outside : Nat) (vertex : TagFiber up true) :
    nativePortalTargetMask cones allowed up inside outside vertex.val =
      nativeCoverMask (V := {v : C // up v = true}) (nativeTagFiberListing cones up true)
        (fun vertex => allowed vertex.val) inside vertex := dite_eq_left vertex.property

theorem native_portal_target_mask_other [DecidableEq C] (cones : FiniteListing C) (allowed up : C → Bool)
    (inside outside : Nat) (vertex : TagFiber up false) :
    nativePortalTargetMask cones allowed up inside outside vertex.val =
      nativeCoverMask (V := {v : C // up v = false}) (nativeTagFiberListing cones up false)
        (fun vertex => allowed vertex.val) outside vertex := dite_eq_right (Bool.eq_false_iff.mp vertex.property)

theorem native_portal_target_mask_forced [DecidableEq C] (cones : FiniteListing C) (allowed up : C → Bool)
    (inside outside : Nat) (vertex : C) (forced : ¬ allowed vertex = true) :
    nativePortalTargetMask cones allowed up inside outside vertex = true := by
  unfold nativePortalTargetMask
  split <;> exact native_cover_mask_forced _ _ _ _ forced

def nativePortalOtherLabels (up : C → Bool) : LabelIso {vertex : C // ¬ up vertex = true} (TagFiber up false) where
  forward vertex := ⟨vertex.val, Bool.eq_false_iff.mpr vertex.property⟩
  backward vertex := ⟨vertex.val, Bool.eq_false_iff.mp vertex.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

/-- Both side allocations realize the full literal portal-set
conditions from the executable lower/upper population checks. -/
def nativePortalTargetSet [DecidableEq C] (cones : FiniteListing C) (allowed up : C → Bool)
    (inside outside : Nat) (checked : nativePortalAllocationCheck cones allowed up inside outside = true) :
    PortalTargetSet cones (fun vertex => up vertex = true) (fun vertex => ¬ allowed vertex = true) inside outside := by
  have bounds := of_decide_eq_true checked
  refine ⟨fun vertex => nativePortalTargetMask cones allowed up inside outside vertex = true,
    native_portal_target_mask_forced cones allowed up inside outside, ?_, ?_⟩
  · have reindexed := selection_size_marked_relabel
      (subtypeListing cones (fun vertex => up vertex = true)) (nativeTagFiberListing cones up true)
      (LabelIso.identity (TagFiber up true))
      (fun vertex => nativePortalTargetMask cones allowed up inside outside vertex.val = true)
      (fun vertex => nativeCoverMask (V := {v : C // up v = true}) (nativeTagFiberListing cones up true)
        (fun vertex => allowed vertex.val) inside vertex = true)
      (fun vertex => Iff.of_eq (congrArg (fun bit => bit = true)
        (native_portal_target_mask_up cones allowed up inside outside vertex).symm))
    exact reindexed.trans (native_cover_mask_size (V := {v : C // up v = true})
      (nativeTagFiberListing cones up true) (fun vertex => allowed vertex.val) inside bounds.1 bounds.2.1)
  · have reindexed := selection_size_marked_relabel
      (subtypeListing cones (fun vertex => ¬ up vertex = true)) (nativeTagFiberListing cones up false)
      (nativePortalOtherLabels up)
      (fun vertex => nativePortalTargetMask cones allowed up inside outside vertex.val = true)
      (fun vertex => nativeCoverMask (V := {v : C // up v = false}) (nativeTagFiberListing cones up false)
        (fun vertex => allowed vertex.val) outside vertex = true)
      (fun vertex => Iff.of_eq (congrArg (fun bit => bit = true)
        (native_portal_target_mask_other cones allowed up inside outside
          ((nativePortalOtherLabels up).forward vertex)).symm))
    exact reindexed.trans (native_cover_mask_size (V := {v : C // up v = false})
      (nativeTagFiberListing cones up false) (fun vertex => allowed vertex.val) outside bounds.2.2.1 bounds.2.2.2)

theorem native_portal_target_set_check (cones : FiniteListing C) (allowed up : C → Bool)
    (inside outside : Nat)
    (targeted : PortalTargetSet cones (fun vertex => up vertex = true)
      (fun vertex => ¬ allowed vertex = true) inside outside) :
    nativePortalAllocationCheck cones allowed up inside outside = true := by
  have first := selection_size_marked_relabel
    (subtypeListing cones (fun vertex => up vertex = true)) (nativeTagFiberListing cones up true)
    (LabelIso.identity (TagFiber up true)) (fun vertex => targeted.val vertex.val)
    (fun vertex => targeted.val vertex.val) (fun _ => Iff.rfl)
  have firstSize := first.symm.trans targeted.property.2.1
  have second := selection_size_marked_relabel
    (subtypeListing cones (fun vertex => ¬ up vertex = true)) (nativeTagFiberListing cones up false)
    (nativePortalOtherLabels up) (fun vertex => targeted.val vertex.val)
    (fun vertex => targeted.val vertex.val) (fun _ => Iff.rfl)
  have secondSize := second.symm.trans targeted.property.2.2
  have firstBounds := native_cover_population_bounds (nativeTagFiberListing cones up true)
    (fun vertex => allowed vertex.val) (fun vertex => targeted.val vertex.val)
    (fun vertex forced => targeted.property.1 vertex.val forced)
  have secondBounds := native_cover_population_bounds (nativeTagFiberListing cones up false)
    (fun vertex => allowed vertex.val) (fun vertex => targeted.val vertex.val)
    (fun vertex forced => targeted.property.1 vertex.val forced)
  rw [firstSize] at firstBounds
  rw [secondSize] at secondBounds
  unfold nativePortalAllocationCheck
  exact decide_eq_true ⟨firstBounds.1, firstBounds.2, secondBounds.1, secondBounds.2⟩

theorem native_portal_allocation_check_iff [DecidableEq C] (cones : FiniteListing C) (allowed up : C → Bool)
    (inside outside : Nat) :
    nativePortalAllocationCheck cones allowed up inside outside = true ↔
      Nonempty (PortalTargetSet cones (fun vertex => up vertex = true)
        (fun vertex => ¬ allowed vertex = true) inside outside) :=
  ⟨fun checked => ⟨nativePortalTargetSet cones allowed up inside outside checked⟩,
    fun ⟨targeted⟩ => native_portal_target_set_check cones allowed up inside outside targeted⟩

def nativePortalTargetTag [DecidableEq C] (cones : FiniteListing C) (allowed up : C → Bool)
    (inside outside : Nat) (vertex : C) : Bool × Bool :=
  (up vertex, nativePortalTargetMask cones allowed up inside outside vertex)

theorem native_portal_target_tag_semantic [DecidableEq C] (cones : FiniteListing C) (allowed up : C → Bool)
    (inside outside : Nat) (checked : nativePortalAllocationCheck cones allowed up inside outside = true)
    (vertex : C) :
    nativePortalTargetTag cones allowed up inside outside vertex =
      portalTargetTag (fun vertex => up vertex = true) (nativePortalTargetSet cones allowed up inside outside checked).val
        vertex := by
  classical
  simp only [nativePortalTargetTag, portalTargetTag, nativePortalTargetSet]
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    exact (@decide_eq_true_iff (up vertex = true) (Classical.propDecidable _)).symm
  · apply Bool.eq_iff_iff.mpr
    exact (@decide_eq_true_iff (nativePortalTargetMask cones allowed up inside outside vertex = true)
      (Classical.propDecidable _)).symm

/-- The constructed native target tags have exactly the four class
populations used by the manuscript's two-binomial portal allocation. -/
theorem native_portal_target_class_population [DecidableEq C] (cones : FiniteListing C) (allowed up : C → Bool)
    (inside outside : Nat) (checked : nativePortalAllocationCheck cones allowed up inside outside = true)
    (color : Bool × Bool) :
    (cones.elements.filter (fun vertex => decide (nativePortalTargetTag cones allowed up inside outside vertex = color))).length =
      portalTargetClassPopulation (cones.elements.filter up).length
        (cones.elements.length - (cones.elements.filter up).length) inside outside color := by
  have counted := native_tag_fiber_semantic_length cones (nativePortalTargetTag cones allowed up inside outside) color
  have tags := funext (native_portal_target_tag_semantic cones allowed up inside outside checked)
  have modeled := congrArg (fun tag : C → Bool × Bool => (tagFiberListing cones tag color).elements.length) tags
  have exactPopulation := portal_target_color_population cones (fun vertex => up vertex = true)
    (fun vertex => ¬ allowed vertex = true) inside outside (nativePortalTargetSet cones allowed up inside outside checked) color
  have upSize := layer_plain_chosen_cone_count cones (fun vertex => up vertex = true) up (fun _ => Iff.rfl)
  rw [upSize] at exactPopulation
  exact counted.trans (modeled.trans exactPopulation)

/-- The native portal population rows derive all required bucket sizes
for the actual code-to-cone label allocation. -/
theorem native_portal_shape_allocation_check [DecidableEq C] (code : LayerFocusShapeCode)
    (cones : FiniteListing C) (allowed up : C → Bool) (inside outside : Nat)
    (checked : nativePortalAllocationCheck cones allowed up inside outside = true)
    (populations : ∀ color, layerFocusShapeClassPopulation code color =
      portalTargetClassPopulation (cones.elements.filter up).length
        (cones.elements.length - (cones.elements.filter up).length) inside outside color) :
    layerFocusShapeAllocationCheck code cones (nativePortalTargetTag cones allowed up inside outside) = true := by
  apply (layer_focus_shape_allocation_check_iff _ _ _).mpr
  intro color
  exact (populations color).trans
    (native_portal_target_class_population cones allowed up inside outside checked color).symm

/-- The actual portal-compatible representative is built directly from
the native target buckets, without selecting an actual forest or labeling. -/
def nativePortalShapeRepresentative [DecidableEq C] (code : LayerFocusShapeCode)
    (cones : FiniteListing C) (allowed up : C → Bool) (inside outside : Nat) :
    Option (FocusMarkedShapeFamily (layerFocusShapeForest code)
      (nativePortalTargetTag cones allowed up inside outside)) :=
  if nativePortalAllocationCheck cones allowed up inside outside = true then
    layerFocusShapeCheckedRepresentative code cones (nativePortalTargetTag cones allowed up inside outside)
  else none

theorem native_portal_shape_representative_some [DecidableEq C] (code : LayerFocusShapeCode)
    (cones : FiniteListing C) (allowed up : C → Bool) (inside outside : Nat)
    (checked : nativePortalAllocationCheck cones allowed up inside outside = true)
    (populations : ∀ color, layerFocusShapeClassPopulation code color =
      portalTargetClassPopulation (cones.elements.filter up).length
        (cones.elements.length - (cones.elements.filter up).length) inside outside color) :
    ∃ representative, nativePortalShapeRepresentative code cones allowed up inside outside = some representative := by
  let same := (layer_focus_shape_allocation_check_iff _ _ _).mp
    (native_portal_shape_allocation_check code cones allowed up inside outside checked populations)
  refine ⟨layerFocusShapeAllocatedMarkedShape code cones (nativePortalTargetTag cones allowed up inside outside) same, ?_⟩
  unfold nativePortalShapeRepresentative
  rw [ite_eq_left checked, layer_focus_shape_checked_representative_some _ _ _
    (native_portal_shape_allocation_check code cones allowed up inside outside checked populations)]

end ReducibleFlow.Formal

