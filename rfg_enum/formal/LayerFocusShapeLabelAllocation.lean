module
public import NativeTagFiberLabels
public import LayerFocusShapeClasses

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

def layerFocusShapeAllocationCheck (code : LayerFocusShapeCode) (cones : FiniteListing C)
    (targetTag : C → Bool × Bool) : Bool :=
  focusChartClassListing.elements.all (fun color => decide (layerFocusShapeClassPopulation code color =
    (cones.elements.filter (fun vertex => decide (targetTag vertex = color))).length))

theorem layer_focus_shape_allocation_check_iff (code : LayerFocusShapeCode) (cones : FiniteListing C)
    (targetTag : C → Bool × Bool) :
    layerFocusShapeAllocationCheck code cones targetTag = true ↔
      ∀ color, layerFocusShapeClassPopulation code color =
        (cones.elements.filter (fun vertex => decide (targetTag vertex = color))).length := by
  simp only [layerFocusShapeAllocationCheck, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun checked color => checked color (focusChartClassListing.complete color),
    fun checked color _ => checked color⟩

/-- Native matching of all four code-vertex buckets to the supplied
literal target labels, with exact UP/targeted bits preserved. -/
def layerFocusShapeLabelAllocation [DecidableEq C] (code : LayerFocusShapeCode)
    (cones : FiniteListing C) (targetTag : C → Bool × Bool)
    (same : ∀ color, layerFocusShapeClassPopulation code color =
      (cones.elements.filter (fun vertex => decide (targetTag vertex = color))).length) :
    ColoredLabelIso (layerFocusShapeClassTag code) targetTag :=
  nativeEqualTagLabels (layerFocusShapeVertexListing code) cones (layerFocusShapeClassTag code) targetTag same

def layerFocusShapeAllocatedForest [DecidableEq C] (code : LayerFocusShapeCode)
    (cones : FiniteListing C) (targetTag : C → Bool × Bool)
    (same : ∀ color, layerFocusShapeClassPopulation code color =
      (cones.elements.filter (fun vertex => decide (targetTag vertex = color))).length) : RootedFocusForest C :=
  transportForest (layerFocusShapeLabelAllocation code cones targetTag same).val (layerFocusShapeForest code)

theorem layer_focus_shape_allocated_forest_chart [DecidableEq C] (code : LayerFocusShapeCode)
    (cones : FiniteListing C) (targetTag : C → Bool × Bool)
    (same : ∀ color, layerFocusShapeClassPopulation code color =
      (cones.elements.filter (fun vertex => decide (targetTag vertex = color))).length) (vertex : C) :
    focusChartTag (layerFocusShapeAllocatedForest code cones targetTag same) vertex = targetTag vertex := by
  let labels := layerFocusShapeLabelAllocation code cones targetTag same
  change focusChartTag (transportForest labels.val (layerFocusShapeForest code)) vertex = targetTag vertex
  have carried := (transported_focus_chart_tag labels.val (layerFocusShapeForest code) (labels.val.backward vertex)).trans
    ((layer_focus_shape_class_tag code (labels.val.backward vertex)).symm.trans
      (labels.property (labels.val.backward vertex)).symm)
  exact (labels.val.right_inverse vertex) ▸ carried

def layerFocusShapeAllocatedMarkedShape [DecidableEq C] (code : LayerFocusShapeCode)
    (cones : FiniteListing C) (targetTag : C → Bool × Bool)
    (same : ∀ color, layerFocusShapeClassPopulation code color =
      (cones.elements.filter (fun vertex => decide (targetTag vertex = color))).length) :
    FocusMarkedShapeFamily (layerFocusShapeForest code) targetTag :=
  ⟨layerFocusShapeAllocatedForest code cones targetTag same,
    ⟨(layerFocusShapeLabelAllocation code cones targetTag same).val, rfl⟩,
    layer_focus_shape_allocated_forest_chart code cones targetTag same⟩

theorem layer_focus_shape_marked_family_allocation_check (code : LayerFocusShapeCode)
    (cones : FiniteListing C) (targetTag : C → Bool × Bool)
    (forest : FocusMarkedShapeFamily (layerFocusShapeForest code) targetTag) :
    layerFocusShapeAllocationCheck code cones targetTag = true := by
  obtain ⟨chart, carried⟩ := focus_marked_shape_has_chart (layerFocusShapeForest code) targetTag forest
  let nativeChart : ColoredLabelIso (layerFocusShapeClassTag code) targetTag :=
    ⟨chart.val, fun vertex => (chart.property vertex).trans (layer_focus_shape_class_tag code vertex).symm⟩
  apply (layer_focus_shape_allocation_check_iff code cones targetTag).mpr
  intro color
  exact native_colored_label_bucket_sizes (layerFocusShapeVertexListing code) cones
    (layerFocusShapeClassTag code) targetTag nativeChart color

theorem layer_focus_shape_allocation_check_family_iff [DecidableEq C] (code : LayerFocusShapeCode)
    (cones : FiniteListing C) (targetTag : C → Bool × Bool) :
    layerFocusShapeAllocationCheck code cones targetTag = true ↔
      Nonempty (FocusMarkedShapeFamily (layerFocusShapeForest code) targetTag) :=
  ⟨fun checked => ⟨layerFocusShapeAllocatedMarkedShape code cones targetTag
      ((layer_focus_shape_allocation_check_iff code cones targetTag).mp checked)⟩,
    fun ⟨forest⟩ => layer_focus_shape_marked_family_allocation_check code cones targetTag forest⟩

/-- The runtime check constructs the actual compatible forest when it
exists; rejection is exact emptiness of the literal marked-focus family. -/
def layerFocusShapeCheckedRepresentative [DecidableEq C] (code : LayerFocusShapeCode)
    (cones : FiniteListing C) (targetTag : C → Bool × Bool) :
    Option (FocusMarkedShapeFamily (layerFocusShapeForest code) targetTag) :=
  if checked : layerFocusShapeAllocationCheck code cones targetTag = true then
    some (layerFocusShapeAllocatedMarkedShape code cones targetTag
      ((layer_focus_shape_allocation_check_iff code cones targetTag).mp checked))
  else none

theorem layer_focus_shape_checked_representative_some [DecidableEq C] (code : LayerFocusShapeCode)
    (cones : FiniteListing C) (targetTag : C → Bool × Bool)
    (checked : layerFocusShapeAllocationCheck code cones targetTag = true) :
    layerFocusShapeCheckedRepresentative code cones targetTag =
      some (layerFocusShapeAllocatedMarkedShape code cones targetTag
        ((layer_focus_shape_allocation_check_iff code cones targetTag).mp checked)) :=
  dite_eq_left checked

theorem layer_focus_shape_checked_representative_none [DecidableEq C] (code : LayerFocusShapeCode)
    (cones : FiniteListing C) (targetTag : C → Bool × Bool)
    (rejected : layerFocusShapeAllocationCheck code cones targetTag ≠ true) :
    layerFocusShapeCheckedRepresentative code cones targetTag = none := dite_eq_right rejected

end ReducibleFlow.Formal

