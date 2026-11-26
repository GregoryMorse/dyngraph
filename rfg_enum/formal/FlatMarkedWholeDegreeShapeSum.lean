module
public import FlatMarkedWholeProfileDegreeCount

@[expose] public section

/-! ALL literal shapes partition the WHOLE original marked full-outdegree
fiber. The original graph count is its complete degree-refined native sum. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

abbrev FlatMarkedWholeDegreeValidGraph (V : Type u) (h x : V) (vertices : FiniteListing V) (j : Nat) :=
  {graph : FlatMarkedWholeValidGraph V h x // selectionSize vertices.elements (fun v => graph.val.val x v) = j}

abbrev FlatMarkedWholeDegreeShapeGraphs (vertices : FiniteListing V) (h x : V) (j : Nat) :=
  (shape : FlatMarkedLiteralShapeKey vertices.elements.length) ×
    FlatMarkedWholeDegreeProfileGraph vertices h x shape.val.1 shape.val.2 j

noncomputable def flatMarkedWholeDegreeShapeLabels (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (j : Nat) :
    LabelIso (FlatMarkedWholeDegreeValidGraph V h x vertices j)
      (FlatMarkedWholeDegreeShapeGraphs vertices h x j) := by
  let coarse := flatMarkedWholeShapeGraphLabels vertices different
  let predicate := fun parts : FlatMarkedWholeShapeGraphs vertices h x =>
    selectionSize vertices.elements (fun v => parts.2.val.val x v) = j
  let refined := markedSubtypeLabels coarse
    (fun graph => selectionSize vertices.elements (fun v => graph.val.val x v) = j) predicate
    (fun graph => by
      have same := congrArg Subtype.val (coarse.left_inverse graph)
      change (coarse.forward graph).2.val = graph.val at same
      change (selectionSize vertices.elements (fun v => (coarse.forward graph).2.val.val x v) = j) ↔ _
      rw [same])
  let regroup : LabelIso {parts : FlatMarkedWholeShapeGraphs vertices h x // predicate parts}
      (FlatMarkedWholeDegreeShapeGraphs vertices h x j) := {
    forward := fun parts => ⟨parts.val.1, ⟨parts.val.2, parts.property⟩⟩
    backward := fun parts => ⟨⟨parts.1, parts.2.val⟩, parts.2.property⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  exact refined.trans regroup

noncomputable def flatMarkedWholeDegreeValidGraphListing (vertices : FiniteListing V) (h x : V) (j : Nat) :
    FiniteListing (FlatMarkedWholeDegreeValidGraph V h x vertices j) :=
  subtypeListing (flatMarkedWholeValidGraphListing vertices h x)
    (fun graph => selectionSize vertices.elements (fun v => graph.val.val x v) = j)

noncomputable def flatMarkedWholeDegreeShapeNative (n j : Nat) : Nat :=
  ((flatMarkedShapes n).map (fun shape => match shape.1 with
    | [] => 0
    | (k, g) :: rest => numericSequentialMultinomial (n - 2) (flatMarkedLabelGroups shape.1 shape.2) *
        flatMarkedRecursiveFirstDegreeNative k g rest shape.2 j)).sum

theorem flat_marked_WHOLE_original_degree_native_shape_sum (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (j : Nat) :
    finiteCardinality ⟨flatMarkedWholeDegreeValidGraphListing vertices h x j⟩ =
      flatMarkedWholeDegreeShapeNative vertices.elements.length j := by
  let shapes := flatMarkedLiteralShapeListing vertices.elements.length
  let rows := fun shape : FlatMarkedLiteralShapeKey vertices.elements.length =>
    subtypeListing (flatMarkedWholeProfileGraphListing vertices h x shape.val.1 shape.val.2)
      (fun graph => selectionSize vertices.elements (fun v => graph.val.val x v) = j)
  let labels := flatMarkedWholeDegreeShapeLabels vertices different j
  rw [cardinality_bijection _ ⟨sigmaListing shapes rows⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse,
    cardinality_sigma shapes (fun shape => ⟨rows shape⟩)]
  let weight := fun shape : List (Nat × Nat) × Nat => match shape.1 with
    | [] => 0
    | (k, g) :: rest => numericSequentialMultinomial (vertices.elements.length - 2)
        (flatMarkedLabelGroups shape.1 shape.2) * flatMarkedRecursiveFirstDegreeNative k g rest shape.2 j
  have rowCount : ∀ shape : FlatMarkedLiteralShapeKey vertices.elements.length,
      finiteCardinality ⟨rows shape⟩ = weight shape.val := by
    intro shape
    rcases shape with ⟨⟨kg, c⟩, legal⟩
    cases kg with
    | nil => exact False.elim (legal.1 rfl)
    | cons pair rest =>
      rcases pair with ⟨k, g⟩
      exact flat_marked_WHOLE_original_fixed_profile_degree_native_count vertices different k g c j rest legal
  have counted : (shapes.elements.map (fun shape => finiteCardinality ⟨rows shape⟩)).sum =
      (shapes.elements.map (fun shape => weight shape.val)).sum := by
    apply congrArg List.sum
    exact List.map_congr_left (fun shape _ => rowCount shape)
  rw [counted]
  change (((flatMarkedShapes vertices.elements.length).attach.map _).map _).sum = _
  rw [List.map_map]
  change ((flatMarkedShapes vertices.elements.length).attach.map (weight ∘ Subtype.val)).sum = _
  rw [← List.map_map, List.attach_map_subtype_val]
  rfl

theorem flat_marked_whole_degree_shape_native_zero (j : Nat) : flatMarkedWholeDegreeShapeNative 0 j = 0 := by
  simp [flatMarkedWholeDegreeShapeNative, flatMarkedShapes, flatMarkedShapeTails]
theorem flat_marked_whole_degree_shape_native_one (j : Nat) : flatMarkedWholeDegreeShapeNative 1 j = 0 := by
  simp [flatMarkedWholeDegreeShapeNative, flatMarkedShapes, flatMarkedShapeTails]

end ReducibleFlow.Formal

