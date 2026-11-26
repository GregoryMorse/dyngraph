module
public import FlatMarkedWholeProfileNativeCount

@[expose] public section

/-! ALL literal shapes partition the WHOLE original proper valid-marked flat
family exactly once. The original graph cardinality equals its native sum. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

abbrev FlatMarkedLiteralShapeKey (n : Nat) :=
  {shape : List (Nat × Nat) × Nat // FlatMarkedLiteralShape n shape.1 shape.2}

noncomputable def flatMarkedLiteralShapeListing (n : Nat) : FiniteListing (FlatMarkedLiteralShapeKey n) where
  elements := (flatMarkedShapes n).attach.map (fun shape =>
    ⟨shape.val, (flat_marked_shapes_mem_iff n shape.val.1 shape.val.2).mp shape.property⟩)
  nodup := by
    have mapped : (((flatMarkedShapes n).attach.map (fun shape =>
        (⟨shape.val, (flat_marked_shapes_mem_iff n shape.val.1 shape.val.2).mp shape.property⟩ : FlatMarkedLiteralShapeKey n))).map Subtype.val).Nodup := by
      simp only [List.map_map, Function.comp_def]
      change ((flatMarkedShapes n).attach.map Subtype.val).Nodup
      rw [List.attach_map_subtype_val]
      exact flat_marked_shapes_nodup n
    exact List.Pairwise.of_map Subtype.val (fun a b different same => different (congrArg Subtype.val same)) mapped
  complete shape := List.mem_map.mpr
    ⟨⟨shape.val, (flat_marked_shapes_mem_iff n shape.val.1 shape.val.2).mpr shape.property⟩, List.mem_attach _ _, rfl⟩

abbrev FlatMarkedWholeValidGraph (V : Type u) (h x : V) :=
  {graph : FlatStrongGraph V h // T1T2Collapse graph.val x}

abbrev FlatMarkedWholeShapeGraphs (vertices : FiniteListing V) (h x : V) :=
  (shape : FlatMarkedLiteralShapeKey vertices.elements.length) ×
    FlatMarkedWholeProfileGraph vertices h x shape.val.1 shape.val.2

theorem flat_marked_actual_profile_current_valid {vertices : FiniteListing V} {h x : V}
    {graph : FlatStrongGraph V h} {c : Nat} {kg : List (Nat × Nat)}
    (profile : FlatMarkedActualShellProfile V vertices h graph x c kg) : T1T2Collapse graph.val x := by
  obtain ⟨allocation, code, mark, same⟩ := flat_marked_whole_original_profile_code profile
  have valid := (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).valid code
  rw [mark, same] at valid
  exact valid

noncomputable def flatMarkedShapesToWholeGraph (vertices : FiniteListing V) (h x : V)
    (parts : FlatMarkedWholeShapeGraphs vertices h x) : FlatMarkedWholeValidGraph V h x :=
  ⟨parts.2.val, flat_marked_actual_profile_current_valid parts.2.property⟩

noncomputable def flatMarkedWholeGraphToShapes (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (graph : FlatMarkedWholeValidGraph V h x) : FlatMarkedWholeShapeGraphs vertices h x :=
  Classical.choose (show ∃ parts : FlatMarkedWholeShapeGraphs vertices h x, parts.2.val = graph.val from by
    obtain ⟨c, kg, profile, shape, _⟩ := flat_marked_actual_complete_literal_shape vertices graph.val different graph.property
    exact ⟨⟨⟨(kg, c), shape⟩, ⟨graph.val, profile⟩⟩, rfl⟩)

theorem flat_marked_whole_graph_shapes_graph (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (graph : FlatMarkedWholeValidGraph V h x) :
    flatMarkedShapesToWholeGraph vertices h x (flatMarkedWholeGraphToShapes vertices different graph) = graph := by
  apply Subtype.ext
  have represented : ∃ parts : FlatMarkedWholeShapeGraphs vertices h x, parts.2.val = graph.val := by
    obtain ⟨c, kg, profile, shape, _⟩ := flat_marked_actual_complete_literal_shape vertices graph.val different graph.property
    exact ⟨⟨⟨(kg, c), shape⟩, ⟨graph.val, profile⟩⟩, rfl⟩
  exact Classical.choose_spec represented

theorem flat_marked_whole_shape_graphs_injective (vertices : FiniteListing V) (h x : V)
    (first second : FlatMarkedWholeShapeGraphs vertices h x) (same : first.2.val = second.2.val) : first = second := by
  rcases first with ⟨⟨⟨kgA, cA⟩, shapeA⟩, ⟨graphA, profileA⟩⟩
  rcases second with ⟨⟨⟨kgB, cB⟩, shapeB⟩, ⟨graphB, profileB⟩⟩
  change graphA = graphB at same
  cases same
  obtain ⟨sizeEq, profileEq⟩ := flat_marked_actual_shell_profile_unique profileA profileB
  cases sizeEq
  cases profileEq
  rfl

theorem flat_marked_whole_shapes_graph_shapes (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (parts : FlatMarkedWholeShapeGraphs vertices h x) :
    flatMarkedWholeGraphToShapes vertices different (flatMarkedShapesToWholeGraph vertices h x parts) = parts := by
  apply flat_marked_whole_shape_graphs_injective vertices h x
  have recovered := flat_marked_whole_graph_shapes_graph vertices different (flatMarkedShapesToWholeGraph vertices h x parts)
  exact congrArg Subtype.val recovered

noncomputable def flatMarkedWholeShapeGraphLabels (vertices : FiniteListing V) {h x : V} (different : x ≠ h) :
    LabelIso (FlatMarkedWholeValidGraph V h x) (FlatMarkedWholeShapeGraphs vertices h x) where
  forward := flatMarkedWholeGraphToShapes vertices different
  backward := flatMarkedShapesToWholeGraph vertices h x
  left_inverse := flat_marked_whole_graph_shapes_graph vertices different
  right_inverse := flat_marked_whole_shapes_graph_shapes vertices different

noncomputable def flatMarkedWholeValidGraphListing (vertices : FiniteListing V) (h x : V) :
    FiniteListing (FlatMarkedWholeValidGraph V h x) :=
  subtypeListing (flatStrongGraphListing vertices h) (fun graph => T1T2Collapse graph.val x)

noncomputable def flatMarkedWholeShapeNative (n : Nat) : Nat :=
  ((flatMarkedShapes n).map (fun shape =>
    numericSequentialMultinomial (n - 2) (flatMarkedLabelGroups shape.1 shape.2) *
      flatMarkedRecursiveNativeProduct shape.1 shape.2)).sum

theorem flat_marked_WHOLE_original_native_shape_sum (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) :
    finiteCardinality ⟨flatMarkedWholeValidGraphListing vertices h x⟩ = flatMarkedWholeShapeNative vertices.elements.length := by
  let shapes := flatMarkedLiteralShapeListing vertices.elements.length
  let rows := fun shape : FlatMarkedLiteralShapeKey vertices.elements.length =>
    flatMarkedWholeProfileGraphListing vertices h x shape.val.1 shape.val.2
  let labels := flatMarkedWholeShapeGraphLabels vertices different
  rw [cardinality_bijection _ ⟨sigmaListing shapes rows⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse,
    cardinality_sigma shapes (fun shape => ⟨rows shape⟩)]
  have rowCount : ∀ shape : FlatMarkedLiteralShapeKey vertices.elements.length,
      finiteCardinality ⟨rows shape⟩ = numericSequentialMultinomial (vertices.elements.length - 2)
        (flatMarkedLabelGroups shape.val.1 shape.val.2) * flatMarkedRecursiveNativeProduct shape.val.1 shape.val.2 := by
    intro shape
    rcases shape with ⟨⟨kg, c⟩, legal⟩
    cases kg with
    | nil => exact False.elim (legal.1 rfl)
    | cons pair rest =>
      rcases pair with ⟨k, g⟩
      exact flat_marked_whole_fixed_profile_native_count vertices different k g c rest legal
  have counted : (shapes.elements.map (fun shape => finiteCardinality ⟨rows shape⟩)).sum =
      (shapes.elements.map (fun shape => numericSequentialMultinomial (vertices.elements.length - 2)
        (flatMarkedLabelGroups shape.val.1 shape.val.2) * flatMarkedRecursiveNativeProduct shape.val.1 shape.val.2)).sum := by
    apply congrArg List.sum
    exact List.map_congr_left (fun shape _ => rowCount shape)
  rw [counted]
  change (((flatMarkedShapes vertices.elements.length).attach.map _).map _).sum = _
  rw [List.map_map]
  change ((flatMarkedShapes vertices.elements.length).attach.map
    (fun shape => numericSequentialMultinomial (vertices.elements.length - 2)
      (flatMarkedLabelGroups shape.val.1 shape.val.2) * flatMarkedRecursiveNativeProduct shape.val.1 shape.val.2)).sum = _
  let weight := fun shape : List (Nat × Nat) × Nat =>
    numericSequentialMultinomial (vertices.elements.length - 2) (flatMarkedLabelGroups shape.1 shape.2) *
      flatMarkedRecursiveNativeProduct shape.1 shape.2
  change ((flatMarkedShapes vertices.elements.length).attach.map (weight ∘ Subtype.val)).sum = _
  rw [← List.map_map, List.attach_map_subtype_val]
  rfl

theorem flat_marked_whole_shape_native_zero : flatMarkedWholeShapeNative 0 = 0 := by
  simp [flatMarkedWholeShapeNative, flatMarkedShapes, flatMarkedShapeTails]
theorem flat_marked_whole_shape_native_one : flatMarkedWholeShapeNative 1 = 0 := by
  simp [flatMarkedWholeShapeNative, flatMarkedShapes, flatMarkedShapeTails]

end ReducibleFlow.Formal

