module
public import FlatMarkedLastConeUpstreamPropagation
public import FlatMarkedCoreReturnLabelFactor

@[expose] public section

/-! Exact last-cone Is label multiplier with three fixed physical roles.
The terminal core population is unchanged; one last-cone interior label is removed. -/
namespace ReducibleFlow.Formal
universe u

def flatMarkedLastConeLabelGroups (front : List (Nat × Nat)) (k g c : Nat) : List Nat :=
  flatMarkedLabelGroups (front ++ [(k - 1, g)]) c

theorem flat_marked_last_cone_label_groups_single (k g c : Nat) :
    flatMarkedLastConeLabelGroups [] k g c = [k - 1, g, c - 1] := rfl

theorem flat_marked_last_cone_label_groups_multiple (first : Nat × Nat)
    (rest : List (Nat × Nat)) (k g c : Nat) :
    flatMarkedLastConeLabelGroups (first :: rest) k g c =
      [first.1, first.2] ++ rest.flatMap (fun pair => [1, pair.1, pair.2]) ++ [1, k - 1, g] ++ [c - 1] := by
  simp only [flatMarkedLastConeLabelGroups, List.cons_append, flatMarkedLabelGroups,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

theorem flat_marked_last_cone_reduced_literal_shape (n : Nat)
    (front : List (Nat × Nat)) (k g c : Nat) (interior : 1 ≤ k)
    (shape : FlatMarkedLiteralShape n (front ++ [(k, g)]) c) :
    FlatMarkedLiteralShape (n - 1) (front ++ [(k - 1, g)]) c := by
  refine ⟨(by simp), shape.2.1, ?_⟩
  have total := shape.2.2
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, Nat.add_zero] at total ⊢
  omega

theorem flat_marked_last_cone_physical_label_code_source_count {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (front : List (Nat × Nat)) (k g c : Nat) (interior : 1 ≤ k)
    (shape : FlatMarkedLiteralShape vertices.elements.length (front ++ [(k, g)]) c) :
    flatMarkedLabelsNative (vertices.elements.length - 3) (flatMarkedLastConeLabelGroups front k g c) =
      some (finiteCardinality ⟨flatMarkedCoreReturnLabelCodeListing vertices h x r
        (flatMarkedLastConeLabelGroups front k g c)⟩) := by
  let reduced := subtypeListing vertices (fun v => v ≠ r)
  let entry : {v // v ≠ r} := ⟨h, hr⟩
  let mark : {v // v ≠ r} := ⟨x, xr⟩
  have different : mark ≠ entry := fun same => hx (congrArg Subtype.val same)
  have population : reduced.elements.length = vertices.elements.length - 1 := allowed_one_length vertices r
  have reducedShape : FlatMarkedLiteralShape reduced.elements.length (front ++ [(k - 1, g)]) c := by
    rw [population]
    exact flat_marked_last_cone_reduced_literal_shape _ front k g c interior shape
  have native := flat_marked_literal_label_frame_source_count reduced different _ c reducedShape
  let labels := flatMarkedCoreReturnLabelCodeFrameLabels vertices h x r hx hr xr
    (flatMarkedLastConeLabelGroups front k g c)
  have count := cardinality_bijection
    ⟨flatMarkedCoreReturnLabelCodeListing vertices h x r (flatMarkedLastConeLabelGroups front k g c)⟩
    ⟨flatMarkedLabelFrameListing reduced different (flatMarkedLastConeLabelGroups front k g c)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [population] at native
  exact native.trans (congrArg some count.symm)

end ReducibleFlow.Formal

