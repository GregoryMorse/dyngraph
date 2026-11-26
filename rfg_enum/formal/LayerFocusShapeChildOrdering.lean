module
public import LayerFocusShapeCanonicalChildren
public import LayerFocusShapeClasses
public import ColoredLabelIsomorphisms

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Native ordering of child multisets by the accumulated subtree pool.
Every occurrence is retained; each pool entry is emitted in one block. -/
def layerFocusShapeOrderChildren : List LayerFocusShapeCode → List LayerFocusShapeCode → List LayerFocusShapeCode
  | [], _ => []
  | child :: pool, children =>
    List.replicate (children.countP (fun entry => decide (entry = child))) child ++
      layerFocusShapeOrderChildren pool (children.filter (fun entry => decide (entry ≠ child)))

theorem layer_focus_shape_order_children_ordered (pool children : List LayerFocusShapeCode) :
    LayerFocusShapePoolChildren pool (layerFocusShapeOrderChildren pool children) := by
  induction pool generalizing children with
  | nil => rfl
  | cons child pool ih => exact ⟨_, _, rfl, ih _⟩

theorem layer_focus_shape_order_children_permutation (pool children : List LayerFocusShapeCode)
    (supported : ∀ child, child ∈ children → child ∈ pool) :
    children.Perm (layerFocusShapeOrderChildren pool children) := by
  induction pool generalizing children with
  | nil =>
    have empty : children = [] := List.eq_nil_iff_forall_not_mem.mpr (fun child member => by
      have impossible := supported child member
      cases impossible)
    cases empty
    exact List.Perm.refl _
  | cons child pool ih =>
    let rest := children.filter (fun entry => decide (entry ≠ child))
    have restSupported : ∀ entry, entry ∈ rest → entry ∈ pool := by
      intro entry member
      obtain ⟨present, different⟩ := List.mem_filter.mp member
      exact (List.mem_cons.mp (supported entry present)).resolve_left (of_decide_eq_true different)
    have selected : children.filter (fun entry => decide (entry = child)) =
        List.replicate (children.countP (fun entry => decide (entry = child))) child := by
      apply List.eq_replicate_iff.mpr
      refine ⟨List.countP_eq_length_filter.symm, ?_⟩
      intro entry member
      exact of_decide_eq_true (List.mem_filter.mp member).2
    have partition := (List.filter_append_perm (fun entry => decide (entry = child)) children).symm
    have negated : (fun entry : LayerFocusShapeCode => !(decide (entry = child))) =
        (fun entry => decide (entry ≠ child)) := by
      funext entry
      simp
    rw [selected, negated] at partition
    exact partition.trans ((ih rest restSupported).append_left _)

theorem layer_focus_shape_children_size_sum (children : List LayerFocusShapeCode) :
    layerFocusShapeChildrenSize children = (children.map layerFocusShapeSize).sum := by
  induction children with
  | nil => rfl
  | cons child children ih => simp only [layerFocusShapeChildrenSize, List.map_cons, List.sum_cons, ih]

theorem layer_focus_shape_order_children_size (pool children : List LayerFocusShapeCode)
    (supported : ∀ child, child ∈ children → child ∈ pool) :
    layerFocusShapeChildrenSize (layerFocusShapeOrderChildren pool children) = layerFocusShapeChildrenSize children := by
  rw [layer_focus_shape_children_size_sum, layer_focus_shape_children_size_sum]
  exact (permutation_sum_nat ((layer_focus_shape_order_children_permutation pool children supported).map
    layerFocusShapeSize)).symm

theorem layer_focus_shape_order_children_generated (pool children : List LayerFocusShapeCode)
    (supported : ∀ child, child ∈ children → child ∈ pool) :
    layerFocusShapeOrderChildren pool children ∈ layerFocusShapeChildMultisets pool (layerFocusShapeChildrenSize children) :=
  (layer_focus_shape_child_multisets_mem pool _ _).mpr
    ⟨layer_focus_shape_order_children_ordered pool children, layer_focus_shape_order_children_size pool children supported⟩

open Classical

theorem layer_focus_shape_tag_population (vertices : FiniteListing V) (tag : V → LayerFocusShapeCode)
    (code : LayerFocusShapeCode) :
    (tagFiberListing vertices tag code).elements.length =
      (vertices.elements.map tag).countP (fun entry => decide (entry = code)) := by
  refine (selection_size_listing vertices (fun vertex => tag vertex = code)).trans ?_
  refine (layer_plain_chosen_cone_count vertices (fun vertex => tag vertex = code)
    (fun vertex => decide (tag vertex = code)) (fun _ => by simp only [decide_eq_true_eq])).trans ?_
  rw [List.countP_map, List.countP_eq_length_filter]
  rfl

theorem layer_focus_shape_word_population (children : List LayerFocusShapeCode) (code : LayerFocusShapeCode) :
    (tagFiberListing (finListing children.length) (fun index => children[index.val]) code).elements.length =
      children.countP (fun entry => decide (entry = code)) := by
  have words : (finListing children.length).elements.map (fun index => children[index.val]) = children := by
    simp only [finListing, List.finRange, List.map_ofFn, Function.comp_def, List.ofFn_getElem]
  exact (layer_focus_shape_tag_population _ _ code).trans
    (congrArg (fun words => words.countP (fun entry => decide (entry = code))) words)

/-- A list with exactly the same child-code multiset as the actual root
children admits a genuine slot bijection preserving every chosen code.
Repeated child codes retain their distinct actual child roots. -/
noncomputable def layerFocusShapeWordTargetLabels (children : List LayerFocusShapeCode)
    (vertices : FiniteListing V) (tag : V → LayerFocusShapeCode)
    (permutation : children.Perm (vertices.elements.map tag)) :
    ColoredLabelIso (fun index : Fin children.length => children[index.val]) tag :=
  equalColorSizeLabels (finListing children.length) vertices _ tag (fun code =>
    (layer_focus_shape_word_population children code).trans
      ((permutation.countP_eq (fun entry => decide (entry = code))).trans
        (layer_focus_shape_tag_population vertices tag code).symm))

end ReducibleFlow.Formal

