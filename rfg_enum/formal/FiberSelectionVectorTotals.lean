module
public import SubsetFiberMultiplicities

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {C : Type w}

def selectedTagFiberLabels (tag : A → C) (allowed : A → Prop) (c : C) :
    LabelIso (TagFiber (fun value : {a : A // allowed a} => tag value.val) c)
      {value : TagFiber tag c // allowed value.val} where
  forward value := ⟨⟨value.val.val, value.property⟩, value.val.property⟩
  backward value := ⟨⟨value.val.val, value.property⟩, value.val.property⟩
  left_inverse _ := Subtype.ext (Subtype.ext rfl)
  right_inverse _ := Subtype.ext (Subtype.ext rfl)

theorem selected_tag_fiber_listing_size (vertices : FiniteListing A) (tag : A → C)
    (allowed : A → Prop) (c : C) :
    (tagFiberListing (subtypeListing vertices allowed) (fun value => tag value.val) c).elements.length =
      selectionSize (tagFiberListing vertices tag c).elements (splitFiberPredicate tag allowed c) := by
  let source := tagFiberListing (subtypeListing vertices allowed) (fun value => tag value.val) c
  let target := subtypeListing (tagFiberListing vertices tag c) (splitFiberPredicate tag allowed c)
  let labels := selectedTagFiberLabels tag allowed c
  have counted := cardinality_bijection ⟨source⟩ ⟨target⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [cardinality_from_listing _ source, cardinality_from_listing _ target,
    selection_size_listing (tagFiberListing vertices tag c) (splitFiberPredicate tag allowed c)] at counted
  exact counted

theorem fiber_selection_vector_total (vertices : FiniteListing A) (classes : FiniteListing C)
    (tag : A → C) (allowed : A → Prop) :
    (classes.elements.map (fun c => (fiberSelectionVector vertices tag allowed c).val)).sum =
      selectionSize vertices.elements allowed := by
  have sizes := tag_fiber_size_sum (subtypeListing vertices allowed) classes (fun value => tag value.val)
  have entries := congrArg List.sum (List.map_congr_left (l := classes.elements)
    (fun c _ => selected_tag_fiber_listing_size vertices tag allowed c))
  exact entries.symm.trans (sizes.trans (selection_size_listing vertices allowed))

theorem fiber_selection_vector_total_bound (vertices : FiniteListing A) (classes : FiniteListing C)
    (tag : A → C) (counts : FiberSelectionVector vertices tag) :
    (classes.elements.map (fun c => (counts c).val)).sum ≤ vertices.elements.length := by
  have bound : (classes.elements.map (fun c => (counts c).val)).sum ≤
      (classes.elements.map (fun c => (tagFiberListing vertices tag c).elements.length)).sum := by
    induction classes.elements with
    | nil => exact Nat.le_refl 0
    | cons c rest ih => exact Nat.add_le_add (Nat.lt_succ_iff.mp (counts c).isLt) ih
  rw [tag_fiber_size_sum vertices classes tag] at bound
  exact bound

end ReducibleFlow.Formal

