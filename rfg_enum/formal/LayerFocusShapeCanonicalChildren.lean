module
public import LayerFocusShapeEnumeration
public import FiniteLabeling
public import WeightedRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

/-- Pool-ordered child lists are canonical representatives of their
literal multisets. Permuting their entries cannot produce a different list. -/
theorem layer_focus_shape_pool_children_perm_unique (pool : List LayerFocusShapeCode)
    (distinct : pool.Nodup) (first second : List LayerFocusShapeCode)
    (firstOrdered : LayerFocusShapePoolChildren pool first)
    (secondOrdered : LayerFocusShapePoolChildren pool second) (permutation : first.Perm second) : first = second := by
  induction pool generalizing first second with
  | nil => exact firstOrdered.trans secondOrdered.symm
  | cons head pool ih =>
    obtain ⟨fresh, tailDistinct⟩ := List.nodup_cons.mp distinct
    obtain ⟨firstCount, rest, firstShape, restOrdered⟩ := firstOrdered
    obtain ⟨secondCount, other, secondShape, otherOrdered⟩ := secondOrdered
    rw [firstShape, secondShape] at permutation ⊢
    have restZero := layer_focus_shape_pool_children_absent_count pool rest restOrdered head fresh
    have otherZero := layer_focus_shape_pool_children_absent_count pool other otherOrdered head fresh
    have counts := permutation.countP_eq (fun entry => decide (entry = head))
    simp only [List.countP_append, List.countP_replicate, decide_true, ite_true,
      restZero, otherZero, Nat.add_zero] at counts
    cases counts
    have tailPermutation := (List.perm_append_left_iff (List.replicate firstCount head)).mp permutation
    exact congrArg (fun tail => List.replicate firstCount head ++ tail)
      (ih tailDistinct rest other restOrdered otherOrdered tailPermutation)

/-- A bijection of child slots preserving every child code is precisely
a permutation of the two literal lists, regardless of repeated subtrees. -/
theorem layer_focus_shape_child_slot_permutation (first second : List LayerFocusShapeCode)
    (slots : LabelIso (Fin first.length) (Fin second.length))
    (same : ∀ index : Fin first.length, first[index.val] = second[(slots.forward index).val]) : first.Perm second := by
  have mapped := (label_iso_listing_permutation (finListing first.length) (finListing second.length) slots).map
    (fun index => second[index.val])
  rw [List.map_map] at mapped
  have words : (finListing first.length).elements.map (fun index => second[(slots.forward index).val]) =
      (finListing first.length).elements.map (fun index => first[index.val]) := by
    apply List.map_congr_left
    intro index _
    exact (same index).symm
  dsimp only [Function.comp_def] at mapped
  rw [words] at mapped
  simpa only [finListing, List.finRange, List.map_ofFn, Function.comp_def, List.ofFn_getElem] using mapped

end ReducibleFlow.Formal

