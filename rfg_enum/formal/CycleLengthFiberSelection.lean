module
public import NumericAnchorHistogramVectors
public import FiberSelectionVectorTotals

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def finValueFiberLabels (width : Nat) (tag : V → Fin width) (length : Fin width) :
    LabelIso (TagFiber tag length) (TagFiber (fun vertex => (tag vertex).val) length.val) where
  forward value := ⟨value.val, congrArg Fin.val value.property⟩
  backward value := ⟨value.val, Fin.ext value.property⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

theorem cycle_length_inventory_fin_tag (vertices : FiniteListing V) (width : Nat)
    (tag : V → Fin width) (length : Fin width) :
    CycleIndexLengthInventory vertices (fun vertex => (tag vertex).val) length.val =
      (tagFiberListing vertices tag length).elements.length := by
  let labels := finValueFiberLabels width tag length
  have transported := bijection_listing_length (tagFiberListing vertices tag length)
    (tagFiberListing vertices (fun vertex => (tag vertex).val) length.val)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact ((cycle_index_inventory_length_fiber vertices (fun vertex => (tag vertex).val) length.val).symm.trans
    transported.symm)

theorem cycle_length_inventory_selected_fin_tag (vertices : FiniteListing V) (width : Nat)
    (tag : V → Fin width) (selected : V → Prop) (length : Fin width) :
    CycleIndexLengthInventory (subtypeListing vertices selected) (fun vertex => (tag vertex.val).val) length.val =
      (fiberSelectionVector vertices tag selected length).val :=
  (cycle_length_inventory_fin_tag (subtypeListing vertices selected) width (fun vertex => tag vertex.val) length).trans
    (selected_tag_fiber_listing_size vertices tag selected length)

theorem cycle_length_inventory_fin_tag_outside (vertices : FiniteListing V) (width : Nat)
    (tag : V → Fin width) (length : Nat) (outside : width ≤ length) :
    CycleIndexLengthInventory vertices (fun vertex => (tag vertex).val) length = 0 := by
  unfold CycleIndexLengthInventory
  have terms := List.map_congr_left (l := vertices.elements)
    (fun vertex _ => show (if (tag vertex).val = length then (1 : Nat) else 0) = 0 from by
      apply if_neg
      have bounded := (tag vertex).isLt
      omega)
  exact (congrArg List.sum terms).trans (sum_map_zero_weights _)

theorem cycle_length_inventory_anchored_selection_split (vertices : FiniteListing V)
    (sizes : V → Nat) (anchor : V) (selected : UnrootedAnchorBlock V anchor) (length : Nat) :
    CycleIndexLengthInventory (subtypeListing vertices selected.val) (fun vertex => sizes vertex.val) length =
      singletonOrbitInventory (sizes anchor) length +
        CycleIndexLengthInventory
          (subtypeListing (remainingCycleListing vertices anchor) (rootAnchorRestriction selected))
          (fun vertex => sizes vertex.val.val) length := by
  classical
  let labels := rootAnchorSelectedLabels selected
  let rest := subtypeListing (remainingCycleListing vertices anchor) (rootAnchorRestriction selected)
  let value : Sum Unit {vertex : RootComplement anchor // rootAnchorRestriction selected vertex} → Nat :=
    fun tag => match tag with
      | .inl _ => if sizes anchor = length then 1 else 0
      | .inr vertex => if sizes vertex.val.val = length then 1 else 0
  have terms : ∀ vertex : {vertex : V // selected.val vertex},
      (if sizes vertex.val = length then (1 : Nat) else 0) = value (labels.forward vertex) := by
    intro vertex
    by_cases same : vertex.val = anchor <;> simp [labels, rootAnchorSelectedLabels, value, same]
  have transported := weighted_sum_relabel (subtypeListing vertices selected.val)
    (sumListing unitListing rest) labels (fun vertex => if sizes vertex.val = length then (1 : Nat) else 0) value terms
  simpa only [CycleIndexLengthInventory, sumListing, unitListing, List.map_append, List.map_map,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp_def,
    Nat.add_zero, singletonOrbitInventory, rest, value] using transported

end ReducibleFlow.Formal

