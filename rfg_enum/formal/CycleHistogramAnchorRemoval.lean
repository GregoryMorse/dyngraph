module
public import NumericAnchorContentCells
public import AnchoredCycleMultiplicityGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {I : Type u}

open Classical

noncomputable def cycleAnchorComplementLabels (anchor : I) : LabelIso I (Sum Unit (RootComplement anchor)) where
  forward index := if same : index = anchor then .inl () else .inr ⟨index, same⟩
  backward tag := match tag with
    | .inl _ => anchor
    | .inr index => index.val
  left_inverse index := by
    by_cases same : index = anchor
    · simp only [dif_pos same]
      exact same.symm
    · simp only [dif_neg same]
  right_inverse tag := by
    cases tag with
    | inl value =>
      cases value
      rw [dif_pos (show anchor = anchor from rfl)]
    | inr index => rw [dif_neg index.property]

theorem cycle_length_inventory_anchor_split (cycles : FiniteListing I) (sizes : I → Nat)
    (anchor : I) (length : Nat) :
    CycleIndexLengthInventory cycles sizes length =
      (if sizes anchor = length then 1 else 0) +
        CycleIndexLengthInventory (remainingCycleListing cycles anchor) (fun index => sizes index.val) length := by
  let labels := cycleAnchorComplementLabels anchor
  let value : Sum Unit (RootComplement anchor) → Nat := fun tag => match tag with
    | .inl _ => if sizes anchor = length then 1 else 0
    | .inr index => if sizes index.val = length then 1 else 0
  have weights : ∀ index, (if sizes index = length then (1 : Nat) else 0) = value (labels.forward index) := by
    intro index
    by_cases same : index = anchor <;> simp [labels, cycleAnchorComplementLabels, value, same]
  have transported := weighted_sum_relabel cycles (sumListing unitListing (remainingCycleListing cycles anchor))
    labels (fun index => if sizes index = length then (1 : Nat) else 0) value weights
  simpa only [CycleIndexLengthInventory, sumListing, unitListing, List.map_append, List.map_map,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Function.comp_def, Nat.add_zero, value] using transported

theorem cycle_length_inventory_anchor_add (cycles : FiniteListing I) (sizes : I → Nat) (anchor : I) :
    addOrbitInventories (singletonOrbitInventory (sizes anchor))
      (CycleIndexLengthInventory (remainingCycleListing cycles anchor) (fun index => sizes index.val)) =
        CycleIndexLengthInventory cycles sizes := by
  funext length
  exact (cycle_length_inventory_anchor_split cycles sizes anchor length).symm

theorem cycle_length_inventory_anchor_remove (cycles : FiniteListing I) (sizes : I → Nat) (anchor : I) :
    CycleIndexLengthInventory (remainingCycleListing cycles anchor) (fun index => sizes index.val) =
      removeOrbitInventory (CycleIndexLengthInventory cycles sizes) (sizes anchor) :=
  ((singleton_orbit_inventory_add_iff _ _ (sizes anchor)).mp
    (cycle_length_inventory_anchor_add cycles sizes anchor)).2

theorem cycle_length_inventory_anchor_present (cycles : FiniteListing I) (sizes : I → Nat) (anchor : I) :
    0 < CycleIndexLengthInventory cycles sizes (sizes anchor) :=
  ((singleton_orbit_inventory_add_iff _ _ (sizes anchor)).mp
    (cycle_length_inventory_anchor_add cycles sizes anchor)).1

end ReducibleFlow.Formal

