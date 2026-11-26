module
public import ArithmeticSingleOrbitTransitions
public import NumericEquivariantTableValues

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem numeric_single_orbit_content_table_model {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation = profile.multiplicity)
    (length : Nat) (anchor : V) :
    ExactSingleOrbitDecoratedNumber vertices permutation length anchor =
      singleOrbitContentCell numericFixedHeaderTable profile length := by
  let labels := numericCycleProfileSourceLabels vertices permutation profile same
  have transported := exact_single_orbit_number_relabel vertices (numericCycleProfileVertexListing profile)
    labels permutation (numericCycleProfilePermutation profile)
    (numeric_cycle_profile_source_labels_commutes vertices permutation profile same) length anchor
  have model := numeric_uniform_single_orbit_content_model (numericCycleProfileVertexListing profile)
    (numericCycleProfileIndexListing profile) (numericCycleProfilePermutation profile)
    (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)
    (numericCycleProfileAtlas profile) profile (numeric_cycle_profile_index_inventory profile) length (labels.forward anchor)
  exact transported.trans (model.trans (numeric_uniform_single_orbit_content_cell profile length))

def anchorPeriodContentCell (fixedHeaderValue : NumericCycleProfile → Nat)
    (blockValue : NumericCycleProfile → (Nat → Nat) → Nat)
    (selected remainder : NumericCycleProfile) (inventory : Nat → Nat) (length : Nat) : Nat :=
  if 0 < inventory (length + 1) then
    singleOrbitContentCell fixedHeaderValue selected length *
      blockValue remainder (removeOrbitInventory inventory (length + 1))
  else 0

theorem anchor_period_inventory_coefficient_numeric_cell {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (anchor : V)
    (selection : AnchoredInvariantSelection permutation anchor)
    (selected remainder : NumericCycleProfile)
    (selectedInventory : PermutationOrbitInventory (subtypeListing vertices selection.val.val)
      (invariantSubsetPermutation permutation selection.val) = selected.multiplicity)
    (remainderInventory : PermutationOrbitInventory (subtypeListing vertices (fun vertex => ¬ selection.val.val vertex))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selection.val)) = remainder.multiplicity)
    (inventory : Nat → Nat) (length : Nat) :
    anchorPeriodInventoryCoefficient vertices permutation anchor selection inventory length =
      anchorPeriodContentCell numericFixedHeaderTable numericEquivariantBlockTable selected remainder inventory length := by
  unfold anchorPeriodInventoryCoefficient anchorPeriodContentCell
  rw [numeric_single_orbit_content_table_model (subtypeListing vertices selection.val.val)
    (invariantSubsetPermutation permutation selection.val) selected selectedInventory length ⟨anchor, selection.property⟩,
    numeric_equivariant_block_table_model (subtypeListing vertices (fun vertex => ¬ selection.val.val vertex))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selection.val))
      remainder remainderInventory (removeOrbitInventory inventory (length + 1))]

def anchorContentCell (fixedHeaderValue : NumericCycleProfile → Nat)
    (blockValue : NumericCycleProfile → (Nat → Nat) → Nat)
    (selected remainder : NumericCycleProfile) (inventory : Nat → Nat) : Nat :=
  NatPrefixSum (numericCycleProfileWeight selected)
    (anchorPeriodContentCell fixedHeaderValue blockValue selected remainder inventory)

theorem anchor_inventory_coefficient_numeric_cell {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (anchor : V)
    (selection : AnchoredInvariantSelection permutation anchor)
    (selected remainder : NumericCycleProfile)
    (selectedInventory : PermutationOrbitInventory (subtypeListing vertices selection.val.val)
      (invariantSubsetPermutation permutation selection.val) = selected.multiplicity)
    (remainderInventory : PermutationOrbitInventory (subtypeListing vertices (fun vertex => ¬ selection.val.val vertex))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selection.val)) = remainder.multiplicity)
    (inventory : Nat → Nat) :
    anchorInventoryCoefficient vertices permutation anchor selection inventory =
      anchorContentCell numericFixedHeaderTable numericEquivariantBlockTable selected remainder inventory := by
  have selectedWeight := (numeric_cycle_profile_weight_invariant
    (actualPermutationNumericProfile (subtypeListing vertices selection.val.val)
      (invariantSubsetPermutation permutation selection.val)) selected selectedInventory).symm.trans
        (actual_permutation_numeric_profile_weight (subtypeListing vertices selection.val.val)
          (invariantSubsetPermutation permutation selection.val))
  have terms : anchorPeriodInventoryCoefficient vertices permutation anchor selection inventory =
      anchorPeriodContentCell numericFixedHeaderTable numericEquivariantBlockTable selected remainder inventory := by
    funext length
    exact anchor_period_inventory_coefficient_numeric_cell vertices permutation anchor selection selected remainder
      selectedInventory remainderInventory inventory length
  unfold anchorInventoryCoefficient anchorContentCell
  rw [← selectedWeight, terms]

theorem anchor_period_content_cell_zero_without_inventory
    (fixedHeaderValue : NumericCycleProfile → Nat) (blockValue : NumericCycleProfile → (Nat → Nat) → Nat)
    (selected remainder : NumericCycleProfile) (inventory : Nat → Nat) (length : Nat)
    (missing : inventory (length + 1) = 0) :
    anchorPeriodContentCell fixedHeaderValue blockValue selected remainder inventory length = 0 := by
  unfold anchorPeriodContentCell
  simp [missing]

theorem anchor_period_content_cell_smaller_lookup (parentWeight : Nat)
    (selected remainder : NumericCycleProfile) (inventory : Nat → Nat) (length : Nat)
    (selectedBound : numericCycleProfileWeight selected ≤ parentWeight)
    (remainderBound : numericCycleProfileWeight remainder < parentWeight)
    (firstHeader secondHeader : NumericCycleProfile → Nat)
    (firstBlock secondBlock : NumericCycleProfile → (Nat → Nat) → Nat)
    (headers : ∀ child, numericCycleProfileWeight child < parentWeight → firstHeader child = secondHeader child)
    (blocks : ∀ child, numericCycleProfileWeight child < parentWeight → ∀ index, firstBlock child index = secondBlock child index) :
    anchorPeriodContentCell firstHeader firstBlock selected remainder inventory length =
      anchorPeriodContentCell secondHeader secondBlock selected remainder inventory length := by
  have content := single_orbit_content_cell_smaller_lookup selected length firstHeader secondHeader
    (fun child smaller => headers child (Nat.lt_of_lt_of_le smaller selectedBound))
  have remaining := blocks remainder remainderBound (removeOrbitInventory inventory (length + 1))
  unfold anchorPeriodContentCell
  rw [content, remaining]

end ReducibleFlow.Formal

