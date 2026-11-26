module
public import NumericGuardedConvolutionCells

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def numericInventoryRemoveCycle (profile : NumericCycleProfile) (length : Nat) (positive : 0 < length) : NumericCycleProfile where
  bound := profile.bound
  multiplicity := removeOrbitInventory profile.multiplicity length
  zero := by
    have different : length ≠ 0 := by omega
    simp [removeOrbitInventory, different, profile.zero]
  outside := by
    intro target beyond
    simp [removeOrbitInventory, profile.outside target beyond]

def profileAnchorPeriodContentCell (headers : NumericCycleProfile → Nat)
    (blocks : NumericCycleProfile → NumericCycleProfile → Nat)
    (selected remainder output : NumericCycleProfile) (period : Nat) : Nat :=
  if 0 < output.multiplicity (period + 1) then
    singleOrbitContentCell headers selected period *
      blocks remainder (numericInventoryRemoveCycle output (period + 1) (Nat.zero_lt_succ period))
  else 0

def profileAnchorContentCell (headers : NumericCycleProfile → Nat)
    (blocks : NumericCycleProfile → NumericCycleProfile → Nat)
    (selected remainder output : NumericCycleProfile) : Nat :=
  NatPrefixSum (numericCycleProfileWeight selected)
    (profileAnchorPeriodContentCell headers blocks selected remainder output)

def profileAnchoredBlockContentCell (headers : NumericCycleProfile → Nat)
    (blocks : NumericCycleProfile → NumericCycleProfile → Nat)
    (profile : NumericCycleProfile) (anchor : NumericCycleProfileIndex profile) (output : NumericCycleProfile) : Nat :=
  Int.toNat (((numericCycleVectorArithmeticListing (numericAnchorIndexRemainder profile anchor)).elements.map (fun vector =>
    numericCycleSelectionBinomial (numericAnchorIndexRemainder profile anchor) vector *
      (profileAnchorContentCell headers blocks
        (numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
        (numericAnchoredRemainderProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
        output : Int))).sum)

theorem profile_anchor_content_cell_model (headers : NumericCycleProfile → Nat)
    (selected remainder output : NumericCycleProfile) :
    profileAnchorContentCell headers (fun profile inventory => numericEquivariantBlockTable profile inventory.multiplicity)
      selected remainder output = anchorContentCell headers numericEquivariantBlockTable selected remainder output.multiplicity := rfl

theorem profile_anchored_block_content_cell_model
    (profile : NumericCycleProfile) (anchor : NumericCycleProfileIndex profile) (output : NumericCycleProfile) :
    profileAnchoredBlockContentCell numericFixedHeaderTable
      (fun child inventory => numericEquivariantBlockTable child inventory.multiplicity) profile anchor output =
        numericEquivariantBlockTable profile output.multiplicity :=
  anchored_block_content_cell_model profile anchor output.multiplicity

theorem profile_anchor_content_cell_smaller_lookup (parentWeight : Nat)
    (selected remainder output : NumericCycleProfile)
    (selectedBound : numericCycleProfileWeight selected ≤ parentWeight)
    (remainderBound : numericCycleProfileWeight remainder < parentWeight)
    (firstHeader secondHeader : NumericCycleProfile → Nat)
    (firstBlock secondBlock : NumericCycleProfile → NumericCycleProfile → Nat)
    (headers : ∀ child, numericCycleProfileWeight child < parentWeight → firstHeader child = secondHeader child)
    (blocks : ∀ child, numericCycleProfileWeight child < parentWeight → ∀ inventory,
      firstBlock child inventory = secondBlock child inventory) :
    profileAnchorContentCell firstHeader firstBlock selected remainder output =
      profileAnchorContentCell secondHeader secondBlock selected remainder output := by
  unfold profileAnchorContentCell
  apply congrArg (NatPrefixSum (numericCycleProfileWeight selected))
  funext period
  have content := single_orbit_content_cell_smaller_lookup selected period firstHeader secondHeader
    (fun child smaller => headers child (Nat.lt_of_lt_of_le smaller selectedBound))
  have remaining := blocks remainder remainderBound
    (numericInventoryRemoveCycle output (period + 1) (Nat.zero_lt_succ period))
  unfold profileAnchorPeriodContentCell
  rw [content, remaining]

theorem profile_anchored_block_content_cell_smaller_lookup
    (profile : NumericCycleProfile) (anchor : NumericCycleProfileIndex profile) (output : NumericCycleProfile)
    (firstHeader secondHeader : NumericCycleProfile → Nat)
    (firstBlock secondBlock : NumericCycleProfile → NumericCycleProfile → Nat)
    (headers : ∀ child, numericCycleProfileWeight child < numericCycleProfileWeight profile → firstHeader child = secondHeader child)
    (blocks : ∀ child, numericCycleProfileWeight child < numericCycleProfileWeight profile → ∀ inventory,
      firstBlock child inventory = secondBlock child inventory) :
    profileAnchoredBlockContentCell firstHeader firstBlock profile anchor output =
      profileAnchoredBlockContentCell secondHeader secondBlock profile anchor output := by
  apply congrArg Int.toNat
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  rw [profile_anchor_content_cell_smaller_lookup (numericCycleProfileWeight profile)
    (numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
    (numericAnchoredRemainderProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector) output
    (numeric_anchored_selected_weight_le profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
    (numeric_anchored_remainder_weight_lt profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
    firstHeader secondHeader firstBlock secondBlock headers blocks]

end ReducibleFlow.Formal

