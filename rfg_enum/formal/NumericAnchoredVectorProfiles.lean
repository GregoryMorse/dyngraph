module
public import NumericAnchorCycleProfiles
public import NumericCombinedCycleProfiles

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def numericAnchoredSelectedProfile (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length)
    (selected : NumericCycleSelectionVector (numericCycleAnchorRemainder profile length present)) : NumericCycleProfile :=
  numericCycleProfileSum (numericCycleSelectedProfile profile (numericCycleAnchorSelection profile length present))
    (numericCycleSelectedProfile (numericCycleAnchorRemainder profile length present) selected)

def numericAnchoredRemainderProfile (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length)
    (selected : NumericCycleSelectionVector (numericCycleAnchorRemainder profile length present)) : NumericCycleProfile :=
  numericCycleRemainderProfile (numericCycleAnchorRemainder profile length present) selected

theorem numeric_anchored_profiles_inventory_split (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length)
    (selected : NumericCycleSelectionVector (numericCycleAnchorRemainder profile length present)) (target : Nat) :
    (numericAnchoredSelectedProfile profile length present selected).multiplicity target +
      (numericAnchoredRemainderProfile profile length present selected).multiplicity target = profile.multiplicity target := by
  change ((numericCycleSelectedProfile profile (numericCycleAnchorSelection profile length present)).multiplicity target +
    (numericCycleSelectedProfile (numericCycleAnchorRemainder profile length present) selected).multiplicity target) +
      (numericCycleRemainderProfile (numericCycleAnchorRemainder profile length present) selected).multiplicity target = _
  rw [Nat.add_assoc, numeric_selection_profile_multiplicity_split]
  exact numeric_selection_profile_multiplicity_split profile (numericCycleAnchorSelection profile length present) target

theorem numeric_anchored_profiles_weight_split (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length)
    (selected : NumericCycleSelectionVector (numericCycleAnchorRemainder profile length present)) :
    numericCycleProfileWeight (numericAnchoredSelectedProfile profile length present selected) +
      numericCycleProfileWeight (numericAnchoredRemainderProfile profile length present selected) = numericCycleProfileWeight profile := by
  have outer := numeric_selection_profile_weight_split profile (numericCycleAnchorSelection profile length present)
  change numericCycleProfileWeight (numericCycleSelectedProfile profile (numericCycleAnchorSelection profile length present)) +
    numericCycleProfileWeight (numericCycleAnchorRemainder profile length present) = numericCycleProfileWeight profile at outer
  have inner := numeric_selection_profile_weight_split (numericCycleAnchorRemainder profile length present) selected
  unfold numericAnchoredSelectedProfile numericAnchoredRemainderProfile
  rw [numeric_cycle_profile_sum_weight]
  omega

theorem numeric_anchored_selected_weight_le (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length)
    (selected : NumericCycleSelectionVector (numericCycleAnchorRemainder profile length present)) :
    numericCycleProfileWeight (numericAnchoredSelectedProfile profile length present selected) ≤ numericCycleProfileWeight profile := by
  have split := numeric_anchored_profiles_weight_split profile length present selected
  omega

theorem numeric_anchored_remainder_weight_lt (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length)
    (selected : NumericCycleSelectionVector (numericCycleAnchorRemainder profile length present)) :
    numericCycleProfileWeight (numericAnchoredRemainderProfile profile length present selected) < numericCycleProfileWeight profile :=
  Nat.lt_of_le_of_lt (numeric_remainder_profile_weight_le (numericCycleAnchorRemainder profile length present) selected)
    (numeric_cycle_anchor_remainder_weight_lt profile length present)

theorem numeric_anchored_content_smaller_lookup (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length)
    (selected : NumericCycleSelectionVector (numericCycleAnchorRemainder profile length present))
    (inventory : Nat → Nat) (firstHeader secondHeader : NumericCycleProfile → Nat)
    (firstBlock secondBlock : NumericCycleProfile → (Nat → Nat) → Nat)
    (headers : ∀ child, numericCycleProfileWeight child < numericCycleProfileWeight profile →
      firstHeader child = secondHeader child)
    (blocks : ∀ child, numericCycleProfileWeight child < numericCycleProfileWeight profile →
      ∀ index, firstBlock child index = secondBlock child index) :
    anchorContentCell firstHeader firstBlock
        (numericAnchoredSelectedProfile profile length present selected)
        (numericAnchoredRemainderProfile profile length present selected) inventory =
      anchorContentCell secondHeader secondBlock
        (numericAnchoredSelectedProfile profile length present selected)
        (numericAnchoredRemainderProfile profile length present selected) inventory := by
  have periods :
      anchorPeriodContentCell firstHeader firstBlock
          (numericAnchoredSelectedProfile profile length present selected)
          (numericAnchoredRemainderProfile profile length present selected) inventory =
        anchorPeriodContentCell secondHeader secondBlock
          (numericAnchoredSelectedProfile profile length present selected)
          (numericAnchoredRemainderProfile profile length present selected) inventory := by
    funext period
    exact anchor_period_content_cell_smaller_lookup (numericCycleProfileWeight profile)
      (numericAnchoredSelectedProfile profile length present selected)
      (numericAnchoredRemainderProfile profile length present selected) inventory period
      (numeric_anchored_selected_weight_le profile length present selected)
      (numeric_anchored_remainder_weight_lt profile length present selected)
      firstHeader secondHeader firstBlock secondBlock headers blocks
  unfold anchorContentCell
  rw [periods]

end ReducibleFlow.Formal

