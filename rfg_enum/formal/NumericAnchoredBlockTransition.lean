module
public import NumericAnchoredVectorRecurrences

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def anchoredBlockContentCell (fixedHeaderValue : NumericCycleProfile → Nat)
    (blockValue : NumericCycleProfile → (Nat → Nat) → Nat)
    (profile : NumericCycleProfile) (anchor : NumericCycleProfileIndex profile) (inventory : Nat → Nat) : Nat :=
  Int.toNat (((numericCycleVectorArithmeticListing (numericAnchorIndexRemainder profile anchor)).elements.map (fun vector =>
    numericCycleSelectionBinomial (numericAnchorIndexRemainder profile anchor) vector *
      (anchorContentCell fixedHeaderValue blockValue
        (numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
        (numericAnchoredRemainderProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
        inventory : Int))).sum)

theorem anchored_block_content_cell_model (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile) (inventory : Nat → Nat) :
    anchoredBlockContentCell numericFixedHeaderTable numericEquivariantBlockTable profile anchor inventory =
      numericEquivariantBlockTable profile inventory :=
  (congrArg Int.toNat (numeric_block_anchored_arithmetic_vector_recurrence profile anchor inventory)).symm

theorem anchored_block_content_cell_smaller_lookup (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile) (inventory : Nat → Nat)
    (firstHeader secondHeader : NumericCycleProfile → Nat)
    (firstBlock secondBlock : NumericCycleProfile → (Nat → Nat) → Nat)
    (headers : ∀ child, numericCycleProfileWeight child < numericCycleProfileWeight profile →
      firstHeader child = secondHeader child)
    (blocks : ∀ child, numericCycleProfileWeight child < numericCycleProfileWeight profile →
      ∀ index, firstBlock child index = secondBlock child index) :
    anchoredBlockContentCell firstHeader firstBlock profile anchor inventory =
      anchoredBlockContentCell secondHeader secondBlock profile anchor inventory := by
  apply congrArg Int.toNat
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  rw [numeric_anchored_content_smaller_lookup profile anchor.fst.val
    (numeric_anchor_index_cycle_present profile anchor) vector inventory
    firstHeader secondHeader firstBlock secondBlock headers blocks]

end ReducibleFlow.Formal

