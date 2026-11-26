module
public import NumericAnchoredSelectionRealization
public import FiberSelectionVectorRealization

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem numeric_anchored_profile_value_at_vector (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile)
    (vector : NumericCycleSelectionVector (numericAnchorIndexRemainder profile anchor)) (inventory : Nat → Nat) :
    anchoredInventoryProfileValue (numericCycleProfileVertexListing profile) (numericCycleProfileIndexListing profile)
      (numericCycleProfilePermutation profile) (numericCycleProfileIndexLength profile)
      (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile) (fun index => index.fst)
      (numericCycleAnchorVertex profile anchor) inventory
      ((numericAnchorHistogramVectorLabels profile anchor).forward vector) =
        anchorContentCell numericFixedHeaderTable numericEquivariantBlockTable
          (numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
          (numericAnchoredRemainderProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector) inventory := by
  obtain ⟨selected, same⟩ := anchored_cycle_histogram_surjective (numericCycleProfileIndexListing profile) anchor
    (fun index => index.fst) ((numericAnchorHistogramVectorLabels profile anchor).forward vector)
  rw [← same]
  exact (anchored_inventory_profile_value_at (numericCycleProfileVertexListing profile) (numericCycleProfileIndexListing profile)
    (numericCycleProfilePermutation profile) (numericCycleProfileIndexLength profile)
    (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile) (fun index => index.fst)
    (fun _ _ equal => congrArg Fin.val equal) (numericCycleAnchorVertex profile anchor) inventory selected).trans
      (numeric_anchored_inventory_coefficient_model profile anchor vector selected same inventory)

theorem numeric_block_anchored_arithmetic_vector_recurrence (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile) (inventory : Nat → Nat) :
    (numericEquivariantBlockTable profile inventory : Int) =
      ((numericCycleVectorArithmeticListing (numericAnchorIndexRemainder profile anchor)).elements.map (fun vector =>
        numericCycleSelectionBinomial (numericAnchorIndexRemainder profile anchor) vector *
          (anchorContentCell numericFixedHeaderTable numericEquivariantBlockTable
            (numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
            (numericAnchoredRemainderProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
            inventory : Int))).sum := by
  let value := anchoredInventoryProfileValue (numericCycleProfileVertexListing profile) (numericCycleProfileIndexListing profile)
    (numericCycleProfilePermutation profile) (numericCycleProfileIndexLength profile)
    (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile) (fun index => index.fst)
    (numericCycleAnchorVertex profile anchor) inventory
  let vectors := fiberSelectionVectorListing (remainingCycleListing (numericCycleProfileIndexListing profile) anchor)
    (finListing (profile.bound + 1)) (fun index => index.val.fst)
  let coefficient := fun counts : FiberSelectionVector (remainingCycleListing (numericCycleProfileIndexListing profile) anchor)
      (fun index => index.val.fst) =>
    ((finListing (profile.bound + 1)).elements.map (fun length =>
      Binomial (tagFiberListing (remainingCycleListing (numericCycleProfileIndexListing profile) anchor)
        (fun index => index.val.fst) length).elements.length (counts length).val)).prod
  have recurrence := equivariant_inventory_cycle_histogram_recurrence (numericCycleProfileVertexListing profile)
    (numericCycleProfileIndexListing profile) (finListing (profile.bound + 1)) (numericCycleProfilePermutation profile)
    (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile)
    (fun index => index.fst) (fun _ _ equal => congrArg Fin.val equal) (numericCycleAnchorVertex profile anchor) inventory
  change numericEquivariantBlockTable profile inventory =
    (vectors.elements.map (fun counts => coefficient counts * value counts)).sum at recurrence
  have lifted := congrArg (fun count : Nat => (count : Int)) recurrence
  have casted := sum_map_nat_cast vectors.elements (fun counts => coefficient counts * value counts)
  have terms : (vectors.elements.map (fun counts => (coefficient counts * value counts : Int))).sum =
      (vectors.elements.map (fun counts =>
        ((finListing (profile.bound + 1)).elements.map (fun length =>
          (Binomial (tagFiberListing (remainingCycleListing (numericCycleProfileIndexListing profile) anchor)
            (fun index => index.val.fst) length).elements.length (counts length).val : Int))).prod * (value counts : Int))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro counts _
    rw [product_map_nat_cast, ← Int.natCast_mul]
  exact lifted.trans (casted.symm.trans (terms.trans
    (numeric_anchor_vector_histogram_sum profile anchor (fun counts => (value counts : Int))
      (fun vector => (anchorContentCell numericFixedHeaderTable numericEquivariantBlockTable
        (numericAnchoredSelectedProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector)
        (numericAnchoredRemainderProfile profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor) vector) inventory : Int))
      (fun vector => congrArg (fun count : Nat => (count : Int))
        (numeric_anchored_profile_value_at_vector profile anchor vector inventory)))))

end ReducibleFlow.Formal

