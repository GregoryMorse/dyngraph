module
public import NumericAnchoredVectorProfiles
public import NumericCycleVectorEnumeration

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem numeric_anchor_index_cycle_present (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile) : 0 < profile.multiplicity anchor.fst.val :=
  Nat.lt_of_le_of_lt (Nat.zero_le anchor.snd.val) anchor.snd.isLt

def numericAnchorIndexRemainder (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile) : NumericCycleProfile :=
  numericCycleAnchorRemainder profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor)

theorem numeric_anchor_index_remaining_inventory (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile) :
    CycleIndexLengthInventory (remainingCycleListing (numericCycleProfileIndexListing profile) anchor)
      (fun index => numericCycleProfileIndexLength profile index.val) =
        (numericAnchorIndexRemainder profile anchor).multiplicity :=
  numeric_cycle_anchor_remaining_listing_model (numericCycleProfileIndexListing profile)
    (numericCycleProfileIndexLength profile) anchor profile (numeric_cycle_profile_index_inventory profile)
    (numeric_anchor_index_cycle_present profile anchor)

def numericAnchorLengthFiberLabels (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile) (length : Fin (profile.bound + 1)) :
    LabelIso
      (TagFiber (fun index : RootComplement anchor => index.val.fst) length)
      (TagFiber (fun index : RootComplement anchor => numericCycleProfileIndexLength profile index.val) length.val) where
  forward value := ⟨value.val, congrArg Fin.val value.property⟩
  backward value := ⟨value.val, Fin.ext value.property⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

theorem numeric_anchor_index_fin_fiber (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile) (length : Fin (profile.bound + 1)) :
    (tagFiberListing (remainingCycleListing (numericCycleProfileIndexListing profile) anchor)
      (fun index => index.val.fst) length).elements.length =
        (numericAnchorIndexRemainder profile anchor).multiplicity length.val := by
  let cycles := remainingCycleListing (numericCycleProfileIndexListing profile) anchor
  let labels := numericAnchorLengthFiberLabels profile anchor length
  have transported := bijection_listing_length
    (tagFiberListing cycles (fun index => index.val.fst) length)
    (tagFiberListing cycles (fun index => numericCycleProfileIndexLength profile index.val) length.val)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact transported.trans ((cycle_index_inventory_length_fiber cycles
    (fun index => numericCycleProfileIndexLength profile index.val) length.val).trans
      (congrFun (numeric_anchor_index_remaining_inventory profile anchor) length.val))

noncomputable def numericAnchorHistogramVectorLabels (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile) :
    LabelIso (NumericCycleSelectionVector (numericAnchorIndexRemainder profile anchor))
      (FiberSelectionVector (remainingCycleListing (numericCycleProfileIndexListing profile) anchor)
        (fun index => index.val.fst)) where
  forward selected length := ⟨(selected length).val, by
    rw [numeric_anchor_index_fin_fiber]
    exact (selected length).isLt⟩
  backward counts length := ⟨(counts length).val, by
    rw [← numeric_anchor_index_fin_fiber profile anchor length]
    exact (counts length).isLt⟩
  left_inverse selected := funext (fun _ => Fin.ext rfl)
  right_inverse counts := funext (fun _ => Fin.ext rfl)

theorem numeric_anchor_histogram_binomial_model (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile)
    (selected : NumericCycleSelectionVector (numericAnchorIndexRemainder profile anchor)) :
    ((finListing (profile.bound + 1)).elements.map (fun length =>
      (Binomial (tagFiberListing (remainingCycleListing (numericCycleProfileIndexListing profile) anchor)
        (fun index => index.val.fst) length).elements.length
        (((numericAnchorHistogramVectorLabels profile anchor).forward selected) length).val : Int))).prod =
      numericCycleSelectionBinomial (numericAnchorIndexRemainder profile anchor) selected := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro length _
  exact congrArg (fun population => (Binomial population (selected length).val : Int))
    (numeric_anchor_index_fin_fiber profile anchor length)

theorem numeric_anchor_vector_histogram_sum (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile)
    (value : FiberSelectionVector (remainingCycleListing (numericCycleProfileIndexListing profile) anchor)
      (fun index => index.val.fst) → Int)
    (numericValue : NumericCycleSelectionVector (numericAnchorIndexRemainder profile anchor) → Int)
    (same : ∀ selected, value ((numericAnchorHistogramVectorLabels profile anchor).forward selected) = numericValue selected) :
    ((fiberSelectionVectorListing (remainingCycleListing (numericCycleProfileIndexListing profile) anchor)
      (finListing (profile.bound + 1)) (fun index => index.val.fst)).elements.map (fun counts =>
        ((finListing (profile.bound + 1)).elements.map (fun length =>
          (Binomial (tagFiberListing (remainingCycleListing (numericCycleProfileIndexListing profile) anchor)
            (fun index => index.val.fst) length).elements.length (counts length).val : Int))).prod * value counts)).sum =
      ((numericCycleVectorArithmeticListing (numericAnchorIndexRemainder profile anchor)).elements.map (fun selected =>
        numericCycleSelectionBinomial (numericAnchorIndexRemainder profile anchor) selected * numericValue selected)).sum := by
  let firstWeight := fun selected : NumericCycleSelectionVector (numericAnchorIndexRemainder profile anchor) =>
    numericCycleSelectionBinomial (numericAnchorIndexRemainder profile anchor) selected * numericValue selected
  let secondWeight := fun counts : FiberSelectionVector
      (remainingCycleListing (numericCycleProfileIndexListing profile) anchor) (fun index => index.val.fst) =>
    ((finListing (profile.bound + 1)).elements.map (fun length =>
      (Binomial (tagFiberListing (remainingCycleListing (numericCycleProfileIndexListing profile) anchor)
        (fun index => index.val.fst) length).elements.length (counts length).val : Int))).prod * value counts
  have terms : ∀ selected, secondWeight ((numericAnchorHistogramVectorLabels profile anchor).forward selected) = firstWeight selected := by
    intro selected
    dsimp only [firstWeight, secondWeight]
    exact congr (congrArg Int.mul (numeric_anchor_histogram_binomial_model profile anchor selected)) (same selected)
  exact (weighted_sum_relabel_integer (numericCycleVectorArithmeticListing (numericAnchorIndexRemainder profile anchor))
    (fiberSelectionVectorListing (remainingCycleListing (numericCycleProfileIndexListing profile) anchor)
      (finListing (profile.bound + 1)) (fun index => index.val.fst))
    (numericAnchorHistogramVectorLabels profile anchor) firstWeight secondWeight (fun selected => (terms selected).symm)).symm

end ReducibleFlow.Formal

