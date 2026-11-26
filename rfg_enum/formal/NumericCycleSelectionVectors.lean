module
public import NumericFreeReturnFactors

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def finPrefixLabels (population limit : Nat) (bounded : limit ≤ population) :
    LabelIso {digit : Fin population // digit.val < limit} (Fin limit) where
  forward digit := ⟨digit.val.val, digit.property⟩
  backward digit := ⟨⟨digit.val, Nat.lt_of_lt_of_le digit.isLt bounded⟩, digit.isLt⟩
  left_inverse _ := Subtype.ext (Fin.ext rfl)
  right_inverse _ := Fin.ext rfl

theorem selection_size_fin_prefix (population limit : Nat) (bounded : limit ≤ population) :
    selectionSize (finListing population).elements (fun digit => digit.val < limit) = limit := by
  let labels := finPrefixLabels population limit bounded
  have size := bijection_listing_length (subtypeListing (finListing population) (fun digit => digit.val < limit))
    (finListing limit) labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [selection_size_listing, fin_listing_length] at size
  exact size

abbrev NumericCycleSelectionVector (profile : NumericCycleProfile) :=
  ∀ length : Fin (profile.bound + 1), Fin (profile.multiplicity length.val + 1)

theorem numeric_cycle_selection_bound (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile)
    (length : Fin (profile.bound + 1)) : (selected length).val ≤ profile.multiplicity length.val :=
  Nat.le_of_lt_succ (selected length).isLt

def numericCycleProfileFinFiberLabels (profile : NumericCycleProfile) (length : Fin (profile.bound + 1)) :
    LabelIso (TagFiber (fun index : NumericCycleProfileIndex profile => index.fst) length)
      (Fin (profile.multiplicity length.val)) where
  forward value := ⟨value.val.snd.val, Nat.lt_of_lt_of_eq value.val.snd.isLt
    (congrArg (fun index : Fin (profile.bound + 1) => profile.multiplicity index.val) value.property)⟩
  backward digit := ⟨⟨length, digit⟩, rfl⟩
  left_inverse := by
    rintro ⟨⟨actual, digit⟩, same⟩
    change actual = length at same
    subst actual
    rfl
  right_inverse _ := Fin.ext rfl

theorem numeric_cycle_profile_fin_fiber (profile : NumericCycleProfile) (length : Fin (profile.bound + 1)) :
    (tagFiberListing (numericCycleProfileIndexListing profile) (fun index => index.fst) length).elements.length =
      profile.multiplicity length.val := by
  let labels := numericCycleProfileFinFiberLabels profile length
  exact (bijection_listing_length
    (tagFiberListing (numericCycleProfileIndexListing profile) (fun index => index.fst) length)
    (finListing (profile.multiplicity length.val)) labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (fin_listing_length (profile.multiplicity length.val))

noncomputable def numericCycleSelectionVectorListing (profile : NumericCycleProfile) :
    FiniteListing (NumericCycleSelectionVector profile) :=
  generalPiListing (finListing (profile.bound + 1)) (fun length => finListing (profile.multiplicity length.val + 1))

def numericCycleSelectionVectorLabels (profile : NumericCycleProfile) :
    LabelIso (NumericCycleSelectionVector profile)
      (FiberSelectionVector (numericCycleProfileIndexListing profile) (fun index => index.fst)) where
  forward selected length := ⟨(selected length).val, by
    rw [numeric_cycle_profile_fin_fiber]
    exact (selected length).isLt⟩
  backward counts length := ⟨(counts length).val, by
    rw [← numeric_cycle_profile_fin_fiber profile length]
    exact (counts length).isLt⟩
  left_inverse selected := funext (fun _ => Fin.ext rfl)
  right_inverse counts := funext (fun _ => Fin.ext rfl)

def numericCycleSelectionPredicate (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    NumericCycleProfileIndex profile → Prop :=
  fun index => index.snd.val < (selected index.fst).val

theorem numeric_cycle_prefix_fiber_count (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile)
    (length : Fin (profile.bound + 1)) :
    selectionSize (tagFiberListing (numericCycleProfileIndexListing profile) (fun index => index.fst) length).elements
      (fun value => numericCycleSelectionPredicate profile selected value.val) = (selected length).val := by
  let labels := numericCycleProfileFinFiberLabels profile length
  have transported := selection_size_marked_relabel
    (tagFiberListing (numericCycleProfileIndexListing profile) (fun index => index.fst) length)
    (finListing (profile.multiplicity length.val)) labels
    (fun value => numericCycleSelectionPredicate profile selected value.val)
    (fun digit => digit.val < (selected length).val) (by
      intro value
      change value.val.snd.val < (selected length).val ↔ value.val.snd.val < (selected value.val.fst).val
      have count : (selected value.val.fst).val = (selected length).val :=
        congrArg (fun index : Fin (profile.bound + 1) => (selected index).val) value.property
      exact ⟨fun bound => Nat.lt_of_lt_of_eq bound count.symm, fun bound => Nat.lt_of_lt_of_eq bound count⟩)
  exact transported.trans (selection_size_fin_prefix (profile.multiplicity length.val) (selected length).val
    (numeric_cycle_selection_bound profile selected length))

theorem numeric_cycle_prefix_selection_vector (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    fiberSelectionVector (numericCycleProfileIndexListing profile) (fun index => index.fst)
        (numericCycleSelectionPredicate profile selected) = (numericCycleSelectionVectorLabels profile).forward selected := by
  funext length
  apply Fin.ext
  exact numeric_cycle_prefix_fiber_count profile selected length

theorem numeric_cycle_prefix_selection_vector_roundtrip (profile : NumericCycleProfile)
    (selected : NumericCycleSelectionVector profile) :
    (numericCycleSelectionVectorLabels profile).backward
      (fiberSelectionVector (numericCycleProfileIndexListing profile) (fun index => index.fst)
        (numericCycleSelectionPredicate profile selected)) = selected := by
  rw [numeric_cycle_prefix_selection_vector]
  exact (numericCycleSelectionVectorLabels profile).left_inverse selected

end ReducibleFlow.Formal

