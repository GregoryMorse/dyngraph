module
public import NumericPointedCoReachProfileInvariance
public import EquivariantRootedNumericVectorFormula

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def pointedInvariantSupportBlockLabels (permutation : LabelIso V V) (exit : V) :
    LabelIso {selected : InvariantPredicate permutation // selected.val exit}
      (EquivariantRootedBlock permutation exit) where
  forward selected := ⟨⟨selected.val.val, selected.property⟩, selected.val.property⟩
  backward block := ⟨⟨block.val.val, block.property⟩, block.val.property⟩
  left_inverse _ := Subtype.ext (Subtype.ext rfl)
  right_inverse _ := Subtype.ext (Subtype.ext rfl)

theorem pointed_invariant_support_block_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (exit : V) (weight : InvariantPredicate permutation → Int) :
    ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
      if selected.val exit then weight selected else 0)).sum =
      ((equivariantRootedBlockListing vertices permutation exit).elements.map (fun block =>
        weight ⟨block.val.val, block.property⟩)).sum := by
  classical
  exact (weighted_subtype_sum_integer (invariantPredicateListing vertices permutation)
    (fun selected => selected.val exit) weight).symm.trans
    (weighted_sum_relabel_integer
      (subtypeListing (invariantPredicateListing vertices permutation) (fun selected => selected.val exit))
      (equivariantRootedBlockListing vertices permutation exit) (pointedInvariantSupportBlockLabels permutation exit)
      (fun selected => weight selected.val) (fun block => weight ⟨block.val.val, block.property⟩) (fun _ => rfl))

theorem actual_pointed_support_numeric_profile_sum {X : Type} (vertices : FiniteListing X)
    (permutation : LabelIso X X) (exit : X) (fixed : permutation.forward exit = exit)
    (weight : NumericCycleProfile → NumericCycleProfile → Int)
    (invariant : ∀ firstSelected secondSelected firstRemainder secondRemainder,
      firstSelected.multiplicity = secondSelected.multiplicity →
      firstRemainder.multiplicity = secondRemainder.multiplicity →
      weight firstSelected firstRemainder = weight secondSelected secondRemainder) :
    ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
      if selected.val exit then weight (actualMarkedNumericProfile vertices permutation selected)
        (actualUnmarkedNumericProfile vertices permutation selected) else 0)).sum =
      ((invariantPredicateListing (subtypeListing vertices (fun v => v ≠ exit))
        (fixedRootComplementPermutation permutation exit fixed)).elements.map (fun selected =>
          weight (numericRootPoolProfile (actualMarkedNumericProfile (subtypeListing vertices (fun v => v ≠ exit))
            (fixedRootComplementPermutation permutation exit fixed) selected))
            (actualUnmarkedNumericProfile (subtypeListing vertices (fun v => v ≠ exit))
              (fixedRootComplementPermutation permutation exit fixed) selected))).sum := by
  have blocks := pointed_invariant_support_block_sum vertices permutation exit
    (fun selected => weight (actualMarkedNumericProfile vertices permutation selected)
      (actualUnmarkedNumericProfile vertices permutation selected))
  have normalized := congrArg List.sum (List.map_congr_left
    (l := (equivariantRootedBlockListing vertices permutation exit).elements) (fun block _ =>
      invariant _ _ _ _ (rooted_block_pool_profile vertices permutation fixed block)
        (rooted_block_outside_profile vertices permutation fixed block)))
  exact blocks.trans (normalized.trans (weighted_sum_relabel_integer
    (equivariantRootedBlockListing vertices permutation exit)
    (invariantPredicateListing (subtypeListing vertices (fun v => v ≠ exit))
      (fixedRootComplementPermutation permutation exit fixed))
    (rootedBlockNonrootSelectionLabels permutation exit fixed) _ _ (fun _ => rfl)))

theorem actual_pointed_support_profile_vector_sum {X : Type} (vertices : FiniteListing X)
    (permutation : LabelIso X X) (exit : X) (fixed : permutation.forward exit = exit)
    (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory (subtypeListing vertices (fun v => v ≠ exit))
      (fixedRootComplementPermutation permutation exit fixed) = profile.multiplicity)
    (weight : NumericCycleProfile → NumericCycleProfile → Int)
    (invariant : ∀ firstSelected secondSelected firstRemainder secondRemainder,
      firstSelected.multiplicity = secondSelected.multiplicity →
      firstRemainder.multiplicity = secondRemainder.multiplicity →
      weight firstSelected firstRemainder = weight secondSelected secondRemainder) :
    ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
      if selected.val exit then weight (actualMarkedNumericProfile vertices permutation selected)
        (actualUnmarkedNumericProfile vertices permutation selected) else 0)).sum =
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
        numericCycleSelectionBinomial profile selected *
          weight (numericRootPoolProfile (numericCycleSelectedProfile profile selected))
            (numericCycleRemainderProfile profile selected))).sum := by
  let others := subtypeListing vertices (fun v => v ≠ exit)
  let phi := fixedRootComplementPermutation permutation exit fixed
  let target := numericCycleProfileVertexListing profile
  let psi := numericCycleProfilePermutation profile
  let labels := numericCycleProfileSourceLabels others phi profile same
  let commutes := numeric_cycle_profile_source_labels_commutes others phi profile same
  let marks := invariantPredicateRelabelLabels labels phi psi commutes
  let nextWeight := fun selected remainder => weight (numericRootPoolProfile selected) remainder
  have nextInvariant : ∀ firstSelected secondSelected firstRemainder secondRemainder,
      firstSelected.multiplicity = secondSelected.multiplicity →
      firstRemainder.multiplicity = secondRemainder.multiplicity →
      nextWeight firstSelected firstRemainder = nextWeight secondSelected secondRemainder := by
    intro firstSelected secondSelected firstRemainder secondRemainder sameSelected sameRemainder
    apply invariant _ _ _ _ _ sameRemainder
    exact congrArg (fun multiplicity => addOrbitInventories numericFixedRootProfile.multiplicity multiplicity) sameSelected
  have transported := weighted_sum_relabel_integer (invariantPredicateListing others phi)
    (invariantPredicateListing target psi) marks
    (fun selected => nextWeight (actualMarkedNumericProfile others phi selected) (actualUnmarkedNumericProfile others phi selected))
    (fun selected => nextWeight (actualMarkedNumericProfile target psi selected) (actualUnmarkedNumericProfile target psi selected))
    (by
      intro selected
      have compatible : ∀ v, selected.val v ↔ (marks.forward selected).val (labels.forward v) := by
        intro v
        change selected.val v ↔ selected.val (labels.backward (labels.forward v))
        rw [labels.left_inverse]
      exact nextInvariant _ _ _ _
        (actual_marked_numeric_profile_relabel others target labels phi psi commutes selected (marks.forward selected) compatible)
        (actual_unmarked_numeric_profile_relabel others target labels phi psi commutes selected (marks.forward selected) compatible))
  exact (actual_pointed_support_numeric_profile_sum vertices permutation exit fixed weight invariant).trans
    (transported.trans (numeric_invariant_selection_profile_sum profile nextWeight nextInvariant))

end ReducibleFlow.Formal

