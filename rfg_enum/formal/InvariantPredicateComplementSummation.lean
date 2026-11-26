module
public import EquivariantRootedExitSelectionFormula

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def invariantPredicateComplementLabels (permutation : LabelIso V V) :
    LabelIso (InvariantPredicate permutation) (InvariantPredicate permutation) where
  forward := complementInvariantPredicate permutation
  backward := complementInvariantPredicate permutation
  left_inverse := by
    intro selected
    apply Subtype.ext
    funext v
    exact propext Classical.not_not
  right_inverse := by
    intro selected
    apply Subtype.ext
    funext v
    exact propext Classical.not_not

theorem actual_complement_marked_profile {X : Type} (vertices : FiniteListing X)
    (permutation : LabelIso X X) (selected : InvariantPredicate permutation) :
    actualMarkedNumericProfile vertices permutation (complementInvariantPredicate permutation selected) =
      actualUnmarkedNumericProfile vertices permutation selected := rfl

theorem actual_complement_unmarked_profile {X : Type} (vertices : FiniteListing X)
    (permutation : LabelIso X X) (selected : InvariantPredicate permutation) :
    actualUnmarkedNumericProfile vertices permutation (complementInvariantPredicate permutation selected) =
      actualMarkedNumericProfile vertices permutation selected := by
  change actualMarkedNumericProfile vertices permutation
    (complementInvariantPredicate permutation (complementInvariantPredicate permutation selected)) = _
  exact congrArg (actualMarkedNumericProfile vertices permutation)
    ((invariantPredicateComplementLabels permutation).left_inverse selected)

theorem invariant_rooted_exit_complement_weight_sum {X : Type} (vertices : FiniteListing X)
    (permutation : LabelIso X X) (exit : X) :
    ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
      if ¬ selected.val exit then numericRootedExitFixedProfileTerm
        (actualMarkedNumericProfile vertices permutation selected)
        (actualUnmarkedNumericProfile vertices permutation selected) else 0)).sum =
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        if selected.val exit then numericRootedExitFixedProfileTerm
          (actualUnmarkedNumericProfile vertices permutation selected)
          (actualMarkedNumericProfile vertices permutation selected) else 0)).sum := by
  classical
  exact weighted_sum_relabel_integer (invariantPredicateListing vertices permutation)
    (invariantPredicateListing vertices permutation) (invariantPredicateComplementLabels permutation)
    (fun selected => if ¬ selected.val exit then numericRootedExitFixedProfileTerm
      (actualMarkedNumericProfile vertices permutation selected)
      (actualUnmarkedNumericProfile vertices permutation selected) else 0)
    (fun selected => if selected.val exit then numericRootedExitFixedProfileTerm
      (actualUnmarkedNumericProfile vertices permutation selected)
      (actualMarkedNumericProfile vertices permutation selected) else 0) (by
      intro selected
      by_cases outside : ¬ selected.val exit
      · rw [if_pos outside, if_pos (show ((invariantPredicateComplementLabels permutation).forward selected).val exit from outside)]
        exact (congr (congrArg numericRootedExitFixedProfileTerm
          (actual_complement_unmarked_profile vertices permutation selected))
          (actual_complement_marked_profile vertices permutation selected)).symm
      · rw [if_neg outside, if_neg (show ¬ ((invariantPredicateComplementLabels permutation).forward selected).val exit from outside)])

end ReducibleFlow.Formal

