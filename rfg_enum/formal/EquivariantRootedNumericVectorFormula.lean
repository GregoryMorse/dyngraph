module
public import EquivariantRootedSelectionFormula
public import NumericCycleVectorPredicateModels
public import NumericCycleVectorGrouping
public import NumericInvariantVectorSummation
public import EquivariantSourceInventoryRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem actual_marked_numeric_profile_relabel {V W : Type}
    (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W)
    (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (selected : InvariantPredicate first) (next : InvariantPredicate second)
    (compatible : ∀ v, selected.val v ↔ next.val (labels.forward v)) :
    (actualMarkedNumericProfile source first selected).multiplicity =
      (actualMarkedNumericProfile target second next).multiplicity :=
  permutation_orbit_inventory_relabel (subtypeListing source selected.val) (subtypeListing target next.val)
    (restrictedLabelIso labels selected.val next.val compatible)
    (invariantSubsetPermutation first selected) (invariantSubsetPermutation second next)
    (restricted_equivariant_selection_labels_commute labels first second commutes selected next compatible)

theorem actual_unmarked_numeric_profile_relabel {V W : Type}
    (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W)
    (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (selected : InvariantPredicate first) (next : InvariantPredicate second)
    (compatible : ∀ v, selected.val v ↔ next.val (labels.forward v)) :
    (actualUnmarkedNumericProfile source first selected).multiplicity =
      (actualUnmarkedNumericProfile target second next).multiplicity :=
  actual_marked_numeric_profile_relabel source target labels first second commutes
    (complementInvariantPredicate first selected) (complementInvariantPredicate second next)
    (fun v => ⟨fun missing chosen => missing ((compatible v).mpr chosen),
      fun missing chosen => missing ((compatible v).mp chosen)⟩)

theorem numeric_rooted_fixed_profile_term_invariant
    (firstSelected secondSelected firstRemainder secondRemainder : NumericCycleProfile)
    (sameSelected : firstSelected.multiplicity = secondSelected.multiplicity)
    (sameRemainder : firstRemainder.multiplicity = secondRemainder.multiplicity) :
    numericRootedFixedProfileTerm firstSelected firstRemainder =
      numericRootedFixedProfileTerm secondSelected secondRemainder := by
  have samePool : (numericRootPoolProfile firstSelected).multiplicity =
      (numericRootPoolProfile secondSelected).multiplicity :=
    funext (fun length => congrArg (fun n => numericFixedRootProfile.multiplicity length + n)
      (congrFun sameSelected length))
  have numbers : (fun inventory =>
      (numericEquivariantReachableTable (numericRootPoolProfile firstSelected) firstRemainder inventory : Int)) =
      (fun inventory =>
        (numericEquivariantReachableTable (numericRootPoolProfile secondSelected) secondRemainder inventory : Int)) :=
    funext (fun inventory => congrArg (fun n : Nat => (n : Int))
      (numeric_equivariant_reachable_table_profile_invariant (numericRootPoolProfile firstSelected)
        (numericRootPoolProfile secondSelected) firstRemainder secondRemainder samePool sameRemainder inventory))
  unfold numericRootedFixedProfileTerm
  rw [numeric_fixed_header_table_profile_invariant firstSelected secondSelected sameSelected, numbers,
    numeric_inventory_sum_profile_invariant firstRemainder secondRemainder sameRemainder]

/-- Group every invariant vertex selection by its cycle multiplicity vector.
The weight may be any function of the selected and complementary profiles
that is invariant under changes of profile bound and cycle naming. -/
theorem numeric_invariant_selection_profile_sum (profile : NumericCycleProfile)
    (weight : NumericCycleProfile → NumericCycleProfile → Int)
    (invariant : ∀ firstSelected secondSelected firstRemainder secondRemainder,
      firstSelected.multiplicity = secondSelected.multiplicity →
      firstRemainder.multiplicity = secondRemainder.multiplicity →
      weight firstSelected firstRemainder = weight secondSelected secondRemainder) :
    ((invariantPredicateListing (numericCycleProfileVertexListing profile)
      (numericCycleProfilePermutation profile)).elements.map (fun selected =>
        weight (actualMarkedNumericProfile (numericCycleProfileVertexListing profile)
          (numericCycleProfilePermutation profile) selected)
          (actualUnmarkedNumericProfile (numericCycleProfileVertexListing profile)
            (numericCycleProfilePermutation profile) selected))).sum =
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
        numericCycleSelectionBinomial profile selected *
          weight (numericCycleSelectedProfile profile selected) (numericCycleRemainderProfile profile selected))).sum :=
  (numeric_invariant_profile_vector_sum profile weight invariant).trans
    (numeric_cycle_vector_arithmetic_integer_sum profile (fun selected =>
      numericCycleSelectionBinomial profile selected *
        weight (numericCycleSelectedProfile profile selected) (numericCycleRemainderProfile profile selected))).symm

theorem actual_invariant_selection_numeric_profile_sum {V : Type}
    (vertices : FiniteListing V) (permutation : LabelIso V V)
    (weight : NumericCycleProfile → NumericCycleProfile → Int)
    (invariant : ∀ firstSelected secondSelected firstRemainder secondRemainder,
      firstSelected.multiplicity = secondSelected.multiplicity →
      firstRemainder.multiplicity = secondRemainder.multiplicity →
      weight firstSelected firstRemainder = weight secondSelected secondRemainder) :
    ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
      weight (actualMarkedNumericProfile vertices permutation selected)
        (actualUnmarkedNumericProfile vertices permutation selected))).sum =
    ((numericCycleSelectionVectorListing (actualPermutationNumericProfile vertices permutation)).elements.map (fun selected =>
      numericCycleSelectionBinomial (actualPermutationNumericProfile vertices permutation) selected *
        weight (numericCycleSelectedProfile (actualPermutationNumericProfile vertices permutation) selected)
          (numericCycleRemainderProfile (actualPermutationNumericProfile vertices permutation) selected))).sum := by
  let profile := actualPermutationNumericProfile vertices permutation
  let target := numericCycleProfileVertexListing profile
  let phi := numericCycleProfilePermutation profile
  let labels := numericCycleProfileSourceLabels vertices permutation profile rfl
  let commutes := numeric_cycle_profile_source_labels_commutes vertices permutation profile rfl
  let marks := invariantPredicateRelabelLabels labels permutation phi commutes
  have transported := weighted_sum_relabel_integer (invariantPredicateListing vertices permutation)
    (invariantPredicateListing target phi) marks
    (fun selected => weight (actualMarkedNumericProfile vertices permutation selected)
      (actualUnmarkedNumericProfile vertices permutation selected))
    (fun selected => weight (actualMarkedNumericProfile target phi selected) (actualUnmarkedNumericProfile target phi selected))
    (by
      intro selected
      have compatible : ∀ v, selected.val v ↔ (marks.forward selected).val (labels.forward v) := by
        intro v
        change selected.val v ↔ selected.val (labels.backward (labels.forward v))
        rw [labels.left_inverse]
      exact invariant _ _ _ _
        (actual_marked_numeric_profile_relabel vertices target labels permutation phi commutes selected (marks.forward selected) compatible)
        (actual_unmarked_numeric_profile_relabel vertices target labels permutation phi commutes selected (marks.forward selected) compatible))
  exact transported.trans (numeric_invariant_selection_profile_sum profile weight invariant)

noncomputable def numericRootedFixedTable (profile : NumericCycleProfile) : Int :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
    numericCycleSelectionBinomial profile selected *
      numericRootedFixedProfileTerm (numericCycleSelectedProfile profile selected)
        (numericCycleRemainderProfile profile selected))).sum

/-- The displayed fixed-R formula: sum over every cycle subprofile g, with
the exact product of binomial multiplicities, W(g), and the complete
reachable-inventory sum A with pool profile {1} union g. -/
theorem actual_rooted_fixed_numeric_vector_count {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) :
    ((rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedReducible h edges)
      permutation).elements.length : Int) =
        numericRootedFixedTable (actualPermutationNumericProfile (subtypeListing vertices (fun v => v ≠ h))
          (fixedRootComplementPermutation permutation h fixed)) :=
  (actual_rooted_fixed_selection_numeric_sum vertices permutation h fixed).trans
    (actual_invariant_selection_numeric_profile_sum (subtypeListing vertices (fun v => v ≠ h))
      (fixedRootComplementPermutation permutation h fixed) numericRootedFixedProfileTerm
      numeric_rooted_fixed_profile_term_invariant)

end ReducibleFlow.Formal

