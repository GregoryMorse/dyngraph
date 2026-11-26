module
public import NumericMarkedProfileRealization
public import MarkedReachableAssemblyNumbers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A B X : Type u} {C D : Type w}

theorem numeric_marked_sum_labels_commutes (first : LabelIso A A) (second : LabelIso B B)
    (firstTarget : LabelIso C C) (secondTarget : LabelIso D D) (left : LabelIso A C) (right : LabelIso B D)
    (leftCommutes : ∀ a, left.forward (first.forward a) = firstTarget.forward (left.forward a))
    (rightCommutes : ∀ b, right.forward (second.forward b) = secondTarget.forward (right.forward b)) (vertex : Sum A B) :
    (coloredSumLabelIso left right).forward ((first.sum second).forward vertex) =
      (firstTarget.sum secondTarget).forward ((coloredSumLabelIso left right).forward vertex) := by
  cases vertex with
  | inl vertex => exact congrArg Sum.inl (leftCommutes vertex)
  | inr vertex => exact congrArg Sum.inr (rightCommutes vertex)

noncomputable def actualUnmarkedNumericProfile (vertices : FiniteListing X) (permutation : LabelIso X X)
    (marked : InvariantPredicate permutation) : NumericCycleProfile :=
  actualPermutationNumericProfile (subtypeListing vertices (fun v => ¬ marked.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation marked))

noncomputable def actualMarkedNumericProfile (vertices : FiniteListing X) (permutation : LabelIso X X)
    (marked : InvariantPredicate permutation) : NumericCycleProfile :=
  actualPermutationNumericProfile (subtypeListing vertices marked.val) (invariantSubsetPermutation permutation marked)

/-- The actual invariant mark split is transported separately on both colors.
Neither its numeric profile nor the mark compatibility is assumed by a model. -/
noncomputable def numericMarkedProfileSourceLabels (vertices : FiniteListing X) (permutation : LabelIso X X)
    (marked : InvariantPredicate permutation) (unmarkedProfile markedProfile : NumericCycleProfile)
    (sameUnmarked : PermutationOrbitInventory (subtypeListing vertices (fun v => ¬ marked.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation marked)) = unmarkedProfile.multiplicity)
    (sameMarked : PermutationOrbitInventory (subtypeListing vertices marked.val)
      (invariantSubsetPermutation permutation marked) = markedProfile.multiplicity) :
    LabelIso X (NumericMarkedProfileVertex unmarkedProfile markedProfile) :=
  (predicateLabelIso marked.val).trans
    (coloredSumLabelIso
      (numericCycleProfileSourceLabels (subtypeListing vertices marked.val) (invariantSubsetPermutation permutation marked)
        markedProfile sameMarked)
      (numericCycleProfileSourceLabels (subtypeListing vertices (fun v => ¬ marked.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation marked)) unmarkedProfile sameUnmarked))

theorem numeric_marked_profile_source_labels_commutes (vertices : FiniteListing X) (permutation : LabelIso X X)
    (marked : InvariantPredicate permutation) (unmarkedProfile markedProfile : NumericCycleProfile)
    (sameUnmarked : PermutationOrbitInventory (subtypeListing vertices (fun v => ¬ marked.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation marked)) = unmarkedProfile.multiplicity)
    (sameMarked : PermutationOrbitInventory (subtypeListing vertices marked.val)
      (invariantSubsetPermutation permutation marked) = markedProfile.multiplicity) (vertex : X) :
    (numericMarkedProfileSourceLabels vertices permutation marked unmarkedProfile markedProfile sameUnmarked sameMarked).forward
        (permutation.forward vertex) =
      (numericMarkedProfilePermutation unmarkedProfile markedProfile).forward
        ((numericMarkedProfileSourceLabels vertices permutation marked unmarkedProfile markedProfile sameUnmarked sameMarked).forward vertex) := by
  let left := numericCycleProfileSourceLabels (subtypeListing vertices marked.val) (invariantSubsetPermutation permutation marked)
    markedProfile sameMarked
  let right := numericCycleProfileSourceLabels (subtypeListing vertices (fun v => ¬ marked.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation marked)) unmarkedProfile sameUnmarked
  exact (congrArg (coloredSumLabelIso left right).forward (invariant_subset_split_commutes permutation marked vertex)).trans
    (numeric_marked_sum_labels_commutes (invariantSubsetPermutation permutation marked)
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation marked))
      (numericCycleProfilePermutation markedProfile) (numericCycleProfilePermutation unmarkedProfile) left right
      (numeric_cycle_profile_source_labels_commutes (subtypeListing vertices marked.val) (invariantSubsetPermutation permutation marked)
        markedProfile sameMarked)
      (numeric_cycle_profile_source_labels_commutes (subtypeListing vertices (fun v => ¬ marked.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation marked)) unmarkedProfile sameUnmarked)
      ((predicateLabelIso marked.val).forward vertex))

theorem numeric_marked_profile_source_labels_marks (vertices : FiniteListing X) (permutation : LabelIso X X)
    (marked : InvariantPredicate permutation) (unmarkedProfile markedProfile : NumericCycleProfile)
    (sameUnmarked : PermutationOrbitInventory (subtypeListing vertices (fun v => ¬ marked.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation marked)) = unmarkedProfile.multiplicity)
    (sameMarked : PermutationOrbitInventory (subtypeListing vertices marked.val)
      (invariantSubsetPermutation permutation marked) = markedProfile.multiplicity) (vertex : X) :
    (numericMarkedProfileMarks unmarkedProfile markedProfile).val
      ((numericMarkedProfileSourceLabels vertices permutation marked unmarkedProfile markedProfile sameUnmarked sameMarked).forward vertex) ↔
        marked.val vertex := by
  classical
  change (numericMarkedProfileMarks unmarkedProfile markedProfile).val
    ((coloredSumLabelIso
      (numericCycleProfileSourceLabels (subtypeListing vertices marked.val) (invariantSubsetPermutation permutation marked)
        markedProfile sameMarked)
      (numericCycleProfileSourceLabels (subtypeListing vertices (fun v => ¬ marked.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation marked)) unmarkedProfile sameUnmarked)).forward
      (predicateSplit marked.val vertex)) ↔ marked.val vertex
  by_cases selected : marked.val vertex
  · unfold predicateSplit
    rw [dif_pos selected]
    exact ⟨fun _ => selected, fun _ => True.intro⟩
  · unfold predicateSplit
    rw [dif_neg selected]
    exact ⟨False.elim, fun h => selected h⟩

theorem actual_marked_pair_numeric_weight (vertices : FiniteListing X) (permutation : LabelIso X X)
    (marked : InvariantPredicate permutation) :
    numericCycleProfileWeight (actualUnmarkedNumericProfile vertices permutation marked) +
      numericCycleProfileWeight (actualMarkedNumericProfile vertices permutation marked) = vertices.elements.length := by
  let unmarkedProfile := actualUnmarkedNumericProfile vertices permutation marked
  let markedProfile := actualMarkedNumericProfile vertices permutation marked
  let labels := numericMarkedProfileSourceLabels vertices permutation marked unmarkedProfile markedProfile rfl rfl
  have size := bijection_listing_length vertices (numericMarkedProfileVertexListing unmarkedProfile markedProfile)
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact (size.trans (numeric_marked_profile_vertex_weight unmarkedProfile markedProfile)).symm

end ReducibleFlow.Formal

