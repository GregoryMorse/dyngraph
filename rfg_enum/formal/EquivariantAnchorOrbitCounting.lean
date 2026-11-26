module
public import EquivariantAnchorOrbitSplitting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def anchoredInvariantSelectionListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) : FiniteListing (AnchoredInvariantSelection permutation anchor) :=
  subtypeListing (invariantPredicateListing vertices permutation) (fun selected => selected.val anchor)

noncomputable def selectedSingleBlockOrbitListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) (selected : AnchoredInvariantSelection permutation anchor) :
    FiniteListing (SelectedSingleBlockOrbit permutation anchor selected) :=
  subtypeListing (equivariantSetPartitionListing (subtypeListing vertices selected.val.val)
    (invariantSubsetPermutation permutation selected.val)) _

noncomputable def equivariantAnchorOrbitSplitListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) : FiniteListing (EquivariantAnchorOrbitSplit permutation anchor) :=
  sigmaListing (anchoredInvariantSelectionListing vertices permutation anchor)
    (fun selected => productListing (selectedSingleBlockOrbitListing vertices permutation anchor selected)
      (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))))

theorem equivariant_partition_anchor_orbit_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) :
    finiteCardinality ⟨equivariantSetPartitionListing vertices permutation⟩ =
      ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map (fun selected =>
        finiteCardinality ⟨selectedSingleBlockOrbitListing vertices permutation anchor selected⟩ *
          finiteCardinality ⟨equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val.val v))
            (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))⟩)).sum := by
  let labels := equivariantAnchorOrbitSplitLabels permutation anchor
  have split := cardinality_bijection ⟨equivariantSetPartitionListing vertices permutation⟩
    ⟨equivariantAnchorOrbitSplitListing vertices permutation anchor⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have grouped := cardinality_sigma (anchoredInvariantSelectionListing vertices permutation anchor)
    (fun selected => ⟨productListing (selectedSingleBlockOrbitListing vertices permutation anchor selected)
      (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)))⟩)
    ⟨equivariantAnchorOrbitSplitListing vertices permutation anchor⟩
  refine split.trans (grouped.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact cardinality_product _ _ _

/-- The same canonical split preserves arbitrary signed weights, so it
can be used to group a particular orbit-inventory coefficient. -/
theorem equivariant_partition_anchor_orbit_weighted_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) (weight : EquivariantSetPartition permutation → Int) :
    ((equivariantSetPartitionListing vertices permutation).elements.map weight).sum =
      ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map (fun selected =>
        ((productListing (selectedSingleBlockOrbitListing vertices permutation anchor selected)
          (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val.val v))
            (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)))).elements.map
          (fun parts => weight (joinEquivariantAnchorOrbitSplit permutation anchor ⟨selected, parts⟩))).sum)).sum := by
  let labels := equivariantAnchorOrbitSplitLabels permutation anchor
  have split := weighted_sum_relabel_integer (equivariantSetPartitionListing vertices permutation)
    (equivariantAnchorOrbitSplitListing vertices permutation anchor) labels weight
    (fun data => weight (joinEquivariantAnchorOrbitSplit permutation anchor data))
    (fun partition => congrArg weight (join_split_equivariant_anchor_orbit permutation anchor partition).symm)
  exact split.trans (weighted_sigma_sum_integer (anchoredInvariantSelectionListing vertices permutation anchor)
    (fun selected => productListing (selectedSingleBlockOrbitListing vertices permutation anchor selected)
      (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))))
    (fun data => weight (joinEquivariantAnchorOrbitSplit permutation anchor data)))

end ReducibleFlow.Formal

