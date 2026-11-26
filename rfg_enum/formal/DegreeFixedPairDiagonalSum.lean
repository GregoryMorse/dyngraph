module
public import DegreeEndpointFrameProfileContent

@[expose] public section

/-! ALL fixed physical pairs split losslessly into one coincident root
and two DISTINCT ordered roots. Exact full sums retain 0/1-root cases. -/
namespace ReducibleFlow.Formal

variable {V : Type}

noncomputable def degreeFixedPairDiagonalSplit (permutation : LabelIso V V)
    (pair : DegreePermutationFixedPair permutation) :
    Sum (PermutationFixedPoint permutation) (DistinctPermutationFixedPair permutation) := by
  classical
  exact if same : pair.val.snd = pair.val.fst then .inl ⟨pair.val.fst, pair.property.1⟩
    else .inr ⟨⟨pair.val.fst, pair.property.1⟩, ⟨⟨pair.val.snd, pair.property.2⟩, fun equal =>
      same (congrArg Subtype.val equal)⟩⟩

def degreeFixedPairDiagonalMerge (permutation : LabelIso V V) :
    Sum (PermutationFixedPoint permutation) (DistinctPermutationFixedPair permutation) → DegreePermutationFixedPair permutation
  | .inl root => ⟨(root.val, root.val), root.property, root.property⟩
  | .inr pair => ⟨(pair.fst.val, pair.snd.val.val), pair.fst.property, pair.snd.val.property⟩

theorem degree_fixed_pair_diagonal_merge_split (permutation : LabelIso V V)
    (pair : DegreePermutationFixedPair permutation) :
    degreeFixedPairDiagonalMerge permutation (degreeFixedPairDiagonalSplit permutation pair) = pair := by
  classical
  unfold degreeFixedPairDiagonalSplit
  split
  · apply Subtype.ext
    change (pair.val.fst, pair.val.fst) = (pair.val.fst, pair.val.snd)
    exact congrArg (fun vertex => (pair.val.fst, vertex)) (by assumption : pair.val.snd = pair.val.fst).symm
  · apply Subtype.ext
    rfl

theorem degree_fixed_pair_diagonal_split_merge (permutation : LabelIso V V)
    (data : Sum (PermutationFixedPoint permutation) (DistinctPermutationFixedPair permutation)) :
    degreeFixedPairDiagonalSplit permutation (degreeFixedPairDiagonalMerge permutation data) = data := by
  classical
  cases data with
  | inl root => exact Eq.trans (dite_eq_left rfl) rfl
  | inr pair =>
    have different : pair.snd.val.val ≠ pair.fst.val := fun same => pair.snd.property (Subtype.ext same)
    exact Eq.trans (dite_eq_right different) rfl

noncomputable def degreeFixedPairDiagonalLabels (permutation : LabelIso V V) :
    LabelIso (DegreePermutationFixedPair permutation)
      (Sum (PermutationFixedPoint permutation) (DistinctPermutationFixedPair permutation)) where
  forward := degreeFixedPairDiagonalSplit permutation
  backward := degreeFixedPairDiagonalMerge permutation
  left_inverse := degree_fixed_pair_diagonal_merge_split permutation
  right_inverse := degree_fixed_pair_diagonal_split_merge permutation

theorem degree_fixed_pair_entire_one_two_weight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (one two : Int) :
    ((degreePermutationFixedPairListing vertices permutation).elements.map (fun pair =>
      @ite Int (pair.val.snd = pair.val.fst) (Classical.propDecidable _) one two)).sum =
      one * (PermutationOrbitInventory vertices permutation 1 : Int) +
        two * (PermutationOrbitInventory vertices permutation 1 * (PermutationOrbitInventory vertices permutation 1 - 1) : Nat) := by
  classical
  let weight : Sum (PermutationFixedPoint permutation) (DistinctPermutationFixedPair permutation) → Int :=
    Sum.elim (fun _ => one) (fun _ => two)
  have moved := weighted_sum_relabel_integer (degreePermutationFixedPairListing vertices permutation)
    (sumListing (permutationFixedPointListing vertices permutation) (distinctPermutationFixedPairListing vertices permutation))
    (degreeFixedPairDiagonalLabels permutation) (fun pair => if pair.val.snd = pair.val.fst then one else two) weight (by
      intro pair
      change (if pair.val.snd = pair.val.fst then one else two) = weight (degreeFixedPairDiagonalSplit permutation pair)
      unfold degreeFixedPairDiagonalSplit
      by_cases same : pair.val.snd = pair.val.fst
      · rw [dite_eq_left same, ite_eq_left same]
        rfl
      · rw [dite_eq_right same, ite_eq_right same]
        rfl)
  refine moved.trans ?_
  simp only [sumListing, List.map_append, List.sum_append, List.map_map]
  change ((permutationFixedPointListing vertices permutation).elements.map (fun _ => one)).sum +
    ((distinctPermutationFixedPairListing vertices permutation).elements.map (fun _ => two)).sum = _
  rw [finite_listing_constant_integer, finite_listing_constant_integer,
    cardinality_from_listing, permutation_fixed_point_inventory,
    distinct_permutation_fixed_pair_whole_count]

end ReducibleFlow.Formal

