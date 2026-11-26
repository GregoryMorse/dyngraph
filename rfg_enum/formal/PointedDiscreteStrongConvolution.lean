module
public import FixedRootStrongSignedCounts
public import FixedMarkedSinkCounting

@[expose] public section

/-! WHOLE actual SCC-discrete graphs with a fixed marked vertex, signed
by OTHER SCC orbits. Both root/subset/selected-fixed-point inverses give
complete ordinary Strong-pointed × signed-discrete subset convolution. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev PointedSccDiscreteFixedGraph (permutation : LabelIso V V) (loops : Bool) :=
  StrongSetFixedGraph permutation loops × PermutationFixedPoint permutation

noncomputable def pointedSccDiscreteFixedGraphListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) : FiniteListing (PointedSccDiscreteFixedGraph permutation loops) :=
  productListing (rootedGraphInvariantListing vertices (sccSourceDiscreteFamily loops) permutation)
    (permutationFixedPointListing vertices permutation)

noncomputable def pointedSccDiscreteSignedCount (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) : Int :=
  ((pointedSccDiscreteFixedGraphListing vertices permutation loops).elements.map (fun graph =>
    AlternatingSign (sccSourceGraphOrbitCount vertices permutation graph.fst.val.val graph.fst.property - 1))).sum

abbrev FixedRootInvariantSelection (permutation : LabelIso V V) :=
  (root : PermutationFixedPoint permutation) × AnchoredInvariantSelection permutation root.val

abbrev SelectedInvariantFixedPoint (permutation : LabelIso V V) :=
  (selected : InvariantPredicate permutation) × PermutationFixedPoint (invariantSubsetPermutation permutation selected)

def fixedRootInvariantSelectionLabels (permutation : LabelIso V V) :
    LabelIso (FixedRootInvariantSelection permutation) (SelectedInvariantFixedPoint permutation) where
  forward data := ⟨data.snd.val, ⟨⟨data.fst.val, data.snd.property⟩, Subtype.ext data.fst.property⟩⟩
  backward data := ⟨⟨data.snd.val.val, congrArg Subtype.val data.snd.property⟩,
    ⟨data.fst, data.snd.val.property⟩⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

noncomputable def fixedRootInvariantSelectionListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (FixedRootInvariantSelection permutation) :=
  sigmaListing (permutationFixedPointListing vertices permutation)
    (fun root => anchoredInvariantSelectionListing vertices permutation root.val)

noncomputable def selectedInvariantFixedPointListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (SelectedInvariantFixedPoint permutation) :=
  sigmaListing (invariantPredicateListing vertices permutation) (fun selected =>
    permutationFixedPointListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))

noncomputable def pointedStrongDiscreteSubsetWeight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (selected : InvariantPredicate permutation) : Int :=
  (finiteCardinality ⟨strongSetInvariantAtomListing (subtypeListing vertices selected.val)
    (invariantSubsetPermutation permutation selected) loops⟩ : Int) *
    sccSourceDiscreteSignedCount (subtypeListing vertices (fun v => ¬ selected.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) loops

theorem pointed_discrete_whole_fixed_root_sum (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    pointedSccDiscreteSignedCount vertices permutation loops =
      ((permutationFixedPointListing vertices permutation).elements.map (fun _root =>
        markedSourceDiscreteSignedCount vertices permutation loops)).sum := by
  unfold pointedSccDiscreteSignedCount pointedSccDiscreteFixedGraphListing
  rw [weighted_product_sum_integer]
  unfold markedSourceDiscreteSignedCount
  exact sum_map_exchange_integer _ _ _

theorem pointed_discrete_whole_signed_inverse_factor (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    pointedSccDiscreteSignedCount vertices permutation loops =
      -(sccSourceDiscreteSignedCount vertices permutation loops) * (PermutationOrbitInventory vertices permutation 1 : Int) := by
  rw [pointed_discrete_whole_fixed_root_sum]
  have terms := congrArg List.sum (List.map_congr_left (l := (permutationFixedPointListing vertices permutation).elements)
    (fun root _ => marked_source_discrete_actual_negative_count vertices permutation root.val loops))
  refine terms.trans ?_
  rw [finite_listing_constant_integer, cardinality_from_listing _ (permutationFixedPointListing vertices permutation),
    permutation_fixed_point_inventory]

theorem pointed_discrete_whole_root_selection_sum (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    pointedSccDiscreteSignedCount vertices permutation loops =
      ((fixedRootInvariantSelectionListing vertices permutation).elements.map (fun data =>
        pointedStrongDiscreteSubsetWeight vertices permutation loops data.snd.val)).sum := by
  rw [pointed_discrete_whole_fixed_root_sum, fixedRootInvariantSelectionListing, weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro root _
  exact fixed_root_marked_discrete_whole_strong_convolution vertices permutation root.val root.property loops

theorem pointed_discrete_whole_selected_fixed_root_reindex (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    ((fixedRootInvariantSelectionListing vertices permutation).elements.map (fun data =>
      pointedStrongDiscreteSubsetWeight vertices permutation loops data.snd.val)).sum =
      ((selectedInvariantFixedPointListing vertices permutation).elements.map (fun data =>
        pointedStrongDiscreteSubsetWeight vertices permutation loops data.fst)).sum :=
  weighted_sum_relabel_integer _ _ (fixedRootInvariantSelectionLabels permutation) _ _ (fun _ => rfl)

theorem pointed_discrete_whole_strong_subset_convolution (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    pointedSccDiscreteSignedCount vertices permutation loops =
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        (finiteCardinality ⟨pointedStrongFixedGraphListing (subtypeListing vertices selected.val)
          (invariantSubsetPermutation permutation selected) loops⟩ : Int) *
        sccSourceDiscreteSignedCount (subtypeListing vertices (fun v => ¬ selected.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) loops)).sum := by
  rw [pointed_discrete_whole_root_selection_sum, pointed_discrete_whole_selected_fixed_root_reindex,
    selectedInvariantFixedPointListing, weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have row := finite_listing_constant_integer
    (permutationFixedPointListing (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected))
    (pointedStrongDiscreteSubsetWeight vertices permutation loops selected)
  refine row.trans ?_
  unfold pointedStrongDiscreteSubsetWeight
  rw [pointed_strong_fixed_graph_whole_count (subtypeListing vertices selected.val)
    (invariantSubsetPermutation permutation selected) loops, Int.natCast_mul,
    cardinality_from_listing _ (permutationFixedPointListing (subtypeListing vertices selected.val)
      (invariantSubsetPermutation permutation selected)), permutation_fixed_point_inventory]
  simp only [Int.mul_comm, Int.mul_left_comm]

end ReducibleFlow.Formal

