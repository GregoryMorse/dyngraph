module
public import PointedDiscreteNativeCounts

@[expose] public section

/-! WHOLE actual graphs with every fixed reachable entry, all loop
conventions. Complete root/subset/fixed-mark reindexing gives the actual
pointed-discrete × unrestricted-complement × free-cross signed sum. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev PointedRootReachFixedGraph (permutation : LabelIso V V) (loops : Bool) :=
  (root : PermutationFixedPoint permutation) × GeneralRootReachFixedGraph permutation loops root.val

noncomputable def pointedRootReachFixedGraphListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) : FiniteListing (PointedRootReachFixedGraph permutation loops) :=
  sigmaListing (permutationFixedPointListing vertices permutation)
    (fun root => generalRootReachFixedGraphListing vertices permutation loops root.val)

noncomputable def pointedRootReachSubsetWeight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (selected : InvariantPredicate permutation) : Int :=
  markedSourceDiscreteSignedCount (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected) loops *
    ((rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v)) (sccSourceLoopFamily loops)
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.length : Int) *
    ((invariantBipartiteEdgeListing (subtypeListing vertices selected.val) (subtypeListing vertices (fun v => ¬ selected.val v))
      (invariantSubsetPermutation permutation selected)
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.length : Int)

theorem pointed_root_reach_whole_fixed_root_count (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    (finiteCardinality ⟨pointedRootReachFixedGraphListing vertices permutation loops⟩ : Int) =
      ((permutationFixedPointListing vertices permutation).elements.map (fun root =>
        (finiteCardinality ⟨generalRootReachFixedGraphListing vertices permutation loops root.val⟩ : Int))).sum := by
  rw [cardinality_sigma (permutationFixedPointListing vertices permutation)
    (fun root => ⟨generalRootReachFixedGraphListing vertices permutation loops root.val⟩)]
  exact (sum_map_nat_cast _ _).symm

theorem pointed_root_reach_whole_root_subset_count (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    (finiteCardinality ⟨pointedRootReachFixedGraphListing vertices permutation loops⟩ : Int) =
      ((fixedRootInvariantSelectionListing vertices permutation).elements.map (fun data =>
        pointedRootReachSubsetWeight vertices permutation loops data.snd.val)).sum := by
  rw [pointed_root_reach_whole_fixed_root_count, fixedRootInvariantSelectionListing, weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro root _
  exact marked_source_whole_root_graph_subset_product vertices permutation loops root.val root.property

theorem pointed_root_reach_whole_selected_fixed_mark_reindex (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    ((fixedRootInvariantSelectionListing vertices permutation).elements.map (fun data =>
      pointedRootReachSubsetWeight vertices permutation loops data.snd.val)).sum =
      ((selectedInvariantFixedPointListing vertices permutation).elements.map (fun data =>
        pointedRootReachSubsetWeight vertices permutation loops data.fst)).sum :=
  weighted_sum_relabel_integer _ _ (fixedRootInvariantSelectionLabels permutation) _ _ (fun _ => rfl)

theorem pointed_root_reach_whole_signed_subset_product (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    (finiteCardinality ⟨pointedRootReachFixedGraphListing vertices permutation loops⟩ : Int) =
      ((invariantPredicateListing vertices permutation).elements.map (fun selected : InvariantPredicate permutation =>
        pointedSccDiscreteSignedCount (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected) loops *
        ((rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v)) (sccSourceLoopFamily loops)
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.length : Int) *
        ((invariantBipartiteEdgeListing (subtypeListing vertices selected.val) (subtypeListing vertices (fun v => ¬ selected.val v))
          (invariantSubsetPermutation permutation selected)
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.length : Int))).sum := by
  rw [pointed_root_reach_whole_root_subset_count, pointed_root_reach_whole_selected_fixed_mark_reindex,
    selectedInvariantFixedPointListing, weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have sum := pointed_discrete_whole_fixed_root_sum (subtypeListing vertices selected.val)
    (invariantSubsetPermutation permutation selected) loops
  unfold pointedRootReachSubsetWeight
  dsimp only
  rw [sum_map_mul_right_integer, sum_map_mul_right_integer, ← sum]

end ReducibleFlow.Formal

