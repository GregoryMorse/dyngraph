module
public import GgfInvariantGraphCuts
public import UnrestrictedGraphCycleArithmetic
public import ExpandedMassHistograms

@[expose] public section

/-! The whole actual fixed-cut product count. The cross factor counts
one directed matrix, and every finite internal graph is retained. -/
namespace ReducibleFlow.Formal

universe u w z t
variable {V : Type u} {W : Type w} {I : Type z} {J : Type t}

theorem ggf_cross_cycle_kernel_word (left : FiniteListing I) (right : FiniteListing J)
    (leftSizes : I → Nat) (rightSizes : J → Nat) :
    CycleEdgeKernel left right leftSizes rightSizes =
      unrestrictedCycleCross (left.elements.map leftSizes) (right.elements.map rightSizes) := by
  unfold CycleEdgeKernel
  change ((left.elements.flatMap (fun a => right.elements.map (fun b => (a, b)))).map
    (fun pair => Nat.gcd (leftSizes pair.fst) (rightSizes pair.snd))).sum = _
  rw [flat_map_weight_sum_nat]
  simp only [List.map_map, unrestrictedCycleCross, Function.comp_def]

theorem ggf_cross_fixed_matrix_count (left : FiniteListing V) (right : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W)
    (leftCycles : FiniteListing I) (rightCycles : FiniteListing J)
    (leftSizes : I → Nat) (leftPositive : ∀ i, 0 < leftSizes i)
    (rightSizes : J → Nat) (rightPositive : ∀ i, 0 < rightSizes i)
    (leftAtlas : PermutationCycleAtlas first leftSizes leftPositive)
    (rightAtlas : PermutationCycleAtlas second rightSizes rightPositive) :
    (invariantBipartiteEdgeListing left right first second).elements.length =
      2 ^ unrestrictedCycleCross (leftCycles.elements.map leftSizes) (rightCycles.elements.map rightSizes) := by
  have kernel := invariant_bipartite_edge_cycle_kernel left right first second
    leftCycles rightCycles leftSizes leftPositive rightSizes rightPositive leftAtlas rightAtlas
  rw [cardinality_from_listing _ (invariantBipartiteEdgeListing left right first second),
    ggf_cross_cycle_kernel_word] at kernel
  exact kernel

noncomputable def ggfInvariantCutDataListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) leftFamily rightFamily :
    FiniteListing (GgfInvariantCutData permutation selected leftFamily rightFamily) :=
  productListing
    (rootedGraphInvariantListing (subtypeListing vertices selected.val) leftFamily
      (invariantSubsetPermutation permutation selected))
    (productListing
      (rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v)) rightFamily
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))
      (invariantBipartiteEdgeListing (subtypeListing vertices selected.val)
        (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation selected)
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))))

theorem ggf_invariant_cut_whole_product (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) leftFamily rightFamily :
    (rootedGraphInvariantListing vertices (GgfCutFamily selected.val leftFamily rightFamily) permutation).elements.length =
      (rootedGraphInvariantListing (subtypeListing vertices selected.val) leftFamily
        (invariantSubsetPermutation permutation selected)).elements.length *
      ((rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v)) rightFamily
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.length *
      (invariantBipartiteEdgeListing (subtypeListing vertices selected.val)
        (subtypeListing vertices (fun v => ¬ selected.val v))
        (invariantSubsetPermutation permutation selected)
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.length) := by
  have transported := bijection_listing_length
    (rootedGraphInvariantListing vertices (GgfCutFamily selected.val leftFamily rightFamily) permutation)
    (ggfInvariantCutDataListing vertices permutation selected leftFamily rightFamily)
    ggfInvariantCutSplit ggfInvariantCutJoin ggf_invariant_cut_join_split ggf_invariant_cut_split_join
  exact transported.trans (by
    change (listProduct _ (listProduct _ _)).length = _
    rw [listProduct_length, listProduct_length]
    rfl)

theorem ggf_invariant_cut_native_cross_factor (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) leftFamily rightFamily
    (leftCycles : FiniteListing I) (rightCycles : FiniteListing J)
    (leftSizes : I → Nat) (leftPositive : ∀ i, 0 < leftSizes i)
    (rightSizes : J → Nat) (rightPositive : ∀ i, 0 < rightSizes i)
    (leftAtlas : PermutationCycleAtlas (invariantSubsetPermutation permutation selected) leftSizes leftPositive)
    (rightAtlas : PermutationCycleAtlas
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) rightSizes rightPositive) :
    (rootedGraphInvariantListing vertices (GgfCutFamily selected.val leftFamily rightFamily) permutation).elements.length =
      (rootedGraphInvariantListing (subtypeListing vertices selected.val) leftFamily
        (invariantSubsetPermutation permutation selected)).elements.length *
      (rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v)) rightFamily
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.length *
      2 ^ unrestrictedCycleCross (leftCycles.elements.map leftSizes) (rightCycles.elements.map rightSizes) := by
  rw [ggf_invariant_cut_whole_product]
  have cross := ggf_cross_fixed_matrix_count (subtypeListing vertices selected.val)
    (subtypeListing vertices (fun v => ¬ selected.val v))
    (invariantSubsetPermutation permutation selected)
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
    leftCycles rightCycles leftSizes leftPositive rightSizes rightPositive leftAtlas rightAtlas
  exact (congrArg (fun count =>
    (rootedGraphInvariantListing (subtypeListing vertices selected.val) leftFamily
      (invariantSubsetPermutation permutation selected)).elements.length *
    ((rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v)) rightFamily
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))).elements.length * count))
    cross).trans (Nat.mul_assoc _ _ _).symm

end ReducibleFlow.Formal

