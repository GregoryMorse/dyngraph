module
public import CycleAtlasInvariantSelections

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

noncomputable def anchoredCycleSelectionListing (cycles : FiniteListing I) (anchor : I) :
    FiniteListing {selected : I → Prop // selected anchor} :=
  subtypeListing (predicateListing cycles.elements cycles.complete) _

theorem cycle_atlas_anchored_selection_count (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (anchor : V) :
    finiteCardinality ⟨anchoredInvariantSelectionListing vertices permutation anchor⟩ =
      finiteCardinality ⟨anchoredCycleSelectionListing cycles (atlas.labels.forward anchor).fst⟩ := by
  let labels := cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem cycle_atlas_anchored_selection_weighted_sum (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (anchor : V)
    (weight : AnchoredInvariantSelection permutation anchor → Int) :
    ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map weight).sum =
      ((anchoredCycleSelectionListing cycles (atlas.labels.forward anchor).fst).elements.map
        (fun selected => weight ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).backward selected))).sum := by
  let labels := cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor
  exact weighted_sum_relabel_integer (anchoredInvariantSelectionListing vertices permutation anchor)
    (anchoredCycleSelectionListing cycles (atlas.labels.forward anchor).fst) labels weight
    (fun selected => weight (labels.backward selected))
    (fun selected => congrArg weight (labels.left_inverse selected).symm)

theorem cycle_atlas_anchor_block_period_divides (permutation : LabelIso V V) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (partition : EquivariantSetPartition permutation) (anchor : V) (period : Nat)
    (exactReturn : ExactPermutationPeriod (equivariantPartitionBlockPermutation partition)
      (Quotient.mk partition.val anchor) period) : period ∣ sizes (atlas.labels.forward anchor).fst :=
  partition_block_period_divides_anchor_return partition anchor period _ exactReturn
    (cycle_atlas_exact_period atlas anchor).2.1

theorem cycle_atlas_occupied_block_period_divides (permutation : LabelIso V V) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (partition : EquivariantSetPartition permutation) (anchor : V) (period : Nat)
    (exactReturn : ExactPermutationPeriod (equivariantPartitionBlockPermutation partition)
      (Quotient.mk partition.val anchor) period) (i : I)
    (occupied : (cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward
      (partitionAnchorInvariantPredicate partition anchor) i) : period ∣ sizes i := by
  have returns := (cycle_atlas_exact_period atlas (atlas.labels.backward (cyclicAtlasOrigin sizes positive i))).2.1
  rw [atlas.labels.right_inverse] at returns
  exact partition_block_period_divides_occupied_return partition anchor
    (atlas.labels.backward (cyclicAtlasOrigin sizes positive i)) period (sizes i) exactReturn occupied returns

end ReducibleFlow.Formal

