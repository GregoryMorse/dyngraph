module
public import CycleAtlasSelectionCounting
public import RootAnchorSubsetGrouping
public import SubsetFiberMultiplicities

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {I : Type u} {C : Type w} {V : Type z}

noncomputable def remainingCycleListing (cycles : FiniteListing I) (anchor : I) :
    FiniteListing (RootComplement anchor) := subtypeListing cycles (fun i => i ≠ anchor)

noncomputable def AnchoredCycleHistogram (cycles : FiniteListing I) (anchor : I) (tag : I → C)
    (selected : {selected : I → Prop // selected anchor}) :
    FiberSelectionVector (remainingCycleListing cycles anchor) (fun i => tag i.val) :=
  fiberSelectionVector (remainingCycleListing cycles anchor) (fun i => tag i.val) (rootAnchorRestriction selected)

/-- An anchored cycle is removed once before repeated-length choices are
grouped. The coefficient is the product of the remaining fiber binomials. -/
theorem anchored_cycle_histogram_integer_sum (cycles : FiniteListing I) (classes : FiniteListing C)
    (anchor : I) (tag : I → C)
    (value : FiberSelectionVector (remainingCycleListing cycles anchor) (fun i => tag i.val) → Int) :
    ((anchoredCycleSelectionListing cycles anchor).elements.map (fun selected =>
      value (AnchoredCycleHistogram cycles anchor tag selected))).sum =
      ((fiberSelectionVectorListing (remainingCycleListing cycles anchor) classes (fun i => tag i.val)).elements.map
        (fun counts => (classes.elements.map (fun c =>
          (Binomial (tagFiberListing (remainingCycleListing cycles anchor) (fun i => tag i.val) c).elements.length
            (counts c).val : Int))).prod * value counts)).sum := by
  let remaining := remainingCycleListing cycles anchor
  have transported := weighted_sum_relabel_integer (anchoredCycleSelectionListing cycles anchor)
    (predicateListing remaining.elements remaining.complete) (rootAnchorSubsetLabels anchor)
    (fun selected => value (AnchoredCycleHistogram cycles anchor tag selected))
    (fun selected => value (fiberSelectionVector remaining (fun i => tag i.val) selected)) (fun _ => rfl)
  exact transported.trans (subset_fiber_binomial_grouping remaining classes (fun i => tag i.val) value)

theorem cycle_atlas_anchored_histogram_integer_sum (vertices : FiniteListing V) (cycles : FiniteListing I)
    (classes : FiniteListing C) (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (anchor : V) (tag : I → C)
    (value : FiberSelectionVector (remainingCycleListing cycles (atlas.labels.forward anchor).fst)
      (fun i => tag i.val) → Int) :
    ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map (fun selected =>
      value (AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag
        ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).forward selected)))).sum =
      ((fiberSelectionVectorListing (remainingCycleListing cycles (atlas.labels.forward anchor).fst) classes
        (fun i => tag i.val)).elements.map (fun counts =>
        (classes.elements.map (fun c =>
          (Binomial (tagFiberListing (remainingCycleListing cycles (atlas.labels.forward anchor).fst)
            (fun i => tag i.val) c).elements.length (counts c).val : Int))).prod * value counts)).sum := by
  let labels := cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor
  have transported := weighted_sum_relabel_integer (anchoredInvariantSelectionListing vertices permutation anchor)
    (anchoredCycleSelectionListing cycles (atlas.labels.forward anchor).fst) labels
    (fun selected => value (AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag (labels.forward selected)))
    (fun selected => value (AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag selected)) (fun _ => rfl)
  exact transported.trans (anchored_cycle_histogram_integer_sum cycles classes (atlas.labels.forward anchor).fst tag value)

end ReducibleFlow.Formal

