module
public import CycleHistogramConjugacy

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {V : Type u} {I : Type w} {C : Type z}

noncomputable def cycleSelectionHistogram (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C)
    (selected : InvariantPredicate permutation) : FiberSelectionVector cycles tag :=
  fiberSelectionVector cycles tag ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward selected)

/-- Equal unanchored cycle histograms are realized by an actual conjugacy
of the input permutation, preserving cycle positions. -/
noncomputable def cycleHistogramSelectionConjugacy (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C)
    (respects : ∀ i j, tag i = tag j → sizes i = sizes j)
    (first second : InvariantPredicate permutation)
    (same : cycleSelectionHistogram cycles permutation sizes positive atlas tag first =
      cycleSelectionHistogram cycles permutation sizes positive atlas tag second) : LabelIso V V :=
  cycleAtlasReindexConjugacy permutation sizes positive atlas
    (histogramSubsetLabels cycles tag
      ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward first)
      ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward second) same)
    (fun i => respects _ _ (histogram_subset_labels_tag cycles tag _ _ same i))

theorem cycle_histogram_selection_conjugacy_commutes (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C)
    (respects : ∀ i j, tag i = tag j → sizes i = sizes j)
    (first second : InvariantPredicate permutation)
    (same : cycleSelectionHistogram cycles permutation sizes positive atlas tag first =
      cycleSelectionHistogram cycles permutation sizes positive atlas tag second) (v : V) :
    (cycleHistogramSelectionConjugacy cycles permutation sizes positive atlas tag respects first second same).forward
        (permutation.forward v) =
      permutation.forward
        ((cycleHistogramSelectionConjugacy cycles permutation sizes positive atlas tag respects first second same).forward v) :=
  cycle_atlas_reindex_conjugacy_commutes permutation sizes positive atlas _ _ v

theorem cycle_histogram_selection_conjugacy_selected (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C)
    (respects : ∀ i j, tag i = tag j → sizes i = sizes j)
    (first second : InvariantPredicate permutation)
    (same : cycleSelectionHistogram cycles permutation sizes positive atlas tag first =
      cycleSelectionHistogram cycles permutation sizes positive atlas tag second) (v : V) :
    second.val
        ((cycleHistogramSelectionConjugacy cycles permutation sizes positive atlas tag respects first second same).forward v) ↔
      first.val v := by
  let labels := histogramSubsetLabels cycles tag
    ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward first)
    ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward second) same
  have target := cycle_atlas_selected_vertex_iff permutation sizes positive atlas second
    ((cycleHistogramSelectionConjugacy cycles permutation sizes positive atlas tag respects first second same).forward v)
  have coords := cycle_atlas_reindex_conjugacy_coordinates permutation sizes positive atlas labels
    (fun i => respects _ _ (histogram_subset_labels_tag cycles tag _ _ same i)) v
  change atlas.labels.forward
    ((cycleHistogramSelectionConjugacy cycles permutation sizes positive atlas tag respects first second same).forward v) = _ at coords
  rw [coords] at target
  exact target.symm.trans ((histogram_subset_labels_selected cycles tag _ _ same
    (atlas.labels.forward v).fst).trans (cycle_atlas_selected_vertex_iff permutation sizes positive atlas first v))

end ReducibleFlow.Formal

