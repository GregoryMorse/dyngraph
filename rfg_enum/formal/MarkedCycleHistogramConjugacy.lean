module
public import CycleHistogramSelectionConjugacy
public import FiniteImageWeightedGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {V : Type u} {I : Type w} {C : Type z}

theorem cycle_histogram_selection_conjugacy_marked (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C)
    (respects : ∀ i j, tag i = tag j → sizes i = sizes j)
    (marked first second : InvariantPredicate permutation)
    (markedRespects : ∀ i j, tag i = tag j →
      ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward marked i ↔
        (cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward marked j))
    (same : cycleSelectionHistogram cycles permutation sizes positive atlas tag first =
      cycleSelectionHistogram cycles permutation sizes positive atlas tag second) (vertex : V) :
    marked.val ((cycleHistogramSelectionConjugacy cycles permutation sizes positive atlas tag respects first second same).forward vertex) ↔
      marked.val vertex := by
  let labels := histogramSubsetLabels cycles tag
    ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward first)
    ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward second) same
  have target := cycle_atlas_selected_vertex_iff permutation sizes positive atlas marked
    ((cycleHistogramSelectionConjugacy cycles permutation sizes positive atlas tag respects first second same).forward vertex)
  have coordinates := cycle_atlas_reindex_conjugacy_coordinates permutation sizes positive atlas labels
    (fun i => respects _ _ (histogram_subset_labels_tag cycles tag _ _ same i)) vertex
  change atlas.labels.forward
    ((cycleHistogramSelectionConjugacy cycles permutation sizes positive atlas tag respects first second same).forward vertex) = _ at coordinates
  rw [coordinates] at target
  exact target.symm.trans ((markedRespects _ _
    (histogram_subset_labels_tag cycles tag _ _ same (atlas.labels.forward vertex).fst)).trans
      (cycle_atlas_selected_vertex_iff permutation sizes positive atlas marked vertex))

noncomputable def markedCycleLengthTag (permutation : LabelIso V V) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (marked : InvariantPredicate permutation) : I → Nat × Prop :=
  fun i => (sizes i, (cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward marked i)

theorem marked_cycle_length_tag_respects (permutation : LabelIso V V) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (marked : InvariantPredicate permutation) :
    ∀ i j, markedCycleLengthTag permutation sizes positive atlas marked i =
      markedCycleLengthTag permutation sizes positive atlas marked j → sizes i = sizes j :=
  fun _ _ same => congrArg Prod.fst same

theorem marked_cycle_length_tag_marked (permutation : LabelIso V V) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (marked : InvariantPredicate permutation) :
    ∀ i j, markedCycleLengthTag permutation sizes positive atlas marked i =
      markedCycleLengthTag permutation sizes positive atlas marked j →
      ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward marked i ↔
        (cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward marked j) := by
  intro i j same
  have equality := congrArg Prod.snd same
  exact ⟨fun member => Eq.mp equality member, fun member => Eq.mpr equality member⟩

abbrev MarkedCycleLengthClass (permutation : LabelIso V V) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (marked : InvariantPredicate permutation) :=
  FiniteTagImage (markedCycleLengthTag permutation sizes positive atlas marked)

noncomputable def markedCycleLengthClassListing (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (marked : InvariantPredicate permutation) : FiniteListing (MarkedCycleLengthClass permutation sizes positive atlas marked) :=
  finiteTagImageListing cycles (markedCycleLengthTag permutation sizes positive atlas marked)

noncomputable def markedCycleLengthClassTag (permutation : LabelIso V V) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (marked : InvariantPredicate permutation) : I → MarkedCycleLengthClass permutation sizes positive atlas marked :=
  finiteTagImageTag (markedCycleLengthTag permutation sizes positive atlas marked)

theorem marked_cycle_length_class_tag_respects (permutation : LabelIso V V) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (marked : InvariantPredicate permutation) :
    ∀ i j, markedCycleLengthClassTag permutation sizes positive atlas marked i =
      markedCycleLengthClassTag permutation sizes positive atlas marked j → sizes i = sizes j :=
  fun _ _ same => marked_cycle_length_tag_respects permutation sizes positive atlas marked _ _ (congrArg Subtype.val same)

theorem marked_cycle_length_class_tag_marked (permutation : LabelIso V V) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (marked : InvariantPredicate permutation) :
    ∀ i j, markedCycleLengthClassTag permutation sizes positive atlas marked i =
      markedCycleLengthClassTag permutation sizes positive atlas marked j →
      ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward marked i ↔
        (cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward marked j) :=
  fun _ _ same => marked_cycle_length_tag_marked permutation sizes positive atlas marked _ _ (congrArg Subtype.val same)

end ReducibleFlow.Formal

