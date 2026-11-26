module
public import FiberHistogramRelabeling
public import EquivariantInventoryRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {I : Type u} {V : Type w} {C : Type z}

theorem cyclic_atlas_vertex_ext {sizes : I → Nat} {first second : CyclicAtlasVertex sizes}
    (index : first.fst = second.fst) (position : first.snd.val = second.snd.val) : first = second := by
  rcases first with ⟨i, j⟩
  rcases second with ⟨k, l⟩
  change i = k at index
  cases index
  exact congrArg (Sigma.mk i) (Fin.ext position)

def cyclicAtlasReindexLabels (sizes : I → Nat) (labels : LabelIso I I)
    (preserves : ∀ i, sizes (labels.forward i) = sizes i) :
    LabelIso (CyclicAtlasVertex sizes) (CyclicAtlasVertex sizes) where
  forward := fun v => ⟨labels.forward v.fst, ⟨v.snd.val, (preserves v.fst).symm ▸ v.snd.isLt⟩⟩
  backward := fun v => ⟨labels.backward v.fst, ⟨v.snd.val, by
    have same := (preserves (labels.backward v.fst)).symm
    rw [labels.right_inverse] at same
    exact Nat.lt_of_lt_of_eq v.snd.isLt same.symm⟩⟩
  left_inverse := fun v => cyclic_atlas_vertex_ext (labels.left_inverse v.fst) rfl
  right_inverse := fun v => cyclic_atlas_vertex_ext (labels.right_inverse v.fst) rfl

theorem cyclic_atlas_reindex_commutes (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (labels : LabelIso I I) (preserves : ∀ i, sizes (labels.forward i) = sizes i) (v : CyclicAtlasVertex sizes) :
    (cyclicAtlasReindexLabels sizes labels preserves).forward ((cyclicAtlasPermutation sizes positive).forward v) =
      (cyclicAtlasPermutation sizes positive).forward ((cyclicAtlasReindexLabels sizes labels preserves).forward v) := by
  apply cyclic_atlas_vertex_ext
  · rfl
  · change ((cyclicPermutation (sizes v.fst) (positive v.fst)).forward v.snd).val =
      ((cyclicPermutation (sizes (labels.forward v.fst)) (positive (labels.forward v.fst))).forward
        ⟨v.snd.val, (preserves v.fst).symm ▸ v.snd.isLt⟩).val
    rw [cyclic_permutation_value, cyclic_permutation_value]
    change (v.snd.val + 1) % sizes v.fst = (v.snd.val + 1) % sizes (labels.forward v.fst)
    rw [preserves]

theorem cyclic_atlas_reindex_fixes (sizes : I → Nat) (labels : LabelIso I I)
    (preserves : ∀ i, sizes (labels.forward i) = sizes i) (v : CyclicAtlasVertex sizes)
    (fixed : labels.forward v.fst = v.fst) : (cyclicAtlasReindexLabels sizes labels preserves).forward v = v :=
  cyclic_atlas_vertex_ext fixed rfl

def cycleAtlasReindexConjugacy (permutation : LabelIso V V) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (labels : LabelIso I I) (preserves : ∀ i, sizes (labels.forward i) = sizes i) : LabelIso V V :=
  atlas.labels.trans ((cyclicAtlasReindexLabels sizes labels preserves).trans atlas.labels.symm)

theorem cycle_atlas_reindex_conjugacy_coordinates (permutation : LabelIso V V) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (labels : LabelIso I I) (preserves : ∀ i, sizes (labels.forward i) = sizes i) (v : V) :
    atlas.labels.forward ((cycleAtlasReindexConjugacy permutation sizes positive atlas labels preserves).forward v) =
      (cyclicAtlasReindexLabels sizes labels preserves).forward (atlas.labels.forward v) :=
  atlas.labels.right_inverse _

theorem cycle_atlas_reindex_conjugacy_commutes (permutation : LabelIso V V) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (labels : LabelIso I I) (preserves : ∀ i, sizes (labels.forward i) = sizes i) (v : V) :
    (cycleAtlasReindexConjugacy permutation sizes positive atlas labels preserves).forward (permutation.forward v) =
      permutation.forward ((cycleAtlasReindexConjugacy permutation sizes positive atlas labels preserves).forward v) := by
  apply label_iso_injective atlas.labels
  rw [cycle_atlas_reindex_conjugacy_coordinates, atlas.commutes, cyclic_atlas_reindex_commutes,
    atlas.commutes, cycle_atlas_reindex_conjugacy_coordinates]

theorem cycle_atlas_reindex_conjugacy_fixes (permutation : LabelIso V V) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (labels : LabelIso I I) (preserves : ∀ i, sizes (labels.forward i) = sizes i) (v : V)
    (fixed : labels.forward (atlas.labels.forward v).fst = (atlas.labels.forward v).fst) :
    (cycleAtlasReindexConjugacy permutation sizes positive atlas labels preserves).forward v = v := by
  apply label_iso_injective atlas.labels
  exact (cycle_atlas_reindex_conjugacy_coordinates permutation sizes positive atlas labels preserves v).trans
    (cyclic_atlas_reindex_fixes sizes labels preserves (atlas.labels.forward v) fixed)

/-- Equal length histograms of anchored cycle selections are realized by
a concrete permutation conjugacy fixing the actual anchor vertex. -/
noncomputable def anchoredCycleHistogramConjugacy (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (respects : ∀ i j, tag i = tag j → sizes i = sizes j)
    (anchor : V) (first second : AnchoredInvariantSelection permutation anchor)
    (same : AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag
      ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).forward first) =
      AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag
      ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).forward second)) : LabelIso V V :=
  cycleAtlasReindexConjugacy permutation sizes positive atlas
    (anchoredHistogramLabels cycles (atlas.labels.forward anchor).fst tag
      ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).forward first)
      ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).forward second) same)
    (fun i => respects _ _ (anchored_histogram_labels_tag cycles (atlas.labels.forward anchor).fst tag _ _ same i))

theorem anchored_cycle_histogram_conjugacy_commutes (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (respects : ∀ i j, tag i = tag j → sizes i = sizes j)
    (anchor : V) (first second : AnchoredInvariantSelection permutation anchor)
    (same : AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag
      ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).forward first) =
      AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag
      ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).forward second)) (v : V) :
    (anchoredCycleHistogramConjugacy cycles permutation sizes positive atlas tag respects anchor first second same).forward (permutation.forward v) =
      permutation.forward ((anchoredCycleHistogramConjugacy cycles permutation sizes positive atlas tag respects anchor first second same).forward v) :=
  cycle_atlas_reindex_conjugacy_commutes permutation sizes positive atlas _ _ v

theorem anchored_cycle_histogram_conjugacy_fixes (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (respects : ∀ i j, tag i = tag j → sizes i = sizes j)
    (anchor : V) (first second : AnchoredInvariantSelection permutation anchor)
    (same : AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag
      ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).forward first) =
      AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag
      ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).forward second)) :
    (anchoredCycleHistogramConjugacy cycles permutation sizes positive atlas tag respects anchor first second same).forward anchor = anchor :=
  cycle_atlas_reindex_conjugacy_fixes permutation sizes positive atlas _ _ anchor
    (anchored_histogram_labels_anchor cycles (atlas.labels.forward anchor).fst tag _ _ same)

theorem anchored_cycle_histogram_conjugacy_selected (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (respects : ∀ i j, tag i = tag j → sizes i = sizes j)
    (anchor : V) (first second : AnchoredInvariantSelection permutation anchor)
    (same : AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag
      ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).forward first) =
      AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag
      ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).forward second)) (v : V) :
    second.val.val ((anchoredCycleHistogramConjugacy cycles permutation sizes positive atlas tag respects anchor first second same).forward v) ↔
      first.val.val v := by
  let labels := anchoredHistogramLabels cycles (atlas.labels.forward anchor).fst tag
    ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).forward first)
    ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).forward second) same
  have target := cycle_atlas_selected_vertex_iff permutation sizes positive atlas second.val
    ((anchoredCycleHistogramConjugacy cycles permutation sizes positive atlas tag respects anchor first second same).forward v)
  have coords := cycle_atlas_reindex_conjugacy_coordinates permutation sizes positive atlas labels
    (fun i => respects _ _ (anchored_histogram_labels_tag cycles (atlas.labels.forward anchor).fst tag _ _ same i)) v
  change atlas.labels.forward ((anchoredCycleHistogramConjugacy cycles permutation sizes positive atlas tag respects anchor first second same).forward v) = _ at coords
  rw [coords] at target
  exact target.symm.trans ((anchored_histogram_labels_selected cycles (atlas.labels.forward anchor).fst tag _ _ same
    (atlas.labels.forward v).fst).trans (cycle_atlas_selected_vertex_iff permutation sizes positive atlas first.val v))

end ReducibleFlow.Formal

