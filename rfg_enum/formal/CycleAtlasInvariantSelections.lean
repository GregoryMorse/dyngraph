module
public import SingleBlockOrbitContribution

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

theorem cycle_atlas_origin_same_orbit (permutation : LabelIso V V) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive) (v : V) :
    SamePermutationOrbit permutation
      (atlas.labels.backward (cyclicAtlasOrigin sizes positive (atlas.labels.forward v).fst)) v := by
  apply (same_permutation_orbit_embedding_iff permutation (cyclicAtlasPermutation sizes positive) atlas.labels.forward
    (label_iso_injective atlas.labels) atlas.commutes _ v).mp
  rw [atlas.labels.right_inverse]
  exact (cyclic_atlas_orbit_iff_index sizes positive _ _).mpr rfl

def cycleAtlasInvariantSelectionLabels (permutation : LabelIso V V) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive) :
    LabelIso (InvariantPredicate permutation) (I → Prop) where
  forward := fun selected i => selected.val (atlas.labels.backward (cyclicAtlasOrigin sizes positive i))
  backward := fun selected => ⟨fun v => selected (atlas.labels.forward v).fst, by
    intro v
    change selected (atlas.labels.forward v).fst ↔ selected (atlas.labels.forward (permutation.forward v)).fst
    rw [atlas.commutes]
    exact Iff.rfl⟩
  left_inverse := by
    intro selected
    apply Subtype.ext
    funext v
    exact propext (invariant_predicate_constant_on_orbit selected
      (cycle_atlas_origin_same_orbit permutation sizes positive atlas v))
  right_inverse := by
    intro selected
    funext i
    change selected (atlas.labels.forward (atlas.labels.backward (cyclicAtlasOrigin sizes positive i))).fst = selected i
    rw [atlas.labels.right_inverse]
    rfl

theorem cycle_atlas_selected_vertex_iff (permutation : LabelIso V V) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (selected : InvariantPredicate permutation) (v : V) :
    (cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward selected (atlas.labels.forward v).fst ↔
      selected.val v :=
  invariant_predicate_constant_on_orbit selected (cycle_atlas_origin_same_orbit permutation sizes positive atlas v)

def cycleAtlasAnchoredSelectionLabels (permutation : LabelIso V V) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive) (anchor : V) :
    LabelIso (AnchoredInvariantSelection permutation anchor)
      {selected : I → Prop // selected (atlas.labels.forward anchor).fst} where
  forward := fun selected => ⟨(cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward selected.val,
    (cycle_atlas_selected_vertex_iff permutation sizes positive atlas selected.val anchor).mpr selected.property⟩
  backward := fun selected => ⟨(cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward selected.val,
    selected.property⟩
  left_inverse := fun selected => Subtype.ext
    ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).left_inverse selected.val)
  right_inverse := fun selected => Subtype.ext
    ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).right_inverse selected.val)

theorem cycle_atlas_anchored_selection_roundtrip (permutation : LabelIso V V) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive) (anchor : V)
    (selected : AnchoredInvariantSelection permutation anchor) :
    (cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).backward
      ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).forward selected) = selected :=
  (cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).left_inverse selected

end ReducibleFlow.Formal

