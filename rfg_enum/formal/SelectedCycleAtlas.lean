module
public import CyclicAtlasLabelTransport
public import CycleAtlasInvariantSelections

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

abbrev SelectedCycleIndex (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (selected : InvariantPredicate permutation) :=
  {i : I // (cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward selected i}

noncomputable def selectedCycleListing (cycles : FiniteListing I) (permutation : LabelIso V V) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (selected : InvariantPredicate permutation) : FiniteListing (SelectedCycleIndex permutation sizes positive atlas selected) :=
  subtypeListing cycles ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward selected)

def selectedCycleAtlasLabels (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (selected : InvariantPredicate permutation) :
    LabelIso {v // selected.val v} (CyclicAtlasVertex (fun i : SelectedCycleIndex permutation sizes positive atlas selected => sizes i.val)) where
  forward v := ⟨⟨(atlas.labels.forward v.val).fst,
    (cycle_atlas_selected_vertex_iff permutation sizes positive atlas selected v.val).mpr v.property⟩,
    (atlas.labels.forward v.val).snd⟩
  backward v := ⟨atlas.labels.backward ⟨v.fst.val, v.snd⟩, by
    have selectedIff := cycle_atlas_selected_vertex_iff permutation sizes positive atlas selected
      (atlas.labels.backward ⟨v.fst.val, v.snd⟩)
    rw [atlas.labels.right_inverse] at selectedIff
    exact selectedIff.mp v.fst.property⟩
  left_inverse v := Subtype.ext (atlas.labels.left_inverse v.val)
  right_inverse v := by
    apply cyclic_atlas_vertex_ext
    · exact Subtype.ext (congrArg (fun x : CyclicAtlasVertex sizes => x.fst) (atlas.labels.right_inverse ⟨v.fst.val, v.snd⟩))
    · exact congrArg (fun x : CyclicAtlasVertex sizes => x.snd.val) (atlas.labels.right_inverse ⟨v.fst.val, v.snd⟩)

theorem selected_cycle_atlas_commutes (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (selected : InvariantPredicate permutation) (v : {v // selected.val v}) :
    (selectedCycleAtlasLabels permutation sizes positive atlas selected).forward ((invariantSubsetPermutation permutation selected).forward v) =
      (cyclicAtlasPermutation (fun i : SelectedCycleIndex permutation sizes positive atlas selected => sizes i.val)
        (fun i => positive i.val)).forward ((selectedCycleAtlasLabels permutation sizes positive atlas selected).forward v) := by
  apply cyclic_atlas_vertex_ext
  · have same := congrArg (fun x : CyclicAtlasVertex sizes => x.fst) (atlas.commutes v.val)
    exact Subtype.ext same
  · exact congrArg (fun x : CyclicAtlasVertex sizes => x.snd.val) (atlas.commutes v.val)

/-- Restricting a union of cycles gives exactly its occupied cycle
atlas, not a new assumed cycle type. -/
def selectedCycleAtlas (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (selected : InvariantPredicate permutation) :
    PermutationCycleAtlas (invariantSubsetPermutation permutation selected)
      (fun i : SelectedCycleIndex permutation sizes positive atlas selected => sizes i.val) (fun i => positive i.val) where
  labels := selectedCycleAtlasLabels permutation sizes positive atlas selected
  commutes := selected_cycle_atlas_commutes permutation sizes positive atlas selected

def selectedAnchorCycle (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (anchor : V) (selected : AnchoredInvariantSelection permutation anchor) :
    SelectedCycleIndex permutation sizes positive atlas selected.val :=
  ⟨(atlas.labels.forward anchor).fst,
    (cycle_atlas_selected_vertex_iff permutation sizes positive atlas selected.val anchor).mpr selected.property⟩

theorem selected_cycle_listing_positive (cycles : FiniteListing I) (permutation : LabelIso V V) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (anchor : V) (selected : AnchoredInvariantSelection permutation anchor) :
    0 < (selectedCycleListing cycles permutation sizes positive atlas selected.val).elements.length :=
  finite_listing_positive (selectedCycleListing cycles permutation sizes positive atlas selected.val)
    (selectedAnchorCycle permutation sizes positive atlas anchor selected)

end ReducibleFlow.Formal

