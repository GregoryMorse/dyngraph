module
public import CycleHistogramConjugacy

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {I : Type u} {J : Type w} {V : Type z}

/-- Cycle relabeling changes neither the position within a cycle nor
its length, including when the index types have different universes. -/
def cyclicAtlasLabelTransport (sourceSizes : I → Nat) (targetSizes : J → Nat) (labels : LabelIso I J)
    (preserves : ∀ i, targetSizes (labels.forward i) = sourceSizes i) :
    LabelIso (CyclicAtlasVertex sourceSizes) (CyclicAtlasVertex targetSizes) where
  forward := fun v => ⟨labels.forward v.fst, ⟨v.snd.val, Nat.lt_of_lt_of_eq v.snd.isLt (preserves v.fst).symm⟩⟩
  backward := fun v => ⟨labels.backward v.fst, ⟨v.snd.val, by
    have same := preserves (labels.backward v.fst)
    rw [labels.right_inverse] at same
    exact Nat.lt_of_lt_of_eq v.snd.isLt same⟩⟩
  left_inverse := fun v => cyclic_atlas_vertex_ext (labels.left_inverse v.fst) rfl
  right_inverse := fun v => cyclic_atlas_vertex_ext (labels.right_inverse v.fst) rfl

theorem cyclic_atlas_label_transport_commutes (sourceSizes : I → Nat) (targetSizes : J → Nat)
    (sourcePositive : ∀ i, 0 < sourceSizes i) (targetPositive : ∀ i, 0 < targetSizes i)
    (labels : LabelIso I J) (preserves : ∀ i, targetSizes (labels.forward i) = sourceSizes i) (v : CyclicAtlasVertex sourceSizes) :
    (cyclicAtlasLabelTransport sourceSizes targetSizes labels preserves).forward ((cyclicAtlasPermutation sourceSizes sourcePositive).forward v) =
      (cyclicAtlasPermutation targetSizes targetPositive).forward ((cyclicAtlasLabelTransport sourceSizes targetSizes labels preserves).forward v) := by
  apply cyclic_atlas_vertex_ext
  · rfl
  · change ((cyclicPermutation (sourceSizes v.fst) (sourcePositive v.fst)).forward v.snd).val =
      ((cyclicPermutation (targetSizes (labels.forward v.fst)) (targetPositive (labels.forward v.fst))).forward
        ⟨v.snd.val, Nat.lt_of_lt_of_eq v.snd.isLt (preserves v.fst).symm⟩).val
    rw [cyclic_permutation_value, cyclic_permutation_value]
    change (v.snd.val + 1) % sourceSizes v.fst = (v.snd.val + 1) % targetSizes (labels.forward v.fst)
    rw [preserves]

def transportedCycleAtlas (permutation : LabelIso V V) (sourceSizes : I → Nat) (targetSizes : J → Nat)
    (sourcePositive : ∀ i, 0 < sourceSizes i) (targetPositive : ∀ i, 0 < targetSizes i)
    (atlas : PermutationCycleAtlas permutation sourceSizes sourcePositive) (labels : LabelIso I J)
    (preserves : ∀ i, targetSizes (labels.forward i) = sourceSizes i) : PermutationCycleAtlas permutation targetSizes targetPositive where
  labels := atlas.labels.trans (cyclicAtlasLabelTransport sourceSizes targetSizes labels preserves)
  commutes v := (congrArg (cyclicAtlasLabelTransport sourceSizes targetSizes labels preserves).forward (atlas.commutes v)).trans
    (cyclic_atlas_label_transport_commutes sourceSizes targetSizes sourcePositive targetPositive labels preserves (atlas.labels.forward v))

theorem transported_cycle_atlas_index (permutation : LabelIso V V) (sourceSizes : I → Nat) (targetSizes : J → Nat)
    (sourcePositive : ∀ i, 0 < sourceSizes i) (targetPositive : ∀ i, 0 < targetSizes i)
    (atlas : PermutationCycleAtlas permutation sourceSizes sourcePositive) (labels : LabelIso I J)
    (preserves : ∀ i, targetSizes (labels.forward i) = sourceSizes i) (v : V) :
    ((transportedCycleAtlas permutation sourceSizes targetSizes sourcePositive targetPositive atlas labels preserves).labels.forward v).fst =
      labels.forward (atlas.labels.forward v).fst := rfl

theorem transported_cycle_atlas_position (permutation : LabelIso V V) (sourceSizes : I → Nat) (targetSizes : J → Nat)
    (sourcePositive : ∀ i, 0 < sourceSizes i) (targetPositive : ∀ i, 0 < targetSizes i)
    (atlas : PermutationCycleAtlas permutation sourceSizes sourcePositive) (labels : LabelIso I J)
    (preserves : ∀ i, targetSizes (labels.forward i) = sourceSizes i) (v : V) :
    ((transportedCycleAtlas permutation sourceSizes targetSizes sourcePositive targetPositive atlas labels preserves).labels.forward v).snd.val =
      (atlas.labels.forward v).snd.val := rfl

end ReducibleFlow.Formal

