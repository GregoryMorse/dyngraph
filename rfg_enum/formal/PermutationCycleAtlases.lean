module
public import CyclicPermutations

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {I : Type u} {V : Type w}

abbrev CyclicAtlasVertex (sizes : I → Nat) := Sigma (fun i => Fin (sizes i))

def cyclicAtlasPermutation (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) :
    LabelIso (CyclicAtlasVertex sizes) (CyclicAtlasVertex sizes) where
  forward := fun v => ⟨v.fst, (cyclicPermutation (sizes v.fst) (positive v.fst)).forward v.snd⟩
  backward := fun v => ⟨v.fst, (cyclicPermutation (sizes v.fst) (positive v.fst)).backward v.snd⟩
  left_inverse := fun ⟨i, j⟩ => congrArg (Sigma.mk i) ((cyclicPermutation (sizes i) (positive i)).left_inverse j)
  right_inverse := fun ⟨i, j⟩ => congrArg (Sigma.mk i) ((cyclicPermutation (sizes i) (positive i)).right_inverse j)

theorem cyclic_atlas_power (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (n : Nat) (i : I) (j : Fin (sizes i)) :
    ((cyclicAtlasPermutation sizes positive).power n).forward ⟨i, j⟩ =
      ⟨i, ((cyclicPermutation (sizes i) (positive i)).power n).forward j⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [label_power_succ_apply, ih, label_power_succ_apply]
    rfl

theorem cyclic_atlas_orbit_iff_index (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (a b : CyclicAtlasVertex sizes) :
    SamePermutationOrbit (cyclicAtlasPermutation sizes positive) a b ↔ a.fst = b.fst := by
  constructor
  · intro same
    induction same with
    | refl => rfl
    | @tail p q before step ih =>
      rcases step with next | previous
      · exact ih.trans (congrArg (fun v : CyclicAtlasVertex sizes => v.fst) next).symm
      · have index := congrArg (fun v : CyclicAtlasVertex sizes => v.fst) previous
        change p.fst = q.fst at index
        exact ih.trans index
  · intro same
    obtain ⟨i, a⟩ := a
    obtain ⟨j, b⟩ := b
    change i = j at same
    subst j
    exact reach_map (Sigma.mk i) (fun a b step => by
      rcases step with next | previous
      · exact Or.inl (congrArg (Sigma.mk i) next)
      · exact Or.inr (congrArg (Sigma.mk i) previous))
        (cyclic_single_orbit (sizes i) (positive i) a b)

theorem cyclic_atlas_returns (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (i : I) (j : Fin (sizes i)) :
    ((cyclicAtlasPermutation sizes positive).power (sizes i)).forward ⟨i, j⟩ = ⟨i, j⟩ := by
  rw [cyclic_atlas_power, cyclic_power_returns]

theorem cyclic_atlas_no_earlier_return (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (i : I) (j : Fin (sizes i)) (n : Nat) (nonzero : 0 < n) (before : n < sizes i) :
    ((cyclicAtlasPermutation sizes positive).power n).forward ⟨i, j⟩ ≠ ⟨i, j⟩ := by
  intro same
  rw [cyclic_atlas_power] at same
  have values := congrArg (fun v : CyclicAtlasVertex sizes => v.snd.val) same
  exact cyclic_power_no_earlier_return (sizes i) (positive i) j n nonzero before (Fin.ext values)

def cyclicAtlasOrigin (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (i : I) : CyclicAtlasVertex sizes :=
  ⟨i, ⟨0, positive i⟩⟩

theorem cyclic_atlas_from_origin (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (i : I) (j : Fin (sizes i)) :
    ((cyclicAtlasPermutation sizes positive).power j.val).forward (cyclicAtlasOrigin sizes positive i) = ⟨i, j⟩ := by
  rw [cyclicAtlasOrigin, cyclic_atlas_power]
  apply congrArg (Sigma.mk i)
  apply Fin.ext
  rw [cyclic_power_value]
  change (0 + j.val) % sizes i = j.val
  simpa only [Nat.zero_add] using Nat.mod_eq_of_lt j.isLt

/-- A cycle type is represented by concrete cyclic coordinates and a
conjugating label bijection, not by an asserted counting identity. -/
structure PermutationCycleAtlas (permutation : LabelIso V V) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) where
  labels : LabelIso V (CyclicAtlasVertex sizes)
  commutes : ∀ v, labels.forward (permutation.forward v) =
    (cyclicAtlasPermutation sizes positive).forward (labels.forward v)

theorem cycle_atlas_power_commutes {sizes : I → Nat} {positive : ∀ i, 0 < sizes i}
    {permutation : LabelIso V V} (atlas : PermutationCycleAtlas permutation sizes positive)
    (n : Nat) (v : V) :
    atlas.labels.forward ((permutation.power n).forward v) =
      ((cyclicAtlasPermutation sizes positive).power n).forward (atlas.labels.forward v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [label_power_succ_apply, atlas.commutes, ih, label_power_succ_apply]

end ReducibleFlow.Formal

