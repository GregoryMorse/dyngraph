module
public import EquivariantPartitionBlocks

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

theorem same_permutation_orbit_embedding_forward (first : LabelIso V V) (second : LabelIso W W)
    (embed : V → W) (commutes : ∀ v, embed (first.forward v) = second.forward (embed v))
    {a b : V} (same : SamePermutationOrbit first a b) :
    SamePermutationOrbit second (embed a) (embed b) :=
  reach_map embed (fun a b step => by
    rcases step with next | previous
    · exact Or.inl ((congrArg embed next).trans (commutes a))
    · exact Or.inr ((congrArg embed previous).trans (commutes b))) same

theorem permutation_orbit_embedding_lift (first : LabelIso V V) (second : LabelIso W W)
    (embed : V → W) (commutes : ∀ v, embed (first.forward v) = second.forward (embed v))
    (a : V) {target : W} (same : SamePermutationOrbit second (embed a) target) :
    ∃ b : V, embed b = target ∧ SamePermutationOrbit first a b := by
  induction same with
  | refl => exact ⟨a, rfl, Reach.refl⟩
  | @tail c d _ step ih =>
    obtain ⟨b, represented, path⟩ := ih
    rcases step with next | previous
    · exact ⟨first.forward b, (commutes b).trans ((congrArg second.forward represented).trans next.symm),
        Reach.tail path (Or.inl rfl)⟩
    · have back : embed (first.backward b) = d := by
        apply label_iso_injective second
        exact (commutes (first.backward b)).symm.trans
          ((congrArg embed (first.right_inverse b)).trans (represented.trans previous))
      exact ⟨first.backward b, back, Reach.tail path (Or.inr (first.right_inverse b).symm)⟩

theorem same_permutation_orbit_embedding_iff (first : LabelIso V V) (second : LabelIso W W)
    (embed : V → W) (injective : ∀ {a b}, embed a = embed b → a = b)
    (commutes : ∀ v, embed (first.forward v) = second.forward (embed v)) (a b : V) :
    SamePermutationOrbit second (embed a) (embed b) ↔ SamePermutationOrbit first a b := by
  constructor
  · intro same
    obtain ⟨c, represented, path⟩ := permutation_orbit_embedding_lift first second embed commutes a same
    exact injective represented ▸ path
  · exact same_permutation_orbit_embedding_forward first second embed commutes

end ReducibleFlow.Formal

