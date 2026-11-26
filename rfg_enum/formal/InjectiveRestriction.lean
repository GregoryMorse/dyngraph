module
public import StructuralTheorems

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

theorem dominates_injective_pullback {E : V → V → Prop} {F : W → W → Prop}
    (f : V → W) (injective : ∀ a b, f a = f b → a = b)
    (edges : ∀ a b, E a b → F (f a) (f b)) {root d v : V}
    (dom : Dominates F (f root) (f d) (f v)) : Dominates E root d v := by
  rcases dom with rootEq | selfEq | absent
  · exact Or.inl (injective _ _ rootEq)
  · exact Or.inr (Or.inl (injective _ _ selfEq))
  · apply Or.inr
    apply Or.inr
    intro path
    apply absent
    exact reach_map f (fun a b edge => ⟨fun same => edge.1 (injective a d same),
      fun same => edge.2.1 (injective b d same), edges a b edge.2.2⟩) path

/-- Reducibility restricts along an injective edge embedding. Surjectivity
and equality of the ambient graph with the induced image are unnecessary. -/
theorem hu_injective_pullback {E : V → V → Prop} {F : W → W → Prop}
    (f : V → W) (injective : ∀ a b, f a = f b → a = b)
    (edges : ∀ a b, E a b → F (f a) (f b)) {root : V}
    (hu : HUreducible F (f root)) : HUreducible E root := by
  obtain ⟨G, _, acyclic, back⟩ := hu
  let H := fun a b => E a b ∧ G (f a) (f b)
  refine ⟨H, fun _ _ edge => edge.1, ?_, ?_⟩
  · intro a b edge path
    exact acyclic (f a) (f b) edge.2 (reach_map f (fun _ _ e => e.2) path)
  · intro a b edge omitted
    have notForward : ¬ G (f a) (f b) := fun selected => omitted ⟨edge, selected⟩
    exact dominates_injective_pullback f injective edges (back (f a) (f b) (edges a b edge) notForward)

end ReducibleFlow.Formal

