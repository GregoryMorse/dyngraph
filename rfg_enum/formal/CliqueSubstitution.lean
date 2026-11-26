module
public import K4Quotient

@[expose] public section

namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {J : Type v}

/-- Removing the interiors of finitely many clique-attached cells leaves
the spine. If the actual cells and the actual spine exclude K4, so does
the whole graph. No independence or disjointness certificate is required. -/
theorem finite_clique_substitution_no_k4_minor {H : V → V → Prop}
    (cells : List J) (S C : J → V → Prop)
    (symmetric : ∀ x y, H x y → H y x)
    (gate : ∀ j, j ∈ cells → ∀ x y, ¬ S j x → S j y → H x y → C j y)
    (clique : ∀ j, j ∈ cells → ∀ x y, C j x → C j y → x ≠ y → H x y)
    (cellFree : ∀ j, j ∈ cells → NoK4Minor (inside H (S j)))
    (spineFree : NoK4Minor (inside H (fun x => ∀ j, j ∈ cells → ¬ S j x ∨ C j x))) :
    NoK4Minor H := by
  have descend : ∀ (remaining : List J) (A : V → Prop),
      (∀ j, j ∈ remaining → j ∈ cells) →
      NoK4Minor (inside H (fun x => A x ∧ ∀ j, j ∈ remaining → ¬ S j x ∨ C j x)) →
      NoK4Minor (inside H A) := by
    intro remaining
    induction remaining with
    | nil =>
        intro A _ free
        exact no_k4_minor_mono (fun _ _ edge =>
          ⟨⟨edge.1, by simp⟩, ⟨edge.2.1, by simp⟩, edge.2.2⟩) free
    | cons j tail ih =>
        intro A covered free
        have member := covered j (by simp)
        let next : V → Prop := fun x => A x ∧ (¬ S j x ∨ C j x)
        have nextFree : NoK4Minor (inside H next) := by
          apply ih next (fun k hk => covered k (by simp [hk]))
          apply no_k4_minor_mono (free := free)
          intro x y edge
          have lift : ∀ z, (next z ∧ ∀ k, k ∈ tail → ¬ S k z ∨ C k z) →
              A z ∧ ∀ k, k ∈ j :: tail → ¬ S k z ∨ C k z := by
            intro z ⟨⟨inA, now⟩, later⟩
            refine ⟨inA, ?_⟩
            intro k hk
            rcases List.mem_cons.mp hk with same | rest
            · exact same ▸ now
            · exact later k rest
          exact ⟨lift x edge.1, lift y edge.2.1, edge.2.2⟩
        apply clique_sum_no_k4_minor (H := inside H A) (S := S j)
          (C := fun x => C j x ∧ A x)
        · exact fun _ _ edge => ⟨edge.2.1, edge.1, symmetric _ _ edge.2.2⟩
        · exact fun x y outX inY edge => ⟨gate j member x y outX inY edge.2.2, edge.2.1⟩
        · exact fun x y first second different =>
            ⟨first.2, second.2, clique j member x y first.1 second.1 different⟩
        · exact no_k4_minor_mono (fun _ _ edge =>
            ⟨edge.1, edge.2.1, edge.2.2.2.2⟩) (cellFree j member)
        · exact no_k4_minor_mono (fun _ _ edge =>
            ⟨⟨edge.2.2.1, edge.1.elim Or.inl (fun h => Or.inr h.1)⟩,
              ⟨edge.2.2.2.1, edge.2.1.elim Or.inl (fun h => Or.inr h.1)⟩,
              edge.2.2.2.2⟩) nextFree
  have allFree := descend cells (fun _ => True) (fun _ member => member)
    (no_k4_minor_mono (fun _ _ edge => ⟨edge.1.2, edge.2.1.2, edge.2.2⟩) spineFree)
  exact no_k4_minor_mono (fun _ _ edge => ⟨trivial, trivial, edge⟩) allFree

end ReducibleFlow.Formal

