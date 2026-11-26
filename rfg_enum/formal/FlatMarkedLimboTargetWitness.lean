module
public import FlatMarkedFocusCore

@[expose] public section

/-! Three-vertex witness auditing the stated limbo-shot target. -/
namespace ReducibleFlow.Formal

def flatMarkedLimboTargetWitnessEdge (a b : Fin 3) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 0)

theorem flat_marked_limbo_target_witness :
    Strong flatMarkedLimboTargetWitnessEdge ∧
    Loopless flatMarkedLimboTargetWitnessEdge ∧
    Acyclic (deleteVertex flatMarkedLimboTargetWitnessEdge 0) ∧
    T1T2Collapse flatMarkedLimboTargetWitnessEdge 1 ∧
    ConeFocus flatMarkedLimboTargetWitnessEdge 0 1 0 ∧
    ¬ DominatorCone flatMarkedLimboTargetWitnessEdge 0 1 2 ∧
    ¬ DeletedSCC flatMarkedLimboTargetWitnessEdge 1 0 2 ∧
    Sink (inside flatMarkedLimboTargetWitnessEdge (fun v =>
      ¬ DominatorCone flatMarkedLimboTargetWitnessEdge 0 1 v ∧
      ¬ DeletedSCC flatMarkedLimboTargetWitnessEdge 1 0 v)) 2 ∧
    flatMarkedLimboTargetWitnessEdge 2 1 ∧ ¬ flatMarkedLimboTargetWitnessEdge 2 0 := by
  let E := flatMarkedLimboTargetWitnessEdge
  have values : ∀ v : Fin 3, v = 0 ∨ v = 1 ∨ v = 2 := by
    intro v
    by_cases zero : v.val = 0
    · exact Or.inl (Fin.ext zero)
    · by_cases one : v.val = 1
      · exact Or.inr (Or.inl (Fin.ext one))
      · exact Or.inr (Or.inr (Fin.ext (by have bound := v.isLt; omega)))
  have toRoot : ∀ v, Reach E v 0 := by
    intro v
    rcases values v with same | same | same <;> subst v
    · exact .refl
    · exact reach_edge (by simp [E, flatMarkedLimboTargetWitnessEdge])
    · exact reach_trans (b := 1) (reach_edge (by simp [E, flatMarkedLimboTargetWitnessEdge]))
        (reach_edge (by simp [E, flatMarkedLimboTargetWitnessEdge]))
  have fromRoot : ∀ v, Reach E 0 v := by
    intro v
    rcases values v with same | same | same <;> subst v
    · exact .refl
    · exact reach_edge (by simp [E, flatMarkedLimboTargetWitnessEdge])
    · exact reach_edge (by simp [E, flatMarkedLimboTargetWitnessEdge])
  have strong : Strong E := fun a b => reach_trans (toRoot a) (fromRoot b)
  have loopless : Loopless E := by
    intro a edge
    rcases edge with ⟨rfl, bad⟩ | ⟨rfl, bad⟩ | ⟨rfl, bad⟩ | ⟨rfl, bad⟩ <;> simp at bad
  have sinkOne : ∀ q, ¬ deleteVertex E 0 1 q := by
    intro q edge
    have same : q = 0 := by simpa [E, flatMarkedLimboTargetWitnessEdge] using edge.2.2
    exact edge.2.1 same
  have sinkTwo : ∀ q, ¬ deleteVertex E 1 2 q := by
    intro q edge
    have same : q = 1 := by simpa [E, flatMarkedLimboTargetWitnessEdge] using edge.2.2
    exact edge.2.1 same
  have flat : Acyclic (deleteVertex E 0) := by
    intro a b edge back
    have pair : a = 2 ∧ b = 1 := by
      rcases edge with ⟨na, nb, edge⟩
      simp_all [E, flatMarkedLimboTargetWitnessEdge]
    have same : a = b := by rw [pair.2] at back; exact (deleted_sink_reach_eq sinkOne back).trans pair.2.symm
    simp [pair.1, pair.2] at same
  have markFlat : Acyclic (deleteVertex E 1) := by
    intro a b edge back
    have pair : a = 0 ∧ b = 2 := by
      rcases edge with ⟨na, nb, edge⟩
      simp_all [E, flatMarkedLimboTargetWitnessEdge]
    have same : a = b := by rw [pair.2] at back; exact (deleted_sink_reach_eq sinkTwo back).trans pair.2.symm
    simp [pair.1, pair.2] at same
  have cone : ∀ v, DominatorCone E 0 1 v ↔ v = 1 := by
    intro v
    rcases values v with same | same | same <;> subst v
    · exact ⟨fun member => False.elim (dominator_cone_excludes_root (by decide) member), False.elim ∘ (by decide : ¬ (0 : Fin 3) = 1)⟩
    · exact ⟨fun _ => rfl, fun _ => dominator_cone_self E 0 1⟩
    · have absent : ¬ DominatorCone E 0 1 2 := deleted_reachable_outside_cone (by decide) (by decide)
        (reach_edge ⟨by decide, by decide, by simp [E, flatMarkedLimboTargetWitnessEdge]⟩)
      exact ⟨False.elim ∘ absent, False.elim ∘ (by decide : ¬ (2 : Fin 3) = 1)⟩
  have focus : ConeFocus E 0 1 0 := by
    refine ⟨by decide, dominator_cone_excludes_root (by decide),
      ⟨1, dominator_cone_self E 0 1, by simp [E, flatMarkedLimboTargetWitnessEdge]⟩, ?_⟩
    intro a b member _ edge
    have same := (cone a).mp member
    subst a
    simpa [E, flatMarkedLimboTargetWitnessEdge] using edge
  have noCore : ¬ DeletedSCC E 1 0 2 := by
    intro member
    have same := deleted_sink_reach_eq sinkTwo member.2.2
    simp at same
  refine ⟨strong, loopless, flat, flat_root_reducible (finListing 3).elements (finListing 3).complete (strong 1) markFlat,
    focus, ?_, noCore, ?_, ?_, ?_⟩
  · intro member
    have same := (cone 2).mp member
    simp at same
  · intro v edge
    have equal : v = 1 := by simpa [E, flatMarkedLimboTargetWitnessEdge] using edge.2.2
    exact edge.2.1.1 (equal.symm ▸ dominator_cone_self E 0 1)
  · simp [flatMarkedLimboTargetWitnessEdge]
  · simp [flatMarkedLimboTargetWitnessEdge]

end ReducibleFlow.Formal

