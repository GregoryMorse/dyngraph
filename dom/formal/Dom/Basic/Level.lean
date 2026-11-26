module

public import Dom.Basic.Dominance

/-! Levels of the dominator tree (round D02/D03): `sdomCnt` is the depth of a vertex, and the immediate
dominator sits exactly one level above. -/

namespace Dom

public section

variable {n : Nat} {G : Graph n} {r d e v : Fin n}

theorem countP_step (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q] (d : Fin n)
    (h : ∀ e, P e ↔ (e = d ∨ Q e)) (hq : ¬ Q d) :
    ∀ l : List (Fin n), l.Nodup → d ∈ l →
      l.countP (fun y => decide (P y)) = l.countP (fun y => decide (Q y)) + 1 := by
  intro l
  induction l with
  | nil => intro _ hd; cases hd
  | cons a l ih =>
    intro hnd hd
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.countP_cons]
    by_cases had : a = d
    · subst had
      have hnot : a ∉ l := hnd'.1
      have cong : l.countP (fun y => decide (P y)) = l.countP (fun y => decide (Q y)) := by
        apply List.countP_congr
        intro y hy
        have hya : y ≠ a := fun h' => hnot (h' ▸ hy)
        simp only [decide_eq_true_eq]
        rw [h y]
        exact ⟨fun h' => h'.resolve_left hya, Or.inr⟩
      have pa : P a := (h a).mpr (Or.inl rfl)
      simp [pa, hq, cong]
    · have hd' : d ∈ l := (List.mem_cons.mp hd).resolve_left (fun h' => had h'.symm)
      have pa : P a ↔ Q a := by rw [h a]; exact ⟨fun h' => h'.resolve_left had, Or.inr⟩
      have := ih hnd'.2 hd'
      by_cases hQ : Q a
      · simp [hQ, pa.mpr hQ, this]
      · have : ¬ P a := fun hp => hQ (pa.mp hp)
        simp [hQ, this]
        omega

/-- The strict dominators of `v` are its immediate dominator and the strict dominators of that. -/
theorem sdom_iff (hi : IDom G r d v) (e : Fin n) :
    (Dom G r e v ∧ e ≠ v) ↔ (e = d ∨ (Dom G r e d ∧ e ≠ d)) := by
  constructor
  · intro ⟨h1, h2⟩
    by_cases hed : e = d
    · exact Or.inl hed
    · exact Or.inr ⟨hi.2.2 e h2 h1, hed⟩
  · intro h
    rcases h with rfl | ⟨h1, h2⟩
    · exact ⟨hi.2.1, hi.1⟩
    · refine ⟨dom_trans h1 hi.2.1, fun hev => ?_⟩
      subst hev
      exact hi.1 (dom_antisymm hi.2.1 h1)

open Classical in
/-- **The level of a vertex is one more than the level of its immediate dominator.** -/
theorem sdomCnt_idom (hi : IDom G r d v) : sdomCnt G r v = sdomCnt G r d + 1 := by
  unfold sdomCnt
  refine countP_step (fun e => Dom G r e v ∧ e ≠ v) (fun e => Dom G r e d ∧ e ≠ d) d
    (sdom_iff hi) (fun h => h.2 rfl) _ (List.nodup_finRange n) (List.mem_finRange d)

end

end Dom
