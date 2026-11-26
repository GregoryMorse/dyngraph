module

public import Dom.Basic.Level
public import Dom.Delete.Subtree

/-! The children of `z = idom y` and the static part of the deletion (round D06, part 3).

`IDom G r z c` is "`c` is a child of `z`".  Every vertex strictly below `z` has a unique child of `z` above
it (`exists_kid`, `kid_unique`).  Given an *affected* predicate `Aff` on the children of `z` that covers every
child whose dominators change (`hcov`: an unaffected child keeps its dominators), every vertex that is not
below an affected child keeps its dominators (`dom_static`) -- these are the constant terms of the iteration. -/

namespace Dom

public section

variable {n : Nat} {G : Graph n} {r x y z c d p q v : Fin n}

/-- Every vertex strictly below `z` lies below a child of `z`. -/
theorem exists_kid (hzq : Dom G r z q) (hne : q ≠ z) : ∃ c, IDom G r z c ∧ Dom G r c q := by
  have main : ∀ m, ∀ q, sdomCnt G r q = m → Dom G r z q → q ≠ z → ∃ c, IDom G r z c ∧ Dom G r c q := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro q hm hzq hne
      have hqr : q ≠ r := by
        intro h
        have hzr : z = r := Classical.byContradiction fun hzr =>
          hzq.2 ⟨0, by rw [h]; exact PthL.refl (Ne.symm hzr)⟩
        exact hne (h.trans hzr.symm)
      obtain ⟨d, hd⟩ := idom_exists hzq.reach hqr
      by_cases hdz : d = z
      · subst hdz
        exact ⟨q, ⟨Ne.symm hne, hzq, fun e he hqe => hd.2.2 e he hqe⟩, dom_self hzq.reach⟩
      · have hzd : Dom G r z d := hd.2.2 z (Ne.symm hne) hzq
        have hcnt := sdomCnt_idom hd
        obtain ⟨c, hc, hcd⟩ := ih (sdomCnt G r d) (by omega) d rfl hzd hdz
        exact ⟨c, hc, dom_trans hcd hd.2.1⟩
  exact main _ q rfl hzq hne

/-- A vertex lies below at most one child of `z`. -/
theorem kid_unique {c1 c2 : Fin n} (h1 : IDom G r z c1) (h2 : IDom G r z c2) (a1 : Dom G r c1 q)
    (a2 : Dom G r c2 q) : c1 = c2 := by
  by_cases e : c1 = c2
  · exact e
  · exfalso
    rcases dom_total a1 a2 with h | h
    · -- `c1` dominates `c2`, so `c1` dominates `z`
      have : Dom G r c1 z := h2.2.2 c1 e h
      exact h1.1 (dom_antisymm this h1.2.1).symm
    · have : Dom G r c2 z := h1.2.2 c2 (Ne.symm e) h
      exact h2.1 (dom_antisymm this h2.2.1).symm

/-- The head `y` of the deleted edge is not strictly below a child `c` of its immediate dominator `z`. -/
theorem kid_hy (hy : IDom G r z y) (hk : IDom G r z c) : ¬ (Dom G r c y ∧ y ≠ c) := by
  intro ⟨h1, h2⟩
  have : Dom G r c z := hy.2.2 c (Ne.symm h2) h1
  exact hk.1 (dom_antisymm this hk.2.1).symm

/-- **Static part.**  If every child of `z` that dominates nothing in the affected set keeps its
dominators (`hcov`), then a vertex that is not below an affected child keeps its dominators. -/
theorem dom_static {Aff : Fin n → Prop} (hy : IDom G r z y) (hy' : Reach (G.del x y) r y)
    (hcov : ∀ c, IDom G r z c → ¬ Aff c → ∀ d, Dom (G.del x y) r d c ↔ Dom G r d c)
    (hq : Reach G r q) (hns : ∀ c, Aff c → IDom G r z c → ¬ Dom G r c q) :
    Dom (G.del x y) r d q ↔ Dom G r d q := by
  by_cases hs : Dom G r z q ∧ q ≠ z
  · obtain ⟨c0, hk, hc0q⟩ := exists_kid hs.1 hs.2
    have hnA : ¬ Aff c0 := fun h => hns c0 h hk hc0q
    have hr' : Reach (G.del x y) r q := reach_del hy' hq
    rw [dom_sub (kid_hy hy hk) hc0q hr', hcov c0 hk hnA d]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact dom_trans h hc0q
      · exact h
    · intro h
      rcases dom_total hc0q h with h1 | h1
      · exact Or.inr ⟨h1, h⟩
      · exact Or.inl h1
  · exact dom_del_loc hy.2.1 hy.1 hy' hs hq

end

end Dom
