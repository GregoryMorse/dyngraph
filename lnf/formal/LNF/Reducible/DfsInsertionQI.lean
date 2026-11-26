module

public import LNF.Reducible.DfsInsertionNestV

public section

/-! The provenance invariant `QI`: a parent edge `v -> w` is the virtual root, an old nesting
    (`b v < b w`), or `v` is covered by the post-window (`b v <= chi`). -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

@[expose] def QI (root : W) (b : W → Nat) (q : PState W) : Prop :=
  ∀ v w, q.par v = some w → w = root ∨ b v < b w ∨ b v ≤ q.s.chi

theorem qi_pull (c : Cfg W) (a b : W → Nat) (q : PState W) (u v : W) (hS : St a b q)
    (hv : v ∉ q.s.vis) (h : QI c.root b q) : QI c.root b (pull q u v) := by
  intro x w m
  have m2 : setPar q.par v u x = some w := m
  unfold setPar at m2
  by_cases e : x = v
  · right; right
    show b x ≤ max q.s.chi (q.s.post v)
    rw [e, (hS v hv).2]
    exact Nat.le_max_right _ _
  · rw [if_neg e] at m2
    rcases h x w m2 with r | r | r
    · exact Or.inl r
    · exact Or.inr (Or.inl r)
    · exact Or.inr (Or.inr (Nat.le_trans r (Nat.le_max_left _ _)))

theorem childStep_qi (c : Cfg W) (a b : W → Nat) (rec : W → PState W → PState W)
    (hrec : ∀ v q, Good c.c0 q → St a b q → QI c.root b q → v ∉ q.s.vis →
      QI c.root b (rec v q) ∧ Rel c.c0 q (rec v q))
    (g : Bool) (u v : W) (q : PState W) (hG : Good c.c0 q) (hS : St a b q)
    (h : QI c.root b q) :
    QI c.root b (childStep c rec g u v q) ∧ Rel c.c0 q (childStep c rec g u v q) := by
  cases g with
  | false =>
    by_cases hc : (overlap c q.s v && decide (v ∉ q.s.vis)) = true
    · have hnv : v ∉ q.s.vis := by simpa using (Bool.and_eq_true_iff.mp hc).2
      rw [childStep_tree_call c rec u v q hc]
      exact hrec v q hG hS h hnv
    · rw [childStep_tree_skip c rec u v q hc]
      exact ⟨h, rel_refl _ _ hG⟩
  | true =>
    by_cases hc : (overlap c q.s v && !subsetCi c q.s v && decide (v ∉ q.s.vis)) = true
    · have hnv : v ∉ q.s.vis := by simpa using (Bool.and_eq_true_iff.mp hc).2
      rw [childStep_pull c rec u v q hc]
      have rp := pull_rel c q u v hG
      obtain ⟨h1, r1⟩ := hrec v (pull q u v) rp.1 (st_rel hS rp)
        (qi_pull c a b q u v hS hnv h) hnv
      exact ⟨h1, rel_trans _ _ _ _ rp r1⟩
    · rw [childStep_skip c rec u v q hc]
      exact ⟨h, rel_refl _ _ hG⟩

theorem fold_qi (c : Cfg W) (a b : W → Nat) (f : W → PState W → PState W)
    (hf : ∀ v q, Good c.c0 q → St a b q → QI c.root b q → v ∉ q.s.vis →
      QI c.root b (f v q) ∧ Rel c.c0 q (f v q))
    (g : Bool) (u : W) (kids : List W) :
    ∀ acc : PState W, Good c.c0 acc → St a b acc → QI c.root b acc →
      QI c.root b (kids.foldl (fun q v => childStep c f g u v q) acc) ∧
        Rel c.c0 acc (kids.foldl (fun q v => childStep c f g u v q) acc) := by
  induction kids with
  | nil => intro acc hG _ h; exact ⟨h, rel_refl _ _ hG⟩
  | cons v rest ih =>
    intro acc hG hS h
    simp only [List.foldl_cons]
    obtain ⟨h1, r1⟩ := childStep_qi c a b f hf g u v acc hG hS h
    obtain ⟨h2, r2⟩ := ih _ r1.1 (st_rel hS r1) h1
    exact ⟨h2, rel_trans _ _ _ _ r1 r2⟩

theorem visit_qi (c : Cfg W) (a b : W → Nat) : ∀ (n : Nat) (u : W) (p : PState W),
    Good c.c0 p → St a b p → QI c.root b p → u ∉ p.s.vis →
    QI c.root b (visit c n u p) ∧ Rel c.c0 p (visit c n u p) := by
  intro n
  induction n with
  | zero => intro u p hG _ h _; exact ⟨h, rel_refl _ _ hG⟩
  | succ n ih =>
    intro u p hG hS h hu
    refine ⟨?_, visit_rel c (n + 1) u p hG hu⟩
    have e1 := enter_rel c p u hG hu
    have hS1 : St a b (⟨enterStep c.t u p.s, p.par⟩ : PState W) := st_rel hS e1
    have hQ1 : QI c.root b (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
      intro v w m
      have := h v w m
      show w = c.root ∨ b v < b w ∨ b v ≤ (enterStep c.t u p.s).chi
      rw [enterStep_chi]; exact this
    have pexit : ∀ q : PState W, QI c.root b q →
        QI c.root b (⟨exitStep u q.s, q.par⟩ : PState W) := by
      intro q hq v w m
      have := hq v w m
      show w = c.root ∨ b v < b w ∨ b v ≤ (exitStep u q.s).chi
      rw [exitStep_chi]; exact this
    simp only [visit]
    split
    · have hQ2 : QI c.root b (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) := by
        intro v w m
        have m2 : clearKids c.root p.par u v = some w := m
        unfold clearKids at m2
        by_cases e : p.par v = some u
        · rw [if_pos e] at m2
          exact Or.inl (Option.some.inj m2).symm
        · rw [if_neg e] at m2
          exact hQ1 v w m2
      exact pexit _ (fold_qi c a b (visit c n)
        (fun v q hG' hS' hq hv => ih v q hG' hS' hq hv) _ u (c.gsucc u)
        (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) e1.1 hS1 hQ2).1
    · exact pexit _ (fold_qi c a b (visit c n)
        (fun v q hG' hS' hq hv => ih v q hG' hS' hq hv) _ u
        (kidsOf c.vs (enterStep c.t u p.s).pre p.par u) _ e1.1 hS1 hQ1).1

end LNF.Reducible.DfsIns
