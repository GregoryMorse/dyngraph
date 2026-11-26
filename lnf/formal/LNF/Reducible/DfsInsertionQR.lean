module

public import LNF.Reducible.DfsInsertionQI
import LNF.Reducible.DfsInsertionParRel

public section

/-! `QR`: provenance of every parent edge `v -> w`: the old parent, a pull by the graph frame `w`
    (then `b v` is below `chi`), or a re-hang of the old child of a graph frame to the root. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

@[expose] def QR (c : Cfg W) (par0 : W → Option W) (b : W → Nat) (q : PState W) : Prop :=
  ∀ v w, q.par v = some w → par0 v = some w ∨
    (b v ≤ q.s.chi ∧ v ∈ q.s.gs ∧ w ∈ q.s.gs ∧ w ∈ q.s.vis) ∨
    (w = c.root ∧ ∃ g ∈ q.s.gs, par0 v = some g)

theorem qr_pull (c : Cfg W) (par0 : W → Option W) (a b : W → Nat) (q : PState W) (u v : W)
    (hug : u ∈ q.s.gs) (huv : u ∈ q.s.vis) (hS : St a b q) (hv : v ∉ q.s.vis)
    (h : QR c par0 b q) : QR c par0 b (pull q u v) := by
  intro x w m
  have m2 : setPar q.par v u x = some w := m
  unfold setPar at m2
  by_cases e : x = v
  · rw [if_pos e] at m2
    have hw : w = u := (Option.some.inj m2).symm
    right; left
    refine ⟨?_, ?_, ?_, ?_⟩
    · show b x ≤ max q.s.chi (q.s.post v)
      rw [e, (hS v hv).2]; exact Nat.le_max_right _ _
    · show x ∈ v :: q.s.gs
      rw [e]; exact List.mem_cons_self
    · show w ∈ v :: q.s.gs
      rw [hw]; exact List.mem_cons_of_mem _ hug
    · show w ∈ q.s.vis
      rw [hw]; exact huv
  · rw [if_neg e] at m2
    rcases h x w m2 with r | ⟨r1, r2, r3, r4⟩ | ⟨r1, g, mg, r2⟩
    · exact Or.inl r
    · right; left
      exact ⟨Nat.le_trans r1 (Nat.le_max_left _ _), List.mem_cons_of_mem _ r2,
        List.mem_cons_of_mem _ r3, r4⟩
    · right; right
      exact ⟨r1, g, List.mem_cons_of_mem _ mg, r2⟩

theorem qr_enter (c : Cfg W) (par0 : W → Option W) (b : W → Nat) (p : PState W) (u : W)
    (h : QR c par0 b p) : QR c par0 b (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
  intro v w m
  rcases h v w m with r | ⟨r1, r2, r3, r4⟩ | ⟨r1, g, mg, r2⟩
  · exact Or.inl r
  · right; left
    refine ⟨?_, ?_, ?_, ?_⟩
    · show b v ≤ (enterStep c.t u p.s).chi
      rw [enterStep_chi]; exact r1
    · show v ∈ (enterStep c.t u p.s).gs
      rw [enterStep_gs]; exact r2
    · show w ∈ (enterStep c.t u p.s).gs
      rw [enterStep_gs]; exact r3
    · exact enterStep_vis c.t u p.s w r4
  · right; right
    refine ⟨r1, g, ?_, r2⟩
    show g ∈ (enterStep c.t u p.s).gs
    rw [enterStep_gs]; exact mg

theorem childStep_qr (c : Cfg W) (par0 : W → Option W) (a b : W → Nat)
    (rec : W → PState W → PState W)
    (hrec : ∀ v q, Good c.c0 q → St a b q → QR c par0 b q → v ∉ q.s.vis →
      QR c par0 b (rec v q) ∧ Rel c.c0 q (rec v q))
    (g : Bool) (u v : W) (q : PState W) (hG : Good c.c0 q) (hS : St a b q)
    (h : QR c par0 b q) (hu : g = true → u ∈ q.s.gs ∧ u ∈ q.s.vis) :
    QR c par0 b (childStep c rec g u v q) ∧ Rel c.c0 q (childStep c rec g u v q) := by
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
        (qr_pull c par0 a b q u v (hu rfl).1 (hu rfl).2 hS hnv h) hnv
      exact ⟨h1, rel_trans _ _ _ _ rp r1⟩
    · rw [childStep_skip c rec u v q hc]
      exact ⟨h, rel_refl _ _ hG⟩

theorem fold_qr (c : Cfg W) (par0 : W → Option W) (a b : W → Nat) (f : W → PState W → PState W)
    (hf : ∀ v q, Good c.c0 q → St a b q → QR c par0 b q → v ∉ q.s.vis →
      QR c par0 b (f v q) ∧ Rel c.c0 q (f v q))
    (hprel : ∀ v q, PRel c.root q (f v q))
    (g : Bool) (u : W) (kids : List W) :
    ∀ acc : PState W, Good c.c0 acc → St a b acc → QR c par0 b acc →
      (g = true → u ∈ acc.s.gs ∧ u ∈ acc.s.vis) →
      QR c par0 b (kids.foldl (fun q v => childStep c f g u v q) acc) ∧
        Rel c.c0 acc (kids.foldl (fun q v => childStep c f g u v q) acc) := by
  induction kids with
  | nil => intro acc hG _ h _; exact ⟨h, rel_refl _ _ hG⟩
  | cons v rest ih =>
    intro acc hG hS h hu
    simp only [List.foldl_cons]
    obtain ⟨h1, r1⟩ := childStep_qr c par0 a b f hf g u v acc hG hS h hu
    have pr := childStep_prel c f hprel g u v acc
    obtain ⟨h2, r2⟩ := ih _ r1.1 (st_rel hS r1) h1
      (fun e => ⟨pr.1 u (hu e).1, r1.2.1 u (hu e).2⟩)
    exact ⟨h2, rel_trans _ _ _ _ r1 r2⟩

theorem visit_qr (c : Cfg W) (par0 : W → Option W) (a b : W → Nat) :
    ∀ (n : Nat) (u : W) (p : PState W), Good c.c0 p → St a b p → QR c par0 b p →
    u ∉ p.s.vis → QR c par0 b (visit c n u p) ∧ Rel c.c0 p (visit c n u p) := by
  intro n
  induction n with
  | zero => intro u p hG _ h _; exact ⟨h, rel_refl _ _ hG⟩
  | succ n ih =>
    intro u p hG hS h hu
    refine ⟨?_, visit_rel c (n + 1) u p hG hu⟩
    have e1 := enter_rel c p u hG hu
    have hS1 : St a b (⟨enterStep c.t u p.s, p.par⟩ : PState W) := st_rel hS e1
    have hQ1 := qr_enter c par0 b p u h
    have pexit : ∀ q : PState W, QR c par0 b q →
        QR c par0 b (⟨exitStep u q.s, q.par⟩ : PState W) := by
      intro q hq v w m
      rcases hq v w m with r | ⟨r1, r2, r3, r4⟩ | ⟨r1, g, mg, r2⟩
      · exact Or.inl r
      · right; left
        refine ⟨?_, ?_, ?_, ?_⟩
        · show b v ≤ (exitStep u q.s).chi
          rw [exitStep_chi]; exact r1
        · show v ∈ (exitStep u q.s).gs
          rw [exitStep_gs]; exact r2
        · show w ∈ (exitStep u q.s).gs
          rw [exitStep_gs]; exact r3
        · show w ∈ (exitStep u q.s).vis
          rw [exitStep_vis]; exact r4
      · right; right
        refine ⟨r1, g, ?_, r2⟩
        show g ∈ (exitStep u q.s).gs
        rw [exitStep_gs]; exact mg
    simp only [visit]
    split
    · rename_i hg
      have hug : u ∈ p.s.gs := by
        have := of_decide_eq_true hg
        rwa [enterStep_gs] at this
      have hQ2 : QR c par0 b (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) := by
        intro v w m
        have m2 : clearKids c.root p.par u v = some w := m
        unfold clearKids at m2
        by_cases e : p.par v = some u
        · rw [if_pos e] at m2
          have hw : w = c.root := (Option.some.inj m2).symm
          rcases h v u e with r | ⟨_, _, _, r4⟩ | ⟨r1, g, mg, r2⟩
          · right; right
            refine ⟨hw, u, ?_, r⟩
            show u ∈ (enterStep c.t u p.s).gs
            rw [enterStep_gs]; exact hug
          · exact absurd r4 hu
          · right; right
            refine ⟨hw, g, ?_, r2⟩
            show g ∈ (enterStep c.t u p.s).gs
            rw [enterStep_gs]; exact mg
        · rw [if_neg e] at m2
          exact hQ1 v w m2
      exact pexit _ (fold_qr c par0 a b (visit c n)
        (fun v q hG' hS' hq hv => ih v q hG' hS' hq hv) (fun v q => visit_prel c n v q) _ u
        (c.gsucc u) (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) e1.1 hS1 hQ2
        (fun _ => ⟨by show u ∈ (enterStep c.t u p.s).gs; rw [enterStep_gs]; exact hug,
          enterStep_visited c.t u p.s⟩)).1
    · rename_i hg
      exact pexit _ (fold_qr c par0 a b (visit c n)
        (fun v q hG' hS' hq hv => ih v q hG' hS' hq hv) (fun v q => visit_prel c n v q) _ u
        (kidsOf c.vs (enterStep c.t u p.s).pre p.par u) _ e1.1 hS1 hQ1
        (fun e => by simp at e; exact absurd (by simpa using e) hg)).1

end LNF.Reducible.DfsIns
