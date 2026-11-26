module

public import LNF.Reducible.DfsInsertionQI

public section

/-! `GsG`: every graph-frame vertex starts at or after `c0` and ends inside the post-window.
    Preserved by phase-2 calls (once every proper ancestor of `y` is visited). -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

@[expose] def GsG (c : Cfg W) (a b : W → Nat) (q : PState W) : Prop :=
  ∀ g ∈ q.s.gs, c.c0 ≤ a g ∧ b g ≤ q.s.chi

theorem gsg_pull (c : Cfg W) (a b : W → Nat) (q : PState W) (u v : W) (h : GsG c a b q)
    (hS : St a b q) (hv : v ∉ q.s.vis) (hc0 : c.c0 ≤ a v) : GsG c a b (pull q u v) := by
  intro g mg
  have mg' : g ∈ v :: q.s.gs := mg
  rcases List.mem_cons.mp mg' with e | m
  · rw [e]
    refine ⟨hc0, ?_⟩
    show b v ≤ max q.s.chi (q.s.post v)
    rw [(hS v hv).2]
    exact Nat.le_max_right _ _
  · have := h g m
    exact ⟨this.1, Nat.le_trans this.2 (Nat.le_max_left _ _)⟩

theorem childStep_gsg (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (rec : W → PState W → PState W)
    (hrec : ∀ v q, Good c.c0 q → St a b q → AncVis par0 y q → GsG c a b q → v ∉ q.s.vis →
      GsG c a b (rec v q) ∧ Rel c.c0 q (rec v q))
    (g : Bool) (u v : W) (q : PState W) (hG : Good c.c0 q) (hS : St a b q)
    (hA : AncVis par0 y q) (h : GsG c a b q) :
    GsG c a b (childStep c rec g u v q) ∧ Rel c.c0 q (childStep c rec g u v q) := by
  cases g with
  | false =>
    by_cases hc : (overlap c q.s v && decide (v ∉ q.s.vis)) = true
    · have hnv : v ∉ q.s.vis := by simpa using (Bool.and_eq_true_iff.mp hc).2
      rw [childStep_tree_call c rec u v q hc]
      exact hrec v q hG hS hA h hnv
    · rw [childStep_tree_skip c rec u v q hc]
      exact ⟨h, rel_refl _ _ hG⟩
  | true =>
    by_cases hc : (overlap c q.s v && !subsetCi c q.s v && decide (v ∉ q.s.vis)) = true
    · have hnv : v ∉ q.s.vis := by simpa using (Bool.and_eq_true_iff.mp hc).2
      have hov : overlap c q.s v = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1
      rw [childStep_pull c rec u v q hc]
      have rp := pull_rel c q u v hG
      have hc0 := called_stamped2 c a b par0 x y r C ancx q hS hA v hnv hov
      obtain ⟨h1, r1⟩ := hrec v (pull q u v) rp.1 (st_rel hS rp) (fun w h1 h2 => hA w h1 h2)
        (gsg_pull c a b q u v h hS hnv hc0) hnv
      exact ⟨h1, rel_trans _ _ _ _ rp r1⟩
    · rw [childStep_skip c rec u v q hc]
      exact ⟨h, rel_refl _ _ hG⟩

theorem fold_gsg (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (f : W → PState W → PState W)
    (hf : ∀ v q, Good c.c0 q → St a b q → AncVis par0 y q → GsG c a b q → v ∉ q.s.vis →
      GsG c a b (f v q) ∧ Rel c.c0 q (f v q))
    (g : Bool) (u : W) (kids : List W) :
    ∀ acc : PState W, Good c.c0 acc → St a b acc → AncVis par0 y acc → GsG c a b acc →
      GsG c a b (kids.foldl (fun q v => childStep c f g u v q) acc) ∧
        Rel c.c0 acc (kids.foldl (fun q v => childStep c f g u v q) acc) := by
  induction kids with
  | nil => intro acc hG _ _ h; exact ⟨h, rel_refl _ _ hG⟩
  | cons v rest ih =>
    intro acc hG hS hA h
    simp only [List.foldl_cons]
    obtain ⟨h1, r1⟩ := childStep_gsg c a b par0 x y r C ancx f hf g u v acc hG hS hA h
    obtain ⟨h2, r2⟩ := ih _ r1.1 (st_rel hS r1) (fun w h3 h4 => r1.2.1 w (hA w h3 h4)) h1
    exact ⟨h2, rel_trans _ _ _ _ r1 r2⟩

theorem visit_gsg (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x) :
    ∀ (n : Nat) (u : W) (p : PState W), Good c.c0 p → St a b p → AncVis par0 y p →
    GsG c a b p → u ∉ p.s.vis →
    GsG c a b (visit c n u p) ∧ Rel c.c0 p (visit c n u p) := by
  intro n
  induction n with
  | zero => intro u p hG _ _ h _; exact ⟨h, rel_refl _ _ hG⟩
  | succ n ih =>
    intro u p hG hS hA h hu
    refine ⟨?_, visit_rel c (n + 1) u p hG hu⟩
    have e1 := enter_rel c p u hG hu
    have hS1 : St a b (⟨enterStep c.t u p.s, p.par⟩ : PState W) := st_rel hS e1
    have hA1 : AncVis par0 y (⟨enterStep c.t u p.s, p.par⟩ : PState W) :=
      fun w h1 h2 => e1.2.1 w (hA w h1 h2)
    have hQ1 : GsG c a b (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
      intro g mg
      have mg' : g ∈ p.s.gs := by
        have : g ∈ (enterStep c.t u p.s).gs := mg
        rwa [enterStep_gs] at this
      have := h g mg'
      refine ⟨this.1, ?_⟩
      show b g ≤ (enterStep c.t u p.s).chi
      rw [enterStep_chi]; exact this.2
    have pexit : ∀ q : PState W, GsG c a b q →
        GsG c a b (⟨exitStep u q.s, q.par⟩ : PState W) := by
      intro q hq g mg
      have mg' : g ∈ q.s.gs := by
        have : g ∈ (exitStep u q.s).gs := mg
        rwa [exitStep_gs] at this
      have := hq g mg'
      refine ⟨this.1, ?_⟩
      show b g ≤ (exitStep u q.s).chi
      rw [exitStep_chi]; exact this.2
    simp only [visit]
    split
    · exact pexit _ (fold_gsg c a b par0 x y r C ancx (visit c n)
        (fun v q hG' hS' hA' hq hv => ih v q hG' hS' hA' hq hv) _ u (c.gsucc u)
        (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) e1.1 hS1 hA1 hQ1).1
    · exact pexit _ (fold_gsg c a b par0 x y r C ancx (visit c n)
        (fun v q hG' hS' hA' hq hv => ih v q hG' hS' hA' hq hv) _ u
        (kidsOf c.vs (enterStep c.t u p.s).pre p.par u) _ e1.1 hS1 hA1 hQ1).1

end LNF.Reducible.DfsIns
