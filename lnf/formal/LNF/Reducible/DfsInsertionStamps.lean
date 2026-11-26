module

public import LNF.Reducible.DfsInsertionDescent

public section

/-! Stamping rules of the insertion model.  Once `y` has been entered and stamped `c0`, an
    entered vertex is pre-stamped exactly when its old `pre` is at least `c0`. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

@[expose] def PreInv (c0 : Nat) (a : W → Nat) (y : W) (p : PState W) : Prop :=
  Good c0 p ∧ (∀ v, v ∉ p.s.vis → p.s.pre v = a v) ∧ y ∈ p.s.vis ∧ p.s.pre y = c0

@[expose] def PreR (c0 : Nat) (a : W → Nat) (s q : IState W) : Prop :=
  ∀ z ∈ q.vis, z ∉ s.vis → ((z, false) ∈ q.log ↔ c0 ≤ a z)

theorem rel_log_iff {c0 : Nat} {p q : PState W} (r : Rel c0 p q) (e : W × Bool)
    (he : e.1 ∈ p.s.vis) : e ∈ q.s.log ↔ e ∈ p.s.log := by
  constructor
  · intro m
    by_cases m' : e ∈ p.s.log
    · exact m'
    · exact absurd he (r.2.2.2.1 e m m')
  · exact r.2.2.1 e

theorem preinv_rel {c0 : Nat} {a : W → Nat} {y : W} {p q : PState W} (h : PreInv c0 a y p)
    (r : Rel c0 p q) : PreInv c0 a y q := by
  obtain ⟨g, st, hy, hp⟩ := h
  refine ⟨r.1, ?_, r.2.1 y hy, ?_⟩
  · intro v nv
    have := frame_unvisited c0 p q r v nv
    rw [this.1]
    exact st v (fun m => nv (r.2.1 v m))
  · have := r.2.2.2.2.2.1 y (fun m => by
      by_cases m' : (y, false) ∈ p.s.log
      · exact m'
      · exact absurd hy (r.2.2.2.1 _ m m'))
    rw [this]; exact hp

theorem prer_trans {c0 : Nat} {a : W → Nat} {p q r : PState W} (rq : Rel c0 q r)
    (h1 : PreR c0 a p.s q.s) (h2 : PreR c0 a q.s r.s) : PreR c0 a p.s r.s := by
  intro z mz nz
  by_cases hz : z ∈ q.s.vis
  · rw [rel_log_iff rq (z, false) hz]
    exact h1 z hz nz
  · exact h2 z mz hz

theorem prer_enter (c : Cfg W) (a : W → Nat) (y : W) (ht : c.t = y) (u : W) (p : PState W)
    (h : PreInv c.c0 a y p) (hu : u ∉ p.s.vis) :
    PreR c.c0 a p.s (enterStep c.t u p.s) := by
  intro z mz nz
  rcases enterStep_vis_sub c.t u p.s z mz with e | e
  · rw [e]
    obtain ⟨g, st, hy, hp⟩ := h
    have hu' := st u hu
    have nf : (u, false) ∉ p.s.log := fun m => hu (g.1.preVis u m)
    unfold enterStep
    rw [ht, hp, hu']
    by_cases hc : c.c0 ≤ a u
    · simp [hc]
    · simp [hc, nf]
  · exact absurd e nz

theorem fold_inv (c : Cfg W) (f : W → PState W → PState W) (g : Bool) (u : W)
    (P : PState W → Prop) (step : ∀ v q, P q → P (childStep c f g u v q)) (kids : List W) :
    ∀ acc, P acc → P (kids.foldl (fun q v => childStep c f g u v q) acc) := by
  induction kids with
  | nil => intro acc h; exact h
  | cons v rest ih =>
    intro acc h
    exact ih _ (step v acc h)

theorem exit_log_false (u z : W) (s : IState W) :
    (z, false) ∈ (exitStep u s).log ↔ (z, false) ∈ s.log := by
  constructor
  · intro m
    rcases exitStep_log u s _ m with m | m
    · exact m
    · simp at m
  · exact exitStep_log_sup u s _

/-- stamping rule: once `y` is in with `pre y = c0`, an entered vertex is pre-stamped iff its
    old `pre` is at least `c0` -/
theorem visit_pre_rule (c : Cfg W) (a : W → Nat) (y : W) (ht : c.t = y) :
    ∀ (n : Nat) (u : W) (p : PState W), PreInv c.c0 a y p → u ∉ p.s.vis →
      PreR c.c0 a p.s (visit c n u p).s := by
  intro n
  induction n with
  | zero => intro u p _ _ z mz nz; exact absurd mz nz
  | succ n ih =>
    intro u p hp hu
    have e1 := enter_rel c p u hp.1 hu
    have hp1 : PreInv c.c0 a y (⟨enterStep c.t u p.s, p.par⟩ : PState W) := preinv_rel hp e1
    have pe := prer_enter c a y ht u p hp hu
    -- the child loop
    have step : ∀ (g : Bool) (p2 : PState W), p2.s = (enterStep c.t u p.s) →
        ∀ (v : W) (q : PState W), (Rel c.c0 p2 q ∧ PreInv c.c0 a y q ∧ PreR c.c0 a p2.s q.s) →
        (Rel c.c0 p2 (childStep c (visit c n) g u v q) ∧
          PreInv c.c0 a y (childStep c (visit c n) g u v q) ∧
          PreR c.c0 a p2.s (childStep c (visit c n) g u v q).s) := by
      intro g p2 hs2 v q ⟨r, pi, pr⟩
      have rc := childStep_rel c (visit c n) (fun w q' hq' hw => visit_rel c n w q' hq' hw) g u v q r.1
      refine ⟨rel_trans _ _ _ _ r rc, preinv_rel pi rc, ?_⟩
      unfold childStep
      cases g
      · simp only [Bool.false_eq_true, ite_false]
        by_cases hc : (overlap c q.s v && decide (v ∉ q.s.vis)) = true
        · rw [if_pos hc]
          have hv : v ∉ q.s.vis := by simpa using (Bool.and_eq_true_iff.mp hc).2
          have r2 := visit_rel c n v q r.1 hv
          have pr2 := ih v q pi hv
          exact prer_trans (p := p2) (q := q) r2 pr pr2
        · rw [if_neg hc]; exact pr
      · simp only [ite_true]
        by_cases hc : (overlap c q.s v && !subsetCi c q.s v && decide (v ∉ q.s.vis)) = true
        · rw [if_pos hc]
          have hv : v ∉ q.s.vis := by simpa using (Bool.and_eq_true_iff.mp hc).2
          have hq' : Good c.c0 (pull q u v) := pull_good c q u v r.1
          have rq' : Rel c.c0 q (pull q u v) := pull_rel c q u v r.1
          have pi' : PreInv c.c0 a y (pull q u v) := preinv_rel pi rq'
          have r2 := visit_rel c n v (pull q u v) hq' hv
          have pr2 := ih v (pull q u v) pi' hv
          exact prer_trans (p := p2) (q := q) (r := visit c n v (pull q u v))
            (rel_trans _ _ _ _ rq' r2) pr pr2
        · rw [if_neg hc]; exact pr
    have final : ∀ (g : Bool) (p2 : PState W) (kids : List W), p2.s = enterStep c.t u p.s →
        PreR c.c0 a p.s
          (exitStep u (kids.foldl (fun q v => childStep c (visit c n) g u v q) p2).s) := by
      intro g p2 kids hs2
      have r2 : Rel c.c0 p p2 := by
        obtain ⟨a1, b1, c1, d1, e', f', g'⟩ := e1
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · unfold Good; rw [hs2]; exact a1
        · rw [hs2]; exact b1
        · rw [hs2]; exact c1
        · rw [hs2]; exact d1
        · rw [hs2]; exact e'
        · rw [hs2]; exact f'
        · rw [hs2]; exact g'
      have p2good : Good c.c0 p2 := r2.1
      have hp2 : PreInv c.c0 a y p2 := preinv_rel hp r2
      have F := fold_inv c (visit c n) g u
        (fun q => Rel c.c0 p2 q ∧ PreInv c.c0 a y q ∧ PreR c.c0 a p2.s q.s)
        (fun v q hq => step g p2 hs2 v q hq) kids p2
        ⟨rel_refl _ _ p2good, hp2, fun z mz nz => absurd mz nz⟩
      have pe2 : PreR c.c0 a p.s p2.s := by rw [hs2]; exact pe
      have pr3 := prer_trans (p := p) (q := p2) F.1 pe2 F.2.2
      intro z mz nz
      have mz' : z ∈ (kids.foldl (fun q v => childStep c (visit c n) g u v q) p2).s.vis := by
        rwa [exitStep_vis] at mz
      rw [exit_log_false]
      exact pr3 z mz' nz
    simp only [visit]
    split <;> exact final _ _ _ rfl

/-! ## Post-stamping rule in phase 2 -/

@[expose] def PostInv (c0 : Nat) (b : W → Nat) (p : PState W) : Prop :=
  Good c0 p ∧ (∀ v, v ∉ p.s.vis → p.s.post v = b v)

def PostR (b : W → Nat) (chi0 : Nat) (s q : IState W) : Prop :=
  ∀ z ∈ q.vis, z ∉ s.vis → ((z, true) ∈ q.log ↔ b z ≤ chi0)

theorem postinv_rel {c0 : Nat} {b : W → Nat} {p q : PState W} (h : PostInv c0 b p)
    (r : Rel c0 p q) : PostInv c0 b q := by
  refine ⟨r.1, ?_⟩
  intro v nv
  have := frame_unvisited c0 p q r v nv
  rw [this.2]
  exact h.2 v (fun m => nv (r.2.1 v m))

theorem postr_trans {c0 : Nat} {b : W → Nat} {chi0 : Nat} {p q r : PState W}
    (rq : Rel c0 q r) (h1 : PostR b chi0 p.s q.s) (h2 : PostR b chi0 q.s r.s) :
    PostR b chi0 p.s r.s := by
  intro z mz nz
  by_cases hz : z ∈ q.s.vis
  · rw [rel_log_iff rq (z, true) hz]
    exact h1 z hz nz
  · exact h2 z mz hz

theorem exit_log_other (u z : W) (hz : z ≠ u) (s : IState W) :
    (z, true) ∈ (exitStep u s).log ↔ (z, true) ∈ s.log := by
  constructor
  · intro m
    rcases exitStep_log u s _ m with m | m
    · exact m
    · exact absurd (Prod.mk.inj m).1 hz
  · exact exitStep_log_sup u s _

/-- Phase 2: with `gs` visited (so `chi` is fixed), an entered vertex is post-stamped iff its old
    `post` is at most `chi`. -/
theorem visit_post_rule (c : Cfg W) (b : W → Nat) :
    ∀ (n : Nat) (u : W) (p : PState W), PostInv c.c0 b p → GsVis p → u ∉ p.s.vis →
      PostR b p.s.chi p.s (visit c n u p).s := by
  intro n
  induction n with
  | zero => intro u p _ _ _ z mz nz; exact absurd mz nz
  | succ n ih =>
    intro u p hp hG hu
    have e1 := enter_rel c p u hp.1 hu
    have hng : u ∉ p.s.gs := fun m => hu (hG u m)
    have hgf : decide (u ∈ p.s.gs) = false := decide_eq_false hng
    have hG1 : GsVis (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
      intro g m
      have m' : g ∈ p.s.gs := by rw [← enterStep_gs c.t u p.s]; exact m
      exact enterStep_vis c.t u p.s g (hG g m')
    have hp1 : PostInv c.c0 b (⟨enterStep c.t u p.s, p.par⟩ : PState W) := postinv_rel hp e1
    have hu1 : u ∈ (enterStep c.t u p.s).vis := enterStep_visited c.t u p.s
    -- loop invariant
    have step : ∀ (v : W) (q : PState W),
        (Rel c.c0 ⟨enterStep c.t u p.s, p.par⟩ q ∧ PostInv c.c0 b q ∧ GsVis q ∧
          q.s.chi = p.s.chi ∧ PostR b p.s.chi (enterStep c.t u p.s) q.s) →
        (Rel c.c0 ⟨enterStep c.t u p.s, p.par⟩ (childStep c (visit c n) false u v q) ∧
          PostInv c.c0 b (childStep c (visit c n) false u v q) ∧
          GsVis (childStep c (visit c n) false u v q) ∧
          (childStep c (visit c n) false u v q).s.chi = p.s.chi ∧
          PostR b p.s.chi (enterStep c.t u p.s) (childStep c (visit c n) false u v q).s) := by
      intro v q ⟨r, pi, gv, hc, pr⟩
      have rc := childStep_rel c (visit c n) (fun w q' hq' hw => visit_rel c n w q' hq' hw)
        false u v q r.1
      unfold childStep
      simp only [Bool.false_eq_true, ite_false]
      by_cases hcn : (overlap c q.s v && decide (v ∉ q.s.vis)) = true
      · rw [if_pos hcn]
        have hv : v ∉ q.s.vis := by simpa using (Bool.and_eq_true_iff.mp hcn).2
        have r2 := visit_rel c n v q r.1 hv
        obtain ⟨s1, s2, _⟩ := visit_tree_stable c n v q gv hv
        have pr2 := ih v q pi gv hv
        refine ⟨rel_trans _ _ _ _ r r2, postinv_rel pi r2, ?_, by rw [s1]; exact hc, ?_⟩
        · intro g m
          rw [s2] at m
          exact visit_vis_mono c n v q g (gv g m)
        · rw [hc] at pr2
          exact postr_trans (p := (⟨enterStep c.t u p.s, p.par⟩ : PState W)) (q := q) r2 pr pr2
      · rw [if_neg hcn]
        exact ⟨r, pi, gv, hc, pr⟩
    have F := fold_inv c (visit c n) false u
      (fun q => Rel c.c0 ⟨enterStep c.t u p.s, p.par⟩ q ∧ PostInv c.c0 b q ∧ GsVis q ∧
        q.s.chi = p.s.chi ∧ PostR b p.s.chi (enterStep c.t u p.s) q.s)
      (fun v q hq => step v q hq)
      (kidsOf c.vs (enterStep c.t u p.s).pre p.par u) ⟨enterStep c.t u p.s, p.par⟩
      ⟨rel_refl _ _ e1.1, hp1, hG1, enterStep_chi c.t u p.s, fun z mz nz => absurd mz nz⟩
    obtain ⟨r3, pi3, gv3, hc3, pr3⟩ := F
    generalize hp3 : List.foldl (fun q v => childStep c (visit c n) false u v q)
      (⟨enterStep c.t u p.s, p.par⟩ : PState W) (kidsOf c.vs (enterStep c.t u p.s).pre p.par u) = p3
      at r3 pi3 gv3 hc3 pr3
    have hnt : (u, true) ∉ p3.s.log := by
      intro m
      have hm1 : (u, true) ∈ (enterStep c.t u p.s).log := by
        by_cases m2 : (u, true) ∈ (enterStep c.t u p.s).log
        · exact m2
        · exact absurd hu1 (r3.2.2.2.1 _ m m2)
      rcases enterStep_log c.t u p.s _ hm1 with m3 | m3
      · exact hu (hp.1.2 u m3)
      · simp at m3
    have hpost : p3.s.post u = b u := by
      have := r3.2.2.2.2.2.2 u (fun m => by
        by_cases m2 : (u, true) ∈ (⟨enterStep c.t u p.s, p.par⟩ : PState W).s.log
        · exact m2
        · exact absurd hu1 (r3.2.2.2.1 _ m m2))
      rw [this]
      show (enterStep c.t u p.s).post u = b u
      rw [enterStep_post]
      exact hp.2 u hu
    simp only [visit, enterStep_gs, hgf, Bool.false_eq_true, ite_false]
    rw [hp3]
    intro z mz nz
    have mz' : z ∈ p3.s.vis := by rwa [exitStep_vis] at mz
    by_cases hzu : z = u
    · rw [hzu]
      show (u, true) ∈ (exitStep u p3.s).log ↔ b u ≤ p.s.chi
      unfold exitStep
      by_cases hc : b u ≤ p.s.chi
      · have hc' : p3.s.post u ≤ p3.s.chi := by rw [hpost, hc3]; exact hc
        rw [if_pos hc']
        simp [hc]
      · have hc' : ¬ p3.s.post u ≤ p3.s.chi := by rw [hpost, hc3]; exact hc
        rw [if_neg hc']
        simp [hc, hnt]
    · have nz1 : z ∉ (enterStep c.t u p.s).vis := by
        intro m
        rcases enterStep_vis_sub c.t u p.s z m with e | e
        · exact hzu e
        · exact nz e
      show (z, true) ∈ (exitStep u p3.s).log ↔ b z ≤ p.s.chi
      rw [exit_log_other u z hzu]
      exact pr3 z mz' nz1

/-! ## The first stamp: `y` receives `c0` -/

/-- the loop part of the pre-rule, given the entry state already satisfies the invariant -/
theorem pre_after_enter (c : Cfg W) (a : W → Nat) (y : W) (n : Nat)
    (ih : ∀ (u : W) (p : PState W), PreInv c.c0 a y p → u ∉ p.s.vis →
      PreR c.c0 a p.s (visit c n u p).s)
    (u : W) (p : PState W) (hu : u ∉ p.s.vis) (hGood : Good c.c0 p)
    (hp1 : PreInv c.c0 a y (⟨enterStep c.t u p.s, p.par⟩ : PState W))
    (pe : PreR c.c0 a p.s (enterStep c.t u p.s)) :
    PreR c.c0 a p.s (visit c (n + 1) u p).s ∧ (visit c (n + 1) u p).s.pre y = c.c0 := by
  have e1 := enter_rel c p u hGood hu
  have step : ∀ (g : Bool) (p2 : PState W), p2.s = (enterStep c.t u p.s) →
      ∀ (v : W) (q : PState W), (Rel c.c0 p2 q ∧ PreInv c.c0 a y q ∧ PreR c.c0 a p2.s q.s) →
      (Rel c.c0 p2 (childStep c (visit c n) g u v q) ∧
        PreInv c.c0 a y (childStep c (visit c n) g u v q) ∧
        PreR c.c0 a p2.s (childStep c (visit c n) g u v q).s) := by
    intro g p2 hs2 v q ⟨r, pi, pr⟩
    have rc := childStep_rel c (visit c n) (fun w q' hq' hw => visit_rel c n w q' hq' hw) g u v q r.1
    refine ⟨rel_trans _ _ _ _ r rc, preinv_rel pi rc, ?_⟩
    unfold childStep
    cases g
    · simp only [Bool.false_eq_true, ite_false]
      by_cases hc : (overlap c q.s v && decide (v ∉ q.s.vis)) = true
      · rw [if_pos hc]
        have hv : v ∉ q.s.vis := by simpa using (Bool.and_eq_true_iff.mp hc).2
        have r2 := visit_rel c n v q r.1 hv
        have pr2 := ih v q pi hv
        exact prer_trans (p := p2) (q := q) r2 pr pr2
      · rw [if_neg hc]; exact pr
    · simp only [ite_true]
      by_cases hc : (overlap c q.s v && !subsetCi c q.s v && decide (v ∉ q.s.vis)) = true
      · rw [if_pos hc]
        have hv : v ∉ q.s.vis := by simpa using (Bool.and_eq_true_iff.mp hc).2
        have hq' : Good c.c0 (pull q u v) := pull_good c q u v r.1
        have rq' : Rel c.c0 q (pull q u v) := pull_rel c q u v r.1
        have pi' : PreInv c.c0 a y (pull q u v) := preinv_rel pi rq'
        have r2 := visit_rel c n v (pull q u v) hq' hv
        have pr2 := ih v (pull q u v) pi' hv
        exact prer_trans (p := p2) (q := q) (r := visit c n v (pull q u v))
          (rel_trans _ _ _ _ rq' r2) pr pr2
      · rw [if_neg hc]; exact pr
  have final : ∀ (g : Bool) (p2 : PState W) (kids : List W), p2.s = enterStep c.t u p.s →
      PreR c.c0 a p.s
        (exitStep u (kids.foldl (fun q v => childStep c (visit c n) g u v q) p2).s) ∧
      (exitStep u (kids.foldl (fun q v => childStep c (visit c n) g u v q) p2).s).pre y = c.c0 := by
    intro g p2 kids hs2
    have r2 : Rel c.c0 p p2 := by
      obtain ⟨a1, b1, c1, d1, e', f', g'⟩ := e1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold Good; rw [hs2]; exact a1
      · rw [hs2]; exact b1
      · rw [hs2]; exact c1
      · rw [hs2]; exact d1
      · rw [hs2]; exact e'
      · rw [hs2]; exact f'
      · rw [hs2]; exact g'
    have p2good : Good c.c0 p2 := r2.1
    have hp2 : PreInv c.c0 a y p2 := by
      obtain ⟨g1, g2, g3, g4⟩ := hp1
      exact ⟨by unfold Good; rw [hs2]; exact g1, by rw [hs2]; exact g2, by rw [hs2]; exact g3,
        by rw [hs2]; exact g4⟩
    have F := fold_inv c (visit c n) g u
      (fun q => Rel c.c0 p2 q ∧ PreInv c.c0 a y q ∧ PreR c.c0 a p2.s q.s)
      (fun v q hq => step g p2 hs2 v q hq) kids p2
      ⟨rel_refl _ _ p2good, hp2, fun z mz nz => absurd mz nz⟩
    have pe2 : PreR c.c0 a p.s p2.s := by rw [hs2]; exact pe
    have pr3 := prer_trans (p := p) (q := p2) F.1 pe2 F.2.2
    refine ⟨?_, ?_⟩
    · intro z mz nz
      have mz' : z ∈ (kids.foldl (fun q v => childStep c (visit c n) g u v q) p2).s.vis := by
        rwa [exitStep_vis] at mz
      rw [exit_log_false]
      exact pr3 z mz' nz
    · rw [exitStep_pre]
      exact F.2.1.2.2.2
  simp only [visit]
  split <;> exact final _ _ _ rfl

/-- the call on `y` itself: it is pre-stamped with `c0`, and the pre-rule holds for all vertices
    it enters; afterwards `pre y = c0` -/
theorem visit_y_pre (c : Cfg W) (a : W → Nat) (y : W) (ht : c.t = y) (hay : c.c0 ≤ a y) :
    ∀ (n : Nat) (p : PState W), Good c.c0 p → (∀ v, v ∉ p.s.vis → p.s.pre v = a v) →
      y ∉ p.s.vis → p.s.ts = c.c0 →
      PreR c.c0 a p.s (visit c (n + 1) y p).s ∧ (visit c (n + 1) y p).s.pre y = c.c0 := by
  intro n p hG hst hy hts
  have e1 := enter_rel c p y hG hy
  have hy1 : y ∈ (enterStep c.t y p.s).vis := enterStep_visited c.t y p.s
  have hpre1 : (enterStep c.t y p.s).pre y = c.c0 := by
    unfold enterStep
    rw [ht]
    simp [upd_same, hts]
  have hp1 : PreInv c.c0 a y (⟨enterStep c.t y p.s, p.par⟩ : PState W) := by
    refine ⟨e1.1, ?_, hy1, hpre1⟩
    intro v nv
    have := frame_unvisited c.c0 p _ e1 v nv
    rw [this.1]
    exact hst v (fun m => nv (enterStep_vis c.t y p.s v m))
  have pe : PreR c.c0 a p.s (enterStep c.t y p.s) := by
    intro z mz nz
    rcases enterStep_vis_sub c.t y p.s z mz with e | e
    · rw [e]
      have nf : (y, false) ∉ p.s.log := fun m => hy (hG.1.preVis y m)
      unfold enterStep
      rw [ht]
      simp [hay]
    · exact absurd e nz
  exact pre_after_enter c a y n (fun u' p' hp' hu' => visit_pre_rule c a y ht n u' p' hp' hu')
    y p hy hG hp1 pe

/-! ## Combined stamping rule -/

/-- every vertex entered between `p` and `q` is pre-stamped iff `a >= c0` and post-stamped iff
    `b <= chi(q)` -/
@[expose] def StampS (c0 : Nat) (a b : W → Nat) (p q : PState W) : Prop :=
  ∀ z ∈ q.s.vis, z ∉ p.s.vis →
    ((z, false) ∈ q.s.log ↔ c0 ≤ a z) ∧ ((z, true) ∈ q.s.log ↔ b z ≤ q.s.chi)

theorem stampS_trans {c0 : Nat} {a b : W → Nat} {p q r : PState W} (rq : Rel c0 q r)
    (hch : q.s.chi = r.s.chi) (h1 : StampS c0 a b p q) (h2 : StampS c0 a b q r) :
    StampS c0 a b p r := by
  intro z mz nz
  by_cases hz : z ∈ q.s.vis
  · have k := h1 z hz nz
    refine ⟨?_, ?_⟩
    · rw [rel_log_iff rq (z, false) hz]; exact k.1
    · rw [rel_log_iff rq (z, true) hz, ← hch]; exact k.2
  · exact h2 z mz hz

theorem stamps_dn (c : Cfg W) (a b : W → Nat) (p q : PState W)
    (hpre : PreR c.c0 a p.s q.s) (hpost : PostR b p.s.chi p.s q.s) (hch : q.s.chi = p.s.chi) :
    StampS c.c0 a b p q := by
  intro z mz nz
  exact ⟨hpre z mz nz, by rw [hch]; exact hpost z mz nz⟩

theorem fold_S_dn (c : Cfg W) (a b : W → Nat) (y : W) (ht : c.t = y) (chi0 n : Nat) (u : W)
    (kids : List W) :
    ∀ acc : PState W, PreInv c.c0 a y acc → PostInv c.c0 b acc → GsVis acc → acc.s.chi = chi0 →
      StampS c.c0 a b acc (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc) ∧
      (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc).s.chi = chi0 ∧
      Rel c.c0 acc (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc) := by
  induction kids with
  | nil =>
    intro acc pi po gv hc
    exact ⟨fun z mz nz => absurd mz nz, hc, rel_refl _ _ pi.1⟩
  | cons h rest ihk =>
    intro acc pi po gv hc
    simp only [List.foldl_cons]
    -- the head step
    have rc := childStep_rel c (visit c n) (fun w q' hq' hw => visit_rel c n w q' hq' hw)
      false u h acc pi.1
    have head : StampS c.c0 a b acc (childStep c (visit c n) false u h acc) ∧
        (childStep c (visit c n) false u h acc).s.chi = chi0 ∧
        GsVis (childStep c (visit c n) false u h acc) := by
      unfold childStep
      simp only [Bool.false_eq_true, ite_false]
      by_cases hcn : (overlap c acc.s h && decide (h ∉ acc.s.vis)) = true
      · rw [if_pos hcn]
        have hv : h ∉ acc.s.vis := by simpa using (Bool.and_eq_true_iff.mp hcn).2
        obtain ⟨s1, s2, _⟩ := visit_tree_stable c n h acc gv hv
        refine ⟨?_, by rw [s1]; exact hc, ?_⟩
        · apply stamps_dn c a b acc _
            (visit_pre_rule c a y ht n h acc pi hv)
            (visit_post_rule c b n h acc po gv hv) s1
        · intro g m
          rw [s2] at m
          exact visit_vis_mono c n h acc g (gv g m)
      · rw [if_neg hcn]
        exact ⟨fun z mz nz => absurd mz nz, hc, gv⟩
    obtain ⟨h1, h2, h3⟩ := head
    obtain ⟨t1, t2, t3⟩ := ihk _ (preinv_rel pi rc) (postinv_rel po rc) h3 h2
    exact ⟨stampS_trans t3 (by rw [t2]; exact h2) h1 t1, t2, rel_trans _ _ _ _ rc t3⟩

end LNF.Reducible.DfsIns
