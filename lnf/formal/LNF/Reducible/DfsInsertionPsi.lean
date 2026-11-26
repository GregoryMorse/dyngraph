module

import LNF.Reducible.DfsInsertionRun
public import LNF.Reducible.DfsInsertionParRel

public section

/-! Phase-2 facts for the parent fields. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

/-- (G1) once every proper ancestor of `y` is visited, an unvisited vertex that overlaps the
    window starts at or after `c0`: it is pre-stamped when entered. -/
theorem called_stamped (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (q : PState W) (E : Env c a b par0 q) (A : AncVis par0 y q) (v : W)
    (hv : v ∉ q.s.vis) (hov : overlap c q.s v = true) : c.c0 ≤ a v := by
  have O := C.old
  have c0e := O.c0eq
  have hb : c.c0 ≤ b v := by
    have := (Bool.and_eq_true_iff.mp hov).2
    rw [(E.stamps v hv).2] at this
    simpa using this
  refine Classical.byContradiction fun hlt => ?_
  have hlt' : a v < c.c0 := by omega
  have hxy : x ≠ y := fun e => by have := O.fwd; have := O.ab y; rw [e] at *; omega
  by_cases hbe : b v = c.c0
  · have hvx : v = x := O.binj _ _ (hbe.trans c0e)
    exact hv (by rw [hvx]; exact A x (Anc0.step (Anc0.refl x) C.ypar) hxy)
  · obtain ⟨g1, g2⟩ := chain_anc O ancx v hlt' (by omega)
    have hvy : v ≠ y := fun e => by have := O.fwd; rw [e] at hlt'; omega
    exact hv (A v (Anc0.step (ancx v g1 g2) C.ypar) hvy)

/-- old stamps of unvisited vertices -/
@[expose] def St (a b : W → Nat) (q : PState W) : Prop :=
  ∀ v, v ∉ q.s.vis → q.s.pre v = a v ∧ q.s.post v = b v

theorem st_rel {c0 : Nat} {a b : W → Nat} {p q : PState W} (h : St a b p) (r : Rel c0 p q) :
    St a b q := by
  intro v nv
  have nv' : v ∉ p.s.vis := fun m => nv (r.2.1 v m)
  have fr := frame_unvisited c0 p q r v nv
  rw [fr.1, fr.2]
  exact h v nv'

theorem called_stamped2 (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (q : PState W) (S : St a b q) (A : AncVis par0 y q) (v : W)
    (hv : v ∉ q.s.vis) (hov : overlap c q.s v = true) : c.c0 ≤ a v := by
  have O := C.old
  have c0e := O.c0eq
  have hb : c.c0 ≤ b v := by
    have := (Bool.and_eq_true_iff.mp hov).2
    rw [(S v hv).2] at this
    simpa using this
  refine Classical.byContradiction fun hlt => ?_
  have hlt' : a v < c.c0 := by omega
  have hxy : x ≠ y := fun e => by have := O.fwd; have := O.ab y; rw [e] at *; omega
  by_cases hbe : b v = c.c0
  · have hvx : v = x := O.binj _ _ (hbe.trans c0e)
    exact hv (by rw [hvx]; exact A x (Anc0.step (Anc0.refl x) C.ypar) hxy)
  · obtain ⟨g1, g2⟩ := chain_anc O ancx v hlt' (by omega)
    have hvy : v ≠ y := fun e => by have := O.fwd; rw [e] at hlt'; omega
    exact hv (A v (Anc0.step (ancx v g1 g2) C.ypar) hvy)

/-- timestamp bound, parent-before-child, root-first -/
@[expose] def D2 (c : Cfg W) (q : PState W) : Prop :=
  (∀ w ∈ q.s.vis, q.s.pre w < q.s.ts) ∧
  (∀ v ∈ q.s.vis, ∀ w, q.par v = some w → w ∈ q.s.vis ∧ q.s.pre w < q.s.pre v) ∧
  c.root ∈ q.s.vis ∧ q.par c.root = none ∧
  (∀ v ∈ q.s.vis, v ≠ c.root → q.s.pre c.root < q.s.pre v)

theorem d2_enter (c : Cfg W) (p : PState W) (u : W) (D : D2 c p) (hu : u ∉ p.s.vis)
    (hst : p.s.pre c.t ≤ p.s.pre u) (hpar : ∀ w, p.par u = some w → w ∈ p.s.vis) :
    D2 c (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
  obtain ⟨R3, PS, rv, pr, RL⟩ := D
  have e_vis : (enterStep c.t u p.s).vis = u :: p.s.vis := by simp [enterStep, hst]
  have e_pre : (enterStep c.t u p.s).pre = upd p.s.pre u p.s.ts := by simp [enterStep, hst]
  have e_ts : (enterStep c.t u p.s).ts = p.s.ts + 1 := by simp [enterStep, hst]
  have hru : c.root ≠ u := fun e => hu (by rw [← e]; exact rv)
  have pw : ∀ w, w ∈ p.s.vis → upd p.s.pre u p.s.ts w = p.s.pre w := fun w m =>
    upd_other _ _ _ _ (fun e => hu (by rw [← e]; exact m))
  refine ⟨?_, ?_, ?_, pr, ?_⟩
  · intro w m
    show (enterStep c.t u p.s).pre w < (enterStep c.t u p.s).ts
    rw [e_vis] at m
    rw [e_pre, e_ts]
    rcases List.mem_cons.mp m with e | m
    · rw [e, upd_same]; omega
    · rw [pw w m]; have := R3 w m; omega
  · intro v m w hw
    show w ∈ (enterStep c.t u p.s).vis ∧ (enterStep c.t u p.s).pre w < (enterStep c.t u p.s).pre v
    rw [e_vis] at m ⊢
    rw [e_pre]
    rcases List.mem_cons.mp m with e | m
    · rw [e] at hw ⊢
      have wm := hpar w hw
      refine ⟨List.mem_cons_of_mem _ wm, ?_⟩
      rw [upd_same, pw w wm]
      exact R3 w wm
    · obtain ⟨wm, lt⟩ := PS v m w hw
      refine ⟨List.mem_cons_of_mem _ wm, ?_⟩
      rw [pw w wm, pw v m]
      exact lt
  · show c.root ∈ (enterStep c.t u p.s).vis
    rw [e_vis]; exact List.mem_cons_of_mem _ rv
  · intro v m hv
    show (enterStep c.t u p.s).pre c.root < (enterStep c.t u p.s).pre v
    rw [e_vis] at m
    rw [e_pre, pw c.root rv]
    rcases List.mem_cons.mp m with e | m
    · rw [e, upd_same]; exact R3 c.root rv
    · rw [pw v m]; exact RL v m hv

theorem d2_clear (c : Cfg W) (s : IState W) (par : W → Option W) (u : W)
    (D : D2 c (⟨s, par⟩ : PState W)) : D2 c (⟨s, clearKids c.root par u⟩ : PState W) := by
  obtain ⟨R3, PS, rv, pr, RL⟩ := D
  have pr' : par c.root = none := pr
  refine ⟨R3, ?_, rv, ?_, RL⟩
  · intro v m w hw
    show w ∈ s.vis ∧ s.pre w < s.pre v
    unfold clearKids at hw
    by_cases e : par v = some u
    · simp only [e, ite_true, Option.some.injEq] at hw
      subst hw
      refine ⟨rv, RL v m (fun h => ?_)⟩
      rw [h] at e
      simp [pr'] at e
    · simp only [e, ite_false] at hw
      exact PS v m w hw
  · show clearKids c.root par u c.root = none
    unfold clearKids
    have : par c.root ≠ some u := by simp [pr']
    simp [this, pr']

theorem d2_exit (c : Cfg W) (u : W) (q : PState W) (D : D2 c q) :
    D2 c (⟨exitStep u q.s, q.par⟩ : PState W) := by
  obtain ⟨R3, PS, rv, pr, RL⟩ := D
  have e_vis := exitStep_vis u q.s
  have e_pre := exitStep_pre u q.s
  have e_ts : q.s.ts ≤ (exitStep u q.s).ts := by unfold exitStep; split <;> simp
  refine ⟨?_, ?_, ?_, pr, ?_⟩
  · intro w m
    show (exitStep u q.s).pre w < (exitStep u q.s).ts
    rw [e_vis] at m; rw [e_pre]
    have := R3 w m; omega
  · intro v m w hw
    show w ∈ (exitStep u q.s).vis ∧ (exitStep u q.s).pre w < (exitStep u q.s).pre v
    rw [e_vis] at m ⊢; rw [e_pre]
    exact PS v m w hw
  · show c.root ∈ (exitStep u q.s).vis
    rw [e_vis]; exact rv
  · intro v m hv
    show (exitStep u q.s).pre c.root < (exitStep u q.s).pre v
    rw [e_vis] at m; rw [e_pre]
    exact RL v m hv

theorem d2_pull (c : Cfg W) (q : PState W) (u v : W) (mx : Nat) (D : D2 c q)
    (hv : v ∉ q.s.vis) :
    D2 c (⟨{ q.s with chi := mx, gs := v :: q.s.gs }, setPar q.par v u⟩ : PState W) := by
  obtain ⟨R3, PS, rv, pr, RL⟩ := D
  have hrv : c.root ≠ v := fun e => hv (by rw [← e]; exact rv)
  refine ⟨R3, ?_, rv, ?_, RL⟩
  · intro x m w hw
    have hx : x ≠ v := fun e => hv (by rw [← e]; exact m)
    simp only [setPar, hx, ite_false] at hw
    exact PS x m w hw
  · show setPar q.par v u c.root = none
    simp [setPar, hrv, pr]

@[expose] def Ph2 (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (y : W) (q : PState W) : Prop :=
  PreInv c.c0 a y q ∧ St a b q ∧ AncVis par0 y q ∧ D2 c q

@[expose] def GsVisX (p : PState W) (u : W) : Prop := ∀ g ∈ p.s.gs, g ≠ u → g ∈ p.s.vis

/-- premises for a call on `v` from state `q` -/
@[expose] def CallOk (c : Cfg W) (q : PState W) (v : W) : Prop :=
  v ∉ q.s.vis ∧ overlap c q.s v = true ∧ (∀ w, q.par v = some w → w ∈ q.s.vis) ∧ GsVisX q v

theorem ph2_rel (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (y : W) {p q : PState W}
    (h : Ph2 c a b par0 y p) (r : Rel c.c0 p q) (D : D2 c q) : Ph2 c a b par0 y q :=
  ⟨preinv_rel h.1 r, st_rel h.2.1 r, fun w h1 h2 => r.2.1 w (h.2.2.1 w h1 h2), D⟩

theorem overlap_pull (c : Cfg W) (q : PState W) (v : W) (mx : Nat)
    (h : overlap c q.s v = true) (hm : q.s.chi ≤ mx) :
    overlap c ({ q.s with chi := mx, gs := v :: q.s.gs } : IState W) v = true := by
  simp only [overlap, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨by omega, h.2⟩

theorem step_psi (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x) (n : Nat)
    (ih : ∀ (v : W) (q : PState W), Ph2 c a b par0 y q → CallOk c q v → cnt c q ≤ n →
      D2 c (visit c n v q) ∧ GsVis (visit c n v q))
    (g : Bool) (u : W) (p2 : PState W) (v : W) (hv : g = false → p2.par v = some u)
    (acc : PState W) (hP : Ph2 c a b par0 y acc) (hG : GsVis acc)
    (hR : PRel c.root p2 acc) (hu : u ∈ acc.s.vis) (hc : cnt c acc ≤ n) :
    Ph2 c a b par0 y (childStep c (visit c n) g u v acc) ∧ GsVis (childStep c (visit c n) g u v acc) ∧
    PRel c.root p2 (childStep c (visit c n) g u v acc) ∧
    u ∈ (childStep c (visit c n) g u v acc).s.vis ∧ cnt c (childStep c (visit c n) g u v acc) ≤ n := by
  have rc := childStep_rel c (visit c n) (fun w q' hq' hw => visit_rel c n w q' hq' hw) g u v acc
    hP.1.1
  have rp := childStep_prel c (visit c n) (fun w q => visit_prel c n w q) g u v acc
  have vm : ∀ z ∈ acc.s.vis, z ∈ (childStep c (visit c n) g u v acc).s.vis := rc.2.1
  by_cases hskip : childStep c (visit c n) g u v acc = acc
  · rw [hskip]; exact ⟨hP, hG, hR, hu, hc⟩
  -- a real call happened
  unfold childStep at *
  cases g
  · simp only [Bool.false_eq_true, ite_false] at *
    by_cases hcn : (overlap c acc.s v && decide (v ∉ acc.s.vis)) = true
    · rw [if_pos hcn] at *
      have hnv : v ∉ acc.s.vis := by simpa using (Bool.and_eq_true_iff.mp hcn).2
      have hov : overlap c acc.s v = true := (Bool.and_eq_true_iff.mp hcn).1
      have hpar : ∀ w, acc.par v = some w → w ∈ acc.s.vis := by
        intro w hw
        rcases hR.2.2 v hnv with e | e | e
        · rw [e, hv trivial] at hw
          have := Option.some.inj hw
          rw [← this]; exact hu
        · rw [e] at hw
          have := Option.some.inj hw
          rw [← this]; exact hP.2.2.2.2.2.1
        · exact absurd (hG v e) hnv
      have hX : GsVisX acc v := fun g' m _ => hG g' m
      obtain ⟨hD, hGv⟩ := ih v acc hP ⟨hnv, hov, hpar, hX⟩ hc
      refine ⟨ph2_rel c a b par0 y hP rc hD, hGv, prel_trans _ hR rp, vm u hu,
        Nat.le_trans (cnt_mono c _ _ vm) hc⟩
    · exact absurd (by rw [if_neg hcn]) hskip
  · simp only [ite_true] at *
    by_cases hcn : (overlap c acc.s v && !subsetCi c acc.s v && decide (v ∉ acc.s.vis)) = true
    · rw [if_pos hcn] at *
      have hnv : v ∉ acc.s.vis := by simpa using (Bool.and_eq_true_iff.mp hcn).2
      have hov : overlap c acc.s v = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcn).1).1
      have rq := pull_rel c acc u v hP.1.1
      have Dq := d2_pull c acc u v (max acc.s.chi (acc.s.post v)) hP.2.2.2 hnv
      have Pq : Ph2 c a b par0 y (pull acc u v) := ph2_rel c a b par0 y hP rq Dq
      have hpar : ∀ w, (pull acc u v).par v = some w → w ∈ (pull acc u v).s.vis := by
        intro w hw
        simp only [pull, setPar, ite_true, Option.some.injEq] at hw
        rw [← hw]; exact hu
      have hX : GsVisX (pull acc u v) v := by
        intro g' m hne
        simp only [pull] at m
        rcases List.mem_cons.mp m with e | m
        · exact absurd e hne
        · exact hG g' m
      have hovq : overlap c (pull acc u v).s v = true :=
        overlap_pull c acc v _ hov (Nat.le_max_left _ _)
      have hcq : cnt c (pull acc u v) ≤ n := hc
      obtain ⟨hD, hGv⟩ := ih v (pull acc u v) Pq ⟨hnv, hovq, hpar, hX⟩ hcq
      have rv := visit_rel c n v (pull acc u v) (pull_good c acc u v hP.1.1) hnv
      have rall := rel_trans _ _ _ _ rq rv
      refine ⟨ph2_rel c a b par0 y hP rall hD, hGv,
        prel_trans _ hR (prel_trans _ (prel_pull c.root acc u v _) (visit_prel c n v _)),
        rall.2.1 u hu, Nat.le_trans (cnt_mono c _ _ rall.2.1) hc⟩
    · exact absurd (by rw [if_neg hcn]) hskip

theorem fold_psi (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x) (n : Nat)
    (ih : ∀ (v : W) (q : PState W), Ph2 c a b par0 y q → CallOk c q v → cnt c q ≤ n →
      D2 c (visit c n v q) ∧ GsVis (visit c n v q))
    (g : Bool) (u : W) (p2 : PState W) (kids : List W) :
    (g = false → ∀ k ∈ kids, p2.par k = some u) →
    ∀ acc : PState W, Ph2 c a b par0 y acc → GsVis acc → PRel c.root p2 acc → u ∈ acc.s.vis →
      cnt c acc ≤ n →
      Ph2 c a b par0 y (kids.foldl (fun q v => childStep c (visit c n) g u v q) acc) ∧
      GsVis (kids.foldl (fun q v => childStep c (visit c n) g u v q) acc) ∧
      PRel c.root p2 (kids.foldl (fun q v => childStep c (visit c n) g u v q) acc) ∧
      u ∈ (kids.foldl (fun q v => childStep c (visit c n) g u v q) acc).s.vis ∧
      cnt c (kids.foldl (fun q v => childStep c (visit c n) g u v q) acc) ≤ n := by
  induction kids with
  | nil => intro _ acc hP hG hR hu hc; exact ⟨hP, hG, hR, hu, hc⟩
  | cons v rest ihk =>
    intro hk acc hP hG hR hu hc
    simp only [List.foldl_cons]
    obtain ⟨s1, s2, s3, s4, s5⟩ := step_psi c a b par0 x y r C ancx n ih g u p2 v
      (fun h => hk h v List.mem_cons_self) acc hP hG hR hu hc
    exact ihk (fun h k m => hk h k (List.mem_cons_of_mem _ m)) _ s1 s2 s3 s4 s5

theorem visit_psi (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x) :
    ∀ (n : Nat) (u : W) (p : PState W), Ph2 c a b par0 y p → CallOk c p u → cnt c p ≤ n →
      D2 c (visit c n u p) ∧ GsVis (visit c n u p) := by
  intro n
  induction n with
  | zero =>
    intro u p _ hCall hc
    exfalso
    have : 0 < cnt c p := List.countP_pos_iff.mpr ⟨u, C.hvs u, by simpa using hCall.1⟩
    omega
  | succ n ih =>
    intro u p hP hCall hc
    obtain ⟨hPI, hSt, hAV, hD⟩ := hP
    obtain ⟨hnv, hov, hpar, hX⟩ := hCall
    have hstamp : c.c0 ≤ a u := called_stamped2 c a b par0 x y r C ancx p hSt hAV u hnv hov
    have hcond : p.s.pre c.t ≤ p.s.pre u := by
      rw [C.t_eq, hPI.2.2.2, (hSt u hnv).1]; exact hstamp
    have D1 := d2_enter c p u hD hnv hcond hpar
    have e1 := enter_rel c p u hPI.1 hnv
    have P1 : Ph2 c a b par0 y (⟨enterStep c.t u p.s, p.par⟩ : PState W) :=
      ph2_rel c a b par0 y ⟨hPI, hSt, hAV, hD⟩ e1 D1
    have G1 : GsVis (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
      intro g' m
      have m' : g' ∈ p.s.gs := by rw [← enterStep_gs c.t u p.s]; exact m
      by_cases e : g' = u
      · rw [e]; exact enterStep_visited c.t u p.s
      · exact enterStep_vis c.t u p.s g' (hX g' m' e)
    have grow : ∀ z ∈ p.s.vis, z ∈ (enterStep c.t u p.s).vis := enterStep_vis c.t u p.s
    have c1 : cnt c (⟨enterStep c.t u p.s, p.par⟩ : PState W) < cnt c p :=
      cnt_lt c p _ u (C.hvs u) hnv grow (enterStep_visited c.t u p.s)
    have hc1 : cnt c (⟨enterStep c.t u p.s, p.par⟩ : PState W) ≤ n := by omega
    have hu1 : u ∈ (⟨enterStep c.t u p.s, p.par⟩ : PState W).s.vis := enterStep_visited c.t u p.s
    have hkids : ∀ k ∈ kidsOf c.vs (enterStep c.t u p.s).pre p.par u, p.par k = some u :=
      fun k m => mem_kidsOf_par _ _ _ _ _ m
    have fin : ∀ f : PState W, D2 c f → GsVis f →
        D2 c (⟨exitStep u f.s, f.par⟩ : PState W) ∧ GsVis (⟨exitStep u f.s, f.par⟩ : PState W) := by
      intro f hD' hG'
      refine ⟨d2_exit c u f hD', fun g' m => ?_⟩
      have m' : g' ∈ f.s.gs := by
        have : g' ∈ (exitStep u f.s).gs := m
        rwa [exitStep_gs] at this
      show g' ∈ (exitStep u f.s).vis
      rw [exitStep_vis]; exact hG' g' m'
    simp only [visit]
    split
    · rename_i hg
      have D2' := d2_clear c (enterStep c.t u p.s) p.par u D1
      have P2 : Ph2 c a b par0 y
          (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) :=
        ⟨P1.1, P1.2.1, P1.2.2.1, D2'⟩
      have F := fold_psi c a b par0 x y r C ancx n ih
        (decide (u ∈ (enterStep c.t u p.s).gs)) u
        (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) (c.gsucc u)
        (fun h => by rw [hg] at h; exact absurd h (by simp)) _ P2 G1 (prel_refl _ _) hu1 hc1
      exact fin _ F.1.2.2.2 F.2.1
    · have F := fold_psi c a b par0 x y r C ancx n ih
        (decide (u ∈ (enterStep c.t u p.s).gs)) u
        (⟨enterStep c.t u p.s, p.par⟩ : PState W)
        (kidsOf c.vs (enterStep c.t u p.s).pre p.par u) (fun _ => hkids) _ P1 G1
        (prel_refl _ _) hu1 hc1
      exact fin _ F.1.2.2.2 F.2.1

/-- the call on `y` from the pristine descent state: it re-establishes the phase-2 invariants -/
theorem psi_y (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (hrp : par0 c.root = none) (hanc : Anc0 par0 c.root y) (hrne : c.root ≠ y)
    (m : Nat) (acc : PState W) (E : Env c a b par0 acc) (hPr : Pr b par0 y acc)
    (A : AncVis par0 y acc) (hlog : acc.s.log = []) (hId : ∀ w, acc.s.pre w = a w)
    (hCh : ∀ z ∈ acc.s.vis, Anc0 par0 z y) (hcnt : cnt c acc ≤ m + 1) :
    D2 c (visit c (m + 1) y acc) ∧ GsVis (visit c (m + 1) y acc) := by
  have O := C.old
  have c0e := O.c0eq
  have hnv := hPr.2.1
  have hts : acc.s.ts = c.c0 := by
    have := E.good.1.len
    rw [hlog] at this
    simpa using this
  have hxb := O.ab x
  have hlow : ∀ w, Anc0 par0 w y → w ≠ y → a w < c.c0 := by
    intro w h hne
    have := anc_a O C.ypar (anc_last C.ypar h hne)
    omega
  have e1 := enter_rel c acc y E.good hnv
  have e_vis : (enterStep c.t y acc.s).vis = y :: acc.s.vis := by
    simp [enterStep, C.t_eq]
  have e_pre : (enterStep c.t y acc.s).pre = upd acc.s.pre y acc.s.ts := by
    simp [enterStep, C.t_eq]
  have e_ts : (enterStep c.t y acc.s).ts = acc.s.ts + 1 := by
    simp [enterStep, C.t_eq]
  have pw : ∀ w, w ∈ acc.s.vis → upd acc.s.pre y acc.s.ts w = a w := fun w m' => by
    rw [upd_other _ _ _ _ (fun e => hnv (by rw [← e]; exact m')), hId]
  have py : upd acc.s.pre y acc.s.ts y = c.c0 := by rw [upd_same, hts]
  have hpar0 : acc.par = par0 := hPr.2.2.1
  have rootvis : c.root ∈ acc.s.vis := A c.root hanc hrne
  have D1 : D2 c (⟨enterStep c.t y acc.s, acc.par⟩ : PState W) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro w mw
      show (enterStep c.t y acc.s).pre w < (enterStep c.t y acc.s).ts
      rw [e_vis] at mw; rw [e_pre, e_ts]
      rcases List.mem_cons.mp mw with e | mw
      · rw [e, py]; omega
      · rw [pw w mw]; have := hlow w (hCh w mw) (fun e => hnv (by rw [← e]; exact mw)); omega
    · intro v mv w hw
      show w ∈ (enterStep c.t y acc.s).vis ∧ (enterStep c.t y acc.s).pre w < (enterStep c.t y acc.s).pre v
      rw [e_vis] at mv ⊢; rw [e_pre]
      rw [hpar0] at hw
      rcases List.mem_cons.mp mv with e | mv
      · rw [e] at hw ⊢
        rw [C.ypar] at hw
        have hwx : x = w := Option.some.inj hw
        have xm : x ∈ acc.s.vis := A x (Anc0.step (Anc0.refl x) C.ypar) (fun e => by
          have := O.fwd; have := O.ab y; rw [e] at *; omega)
        rw [← hwx]
        refine ⟨List.mem_cons_of_mem _ xm, ?_⟩
        rw [pw x xm, py]
        omega
      · have hvy : v ≠ y := fun e => hnv (by rw [← e]; exact mv)
        have hanv := hCh v mv
        have hwy : Anc0 par0 w y := anc_trans (Anc0.step (Anc0.refl w) hw) hanv
        have hwne : w ≠ y := by
          intro e
          rw [e] at hw
          have h1 := step_a O C.ypar hw
          have h2 := anc_a O C.ypar hanv
          omega
        have wm : w ∈ acc.s.vis := A w hwy hwne
        refine ⟨List.mem_cons_of_mem _ wm, ?_⟩
        rw [pw w wm, pw v mv]
        exact step_a O C.ypar hw
    · show c.root ∈ (enterStep c.t y acc.s).vis
      rw [e_vis]; exact List.mem_cons_of_mem _ rootvis
    · show acc.par c.root = none
      rw [hpar0]; exact hrp
    · intro v mv hv
      show (enterStep c.t y acc.s).pre c.root < (enterStep c.t y acc.s).pre v
      rw [e_vis] at mv; rw [e_pre, pw c.root rootvis]
      rcases List.mem_cons.mp mv with e | mv
      · rw [e, py]; exact hlow c.root hanc hrne
      · rw [pw v mv]
        have hv1 := hCh v mv
        rcases anc_cmp hv1 hanc with h | h
        · have := anc_a O C.ypar h
          have hne : a c.root ≠ a v := fun e => hv (O.ainj _ _ e).symm
          omega
        · cases h with
          | refl => exact absurd rfl hv
          | step _ hb => rw [hrp] at hb; exact absurd hb (by simp)
  have P1 : Ph2 c a b par0 y (⟨enterStep c.t y acc.s, acc.par⟩ : PState W) := by
    refine ⟨⟨e1.1, ?_, enterStep_visited c.t y acc.s, ?_⟩, st_rel E.stamps e1,
      fun w h1 h2 => e1.2.1 w (A w h1 h2), D1⟩
    · intro v nv
      have := frame_unvisited c.c0 acc _ e1 v nv
      rw [this.1]
      exact (E.stamps v (fun mm => nv (enterStep_vis c.t y acc.s v mm))).1
    · show (enterStep c.t y acc.s).pre y = c.c0
      rw [e_pre, py]
  have G1 : GsVis (⟨enterStep c.t y acc.s, acc.par⟩ : PState W) := by
    intro g' mg
    have m' : g' ∈ acc.s.gs := by rw [← enterStep_gs c.t y acc.s]; exact mg
    rw [hPr.1] at m'
    have : g' = y := by simpa using m'
    rw [this]; exact enterStep_visited c.t y acc.s
  have c1 : cnt c (⟨enterStep c.t y acc.s, acc.par⟩ : PState W) < cnt c acc :=
    cnt_lt c acc _ y (C.hvs y) hnv (enterStep_vis c.t y acc.s) (enterStep_visited c.t y acc.s)
  have hc1 : cnt c (⟨enterStep c.t y acc.s, acc.par⟩ : PState W) ≤ m := by omega
  have hu1 : y ∈ (⟨enterStep c.t y acc.s, acc.par⟩ : PState W).s.vis :=
    enterStep_visited c.t y acc.s
  have fin : ∀ f : PState W, D2 c f → GsVis f →
      D2 c (⟨exitStep y f.s, f.par⟩ : PState W) ∧ GsVis (⟨exitStep y f.s, f.par⟩ : PState W) := by
    intro f hD' hG'
    refine ⟨d2_exit c y f hD', fun g' mg => ?_⟩
    have m' : g' ∈ f.s.gs := by
      have : g' ∈ (exitStep y f.s).gs := mg
      rwa [exitStep_gs] at this
    show g' ∈ (exitStep y f.s).vis
    rw [exitStep_vis]; exact hG' g' m'
  have ihm := visit_psi c a b par0 x y r C ancx m
  have hgy : decide (y ∈ (enterStep c.t y acc.s).gs) = true := by
    rw [enterStep_gs, hPr.1]; simp
  simp only [visit]
  split
  · have D2' := d2_clear c (enterStep c.t y acc.s) acc.par y D1
    have P2 : Ph2 c a b par0 y
        (⟨enterStep c.t y acc.s, clearKids c.root acc.par y⟩ : PState W) :=
      ⟨P1.1, P1.2.1, P1.2.2.1, D2'⟩
    have F := fold_psi c a b par0 x y r C ancx m ihm
      (decide (y ∈ (enterStep c.t y acc.s).gs)) y
      (⟨enterStep c.t y acc.s, clearKids c.root acc.par y⟩ : PState W) (c.gsucc y)
      (fun h => by rw [hgy] at h; exact absurd h (by simp)) _ P2 G1 (prel_refl _ _) hu1 hc1
    exact fin _ F.1.2.2.2 F.2.1
  · rename_i hg
    rw [hgy] at hg
    exact absurd hg (by simp)

end LNF.Reducible.DfsIns
