module

public import LNF.Reducible.DfsInsertionGsG
import LNF.Reducible.DfsInsertionStamps

public section

/-! `XI`: exit-time cover.  Every finished vertex `g` has, at the moment it finished, entered
    (and pre-stamped, when its old `pre` is at least `c0`) all its graph successors `v` with
    `c0 <= a v`.  Equivalently `pre v < post g` in every later state.  This file proves that
    graph-search frames (those in `gs`) preserve it: their loop visits or skips every successor
    and the skip conditions cannot hold for an unvisited successor. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

@[expose] def XI (c : Cfg W) (a : W → Nat) (q : PState W) : Prop :=
  ∀ g, (g, true) ∈ q.s.log → ∀ v ∈ c.gsucc g, c.c0 ≤ a v →
    (v, false) ∈ q.s.log ∧ q.s.pre v < q.s.post g

/-- an entered vertex is pre-stamped exactly when its old `pre` is at least `c0` -/
@[expose] def PRl (c : Cfg W) (a : W → Nat) (q : PState W) : Prop :=
  ∀ z ∈ q.s.vis, ((z, false) ∈ q.s.log ↔ c.c0 ≤ a z)

theorem xi_enter (c : Cfg W) (a : W → Nat) (p : PState W) (u : W) (hG : Good c.c0 p)
    (hu : u ∉ p.s.vis) (h : XI c a p) :
    XI c a (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
  intro g hg v hv hav
  have hg' : (g, true) ∈ p.s.log := by
    rcases enterStep_log c.t u p.s _ hg with m | m
    · exact m
    · simp at m
  obtain ⟨h1, h2⟩ := h g hg' v hv hav
  refine ⟨enterStep_log_sup c.t u p.s _ h1, ?_⟩
  show (enterStep c.t u p.s).pre v < (enterStep c.t u p.s).post g
  rw [enterStep_post, enterStep_pre_frame c.t u p.s hu hG.1 v (fun _ => h1)]
  exact h2

theorem xi_exit (c : Cfg W) (a : W → Nat) (q : PState W) (u : W) (hG : Good c.c0 q)
    (h : XI c a q) (hnl : (u, true) ∉ q.s.log)
    (hrdy : q.s.post u ≤ q.s.chi → ∀ v ∈ c.gsucc u, c.c0 ≤ a v → (v, false) ∈ q.s.log) :
    XI c a (⟨exitStep u q.s, q.par⟩ : PState W) := by
  intro g hg v hv hav
  rcases exitStep_log u q.s _ hg with m | m
  · obtain ⟨h1, h2⟩ := h g m v hv hav
    have hgu : g ≠ u := fun e => hnl (e ▸ m)
    refine ⟨exitStep_log_sup u q.s _ h1, ?_⟩
    show (exitStep u q.s).pre v < (exitStep u q.s).post g
    rw [exitStep_pre, exitStep_post_frame u q.s hnl g (fun _ => m)]
    exact h2
  · have hgu : g = u := by simpa using m
    rw [hgu] at hv hg ⊢
    by_cases hc : q.s.post u ≤ q.s.chi
    · have h1 := hrdy hc v hv hav
      have hex : exitStep u q.s = { q.s with post := upd q.s.post u q.s.ts, ts := q.s.ts + 1, log := q.s.log ++ [(u, true)] } := by
        unfold exitStep; rw [if_pos hc]
      refine ⟨exitStep_log_sup u q.s _ h1, ?_⟩
      show (exitStep u q.s).pre v < (exitStep u q.s).post u
      rw [exitStep_pre, hex]
      show q.s.pre v < upd q.s.post u q.s.ts u
      rw [upd_same]
      have := (hG.1.range _ h1).2
      simpa [stamp] using this
    · have hex : exitStep u q.s = q.s := by
        unfold exitStep; rw [if_neg hc]
      have hg2 : (u, true) ∈ (exitStep u q.s).log := hg
      rw [hex] at hg2
      exact absurd hg2 hnl

structure XP (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (y : W) (q : PState W) : Prop where
  st : St a b q
  gsg : GsG c a b q
  av : AncVis par0 y q
  yv : y ∈ q.s.vis
  pi : PreInv c.c0 a y q
  pr : PRl c a q
  xi : XI c a q

theorem xp_rel (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (y : W) {p q : PState W}
    (h : XP c a b par0 y p) (r : Rel c.c0 p q) (hg : GsG c a b q)
    (hpr : PreR c.c0 a p.s q.s) (hxi : XI c a q) : XP c a b par0 y q :=
  { st := st_rel h.st r
    gsg := hg
    av := fun w h1 h2 => r.2.1 w (h.av w h1 h2)
    yv := r.2.1 y h.yv
    pi := preinv_rel h.pi r
    pr := by
      intro z mz
      by_cases hz : z ∈ p.s.vis
      · rw [rel_log_iff r (z, false) hz]; exact h.pr z hz
      · exact hpr z mz hz
    xi := hxi }

theorem childStep_xp (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x) (n : Nat)
    (hf : ∀ v q, XP c a b par0 y q → v ∉ q.s.vis → v ∈ q.s.gs → cnt c q ≤ n →
      XP c a b par0 y (visit c n v q) ∧ Rel c.c0 q (visit c n v q) ∧
      (∀ g ∈ q.s.gs, g ∈ (visit c n v q).s.gs))
    (u v : W) (q : PState W) (hq : XP c a b par0 y q) (hu : u ∈ q.s.gs ∧ u ∈ q.s.vis)
    (hcnt : cnt c q ≤ n) (hv : v ∈ c.gsucc u) :
    XP c a b par0 y (childStep c (visit c n) true u v q) ∧
      Rel c.c0 q (childStep c (visit c n) true u v q) ∧
      (∀ g ∈ q.s.gs, g ∈ (childStep c (visit c n) true u v q).s.gs) ∧
      (c.c0 ≤ a v → v ∈ (childStep c (visit c n) true u v q).s.vis) := by
  by_cases hc : (overlap c q.s v && !subsetCi c q.s v && decide (v ∉ q.s.vis)) = true
  · have hnv : v ∉ q.s.vis := by simpa using (Bool.and_eq_true_iff.mp hc).2
    have hov : overlap c q.s v = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1
    rw [childStep_pull c (visit c n) u v q hc]
    have rp := pull_rel c q u v hq.pi.1
    have hc0 := called_stamped2 c a b par0 x y r C ancx q hq.st hq.av v hnv hov
    have hg' := gsg_pull c a b q u v hq.gsg hq.st hnv hc0
    have hq' : XP c a b par0 y (pull q u v) :=
      xp_rel c a b par0 y hq rp hg' (fun z mz nz => absurd mz nz) hq.xi
    obtain ⟨X, R, G⟩ := hf v (pull q u v) hq' hnv (List.mem_cons_self) hcnt
    exact ⟨X, rel_trans _ _ _ _ rp R, fun g m => G g (List.mem_cons_of_mem _ m),
      fun _ => visit_enters c C.hvs n v (pull q u v) hnv hcnt⟩
  · rw [childStep_skip c (visit c n) u v q hc]
    refine ⟨hq, rel_refl _ _ hq.pi.1, fun g m => m, fun hav => ?_⟩
    refine Classical.byContradiction fun hnv => ?_
    apply hc
    have O := C.old
    have hbu := (hq.gsg u hu.1).2
    have nf : ¬ b u < a v := by
      rcases C.nofwd u v hv with ⟨_, e⟩ | e
      · exact absurd (e ▸ hq.yv) hnv
      · exact e
    have st := hq.st v hnv
    have hab := O.ab v
    have c0e := O.c0eq
    have h1 : overlap c q.s v = true := by
      unfold overlap
      rw [st.1, st.2]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor <;> omega
    have hne : ¬ a v ≤ c.c0 := by
      have := O.abne v x
      omega
    have h2 : subsetCi c q.s v = false := by
      unfold subsetCi
      rw [st.1]
      simp [hne]
    rw [h1, h2]
    simp [hnv]

theorem fold_xp (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x) (n : Nat)
    (hf : ∀ v q, XP c a b par0 y q → v ∉ q.s.vis → v ∈ q.s.gs → cnt c q ≤ n →
      XP c a b par0 y (visit c n v q) ∧ Rel c.c0 q (visit c n v q) ∧
      (∀ g ∈ q.s.gs, g ∈ (visit c n v q).s.gs))
    (u : W) (kids : List W) (hk : ∀ v ∈ kids, v ∈ c.gsucc u) :
    ∀ acc : PState W, XP c a b par0 y acc → (u ∈ acc.s.gs ∧ u ∈ acc.s.vis) → cnt c acc ≤ n →
      XP c a b par0 y (kids.foldl (fun q v => childStep c (visit c n) true u v q) acc) ∧
      Rel c.c0 acc (kids.foldl (fun q v => childStep c (visit c n) true u v q) acc) ∧
      (∀ g ∈ acc.s.gs, g ∈ (kids.foldl (fun q v => childStep c (visit c n) true u v q) acc).s.gs) ∧
      ∀ v ∈ kids, c.c0 ≤ a v →
        v ∈ (kids.foldl (fun q v => childStep c (visit c n) true u v q) acc).s.vis := by
  induction kids with
  | nil =>
    intro acc h _ _
    exact ⟨h, rel_refl _ _ h.pi.1, fun g m => m, fun v m => absurd m List.not_mem_nil⟩
  | cons v rest ih =>
    intro acc h hu hcnt
    simp only [List.foldl_cons]
    obtain ⟨X1, R1, G1, V1⟩ := childStep_xp c a b par0 x y r C ancx n hf u v acc h hu hcnt
      (hk v List.mem_cons_self)
    have hu' : u ∈ (childStep c (visit c n) true u v acc).s.gs ∧
        u ∈ (childStep c (visit c n) true u v acc).s.vis := ⟨G1 u hu.1, R1.2.1 u hu.2⟩
    have hcnt' : cnt c (childStep c (visit c n) true u v acc) ≤ n :=
      Nat.le_trans (cnt_mono c _ _ R1.2.1) hcnt
    obtain ⟨X2, R2, G2, V2⟩ := ih (fun w m => hk w (List.mem_cons_of_mem _ m)) _ X1 hu' hcnt'
    refine ⟨X2, rel_trans _ _ _ _ R1 R2, fun g m => G2 g (G1 g m), ?_⟩
    intro w m hw
    rcases List.mem_cons.mp m with e | m'
    · subst e; exact R2.2.1 _ (V1 hw)
    · exact V2 w m' hw

theorem visit_xp (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x) :
    ∀ (n : Nat) (u : W) (p : PState W), XP c a b par0 y p → u ∉ p.s.vis → u ∈ p.s.gs →
      cnt c p ≤ n →
      XP c a b par0 y (visit c n u p) ∧ Rel c.c0 p (visit c n u p) ∧
      (∀ g ∈ p.s.gs, g ∈ (visit c n u p).s.gs) := by
  intro n
  induction n with
  | zero =>
    intro u p _ hnv _ hc
    exfalso
    have : 0 < cnt c p := List.countP_pos_iff.mpr ⟨u, C.hvs u, by simpa using hnv⟩
    omega
  | succ n ih =>
    intro u p hq hnv hgs hc
    have e1 := enter_rel c p u hq.pi.1 hnv
    have grow : ∀ z ∈ p.s.vis, z ∈ (enterStep c.t u p.s).vis := enterStep_vis c.t u p.s
    have c1 : cnt c (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) < cnt c p :=
      cnt_lt c p _ u (C.hvs u) hnv grow (enterStep_visited c.t u p.s)
    have hG1 : GsG c a b (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
      intro g mg
      have mg' : g ∈ p.s.gs := by
        have : g ∈ (enterStep c.t u p.s).gs := mg
        rwa [enterStep_gs] at this
      have := hq.gsg g mg'
      refine ⟨this.1, ?_⟩
      show b g ≤ (enterStep c.t u p.s).chi
      rw [enterStep_chi]; exact this.2
    have hp1 : XP c a b par0 y (⟨enterStep c.t u p.s, p.par⟩ : PState W) :=
      xp_rel c a b par0 y hq e1 hG1 (prer_enter c a y C.t_eq u p hq.pi hnv)
        (xi_enter c a p u hq.pi.1 hnv hq.xi)
    have hp2 : XP c a b par0 y (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) :=
      ⟨hp1.st, hp1.gsg, hp1.av, hp1.yv, hp1.pi, hp1.pr, hp1.xi⟩
    have hF := fold_xp c a b par0 x y r C ancx n
      (fun v q hq' hv hg hcq => ih v q hq' hv hg hcq) u (c.gsucc u) (fun v m => m)
      (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) hp2
      ⟨by show u ∈ (enterStep c.t u p.s).gs; rw [enterStep_gs]; exact hgs,
        enterStep_visited c.t u p.s⟩ (by omega)
    obtain ⟨FX, FR, FG, FC⟩ := hF
    generalize hφ : List.foldl (fun q v => childStep c (visit c n) true u v q)
      (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) (c.gsucc u) = φ at FX FR FG FC
    have hvis : visit c (n + 1) u p = (⟨exitStep u φ.s, φ.par⟩ : PState W) := by
      simp only [visit, enterStep_gs, hgs, decide_true, ite_true]
      rw [hφ]
    have hnl : (u, true) ∉ φ.s.log := by
      intro m
      by_cases m2 : (u, true) ∈ (enterStep c.t u p.s).log
      · rcases enterStep_log c.t u p.s _ m2 with m3 | m3
        · exact hnv (hq.pi.1.2 u m3)
        · simp at m3
      · exact (FR.2.2.2.1 _ m m2) (enterStep_visited c.t u p.s)
    have hrdy : φ.s.post u ≤ φ.s.chi → ∀ v ∈ c.gsucc u, c.c0 ≤ a v → (v, false) ∈ φ.s.log :=
      fun _ v mv hav => (FX.pr v (FC v mv hav)).mpr hav
    have hxi := xi_exit c a φ u FR.1 FX.xi hnl hrdy
    have rv := visit_rel c (n + 1) u p hq.pi.1 hnv
    have gv := visit_gsg c a b par0 x y r C ancx (n + 1) u p hq.pi.1 hq.st hq.av hq.gsg hnv
    have pv := visit_pre_rule c a y C.t_eq (n + 1) u p hq.pi hnv
    rw [hvis] at rv gv pv ⊢
    refine ⟨xp_rel c a b par0 y hq rv gv.1 pv hxi, rv, fun g m => ?_⟩
    have := FG g (by show g ∈ (enterStep c.t u p.s).gs; rw [enterStep_gs]; exact m)
    show g ∈ (exitStep u φ.s).gs
    rw [exitStep_gs]; exact this

end LNF.Reducible.DfsIns
