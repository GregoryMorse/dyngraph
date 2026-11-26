module

public import LNF.Reducible.DfsInsertionXT
import LNF.Reducible.DfsInsertionRun

public section

/-! Chain-phase ingredients of the exit-time cover: the chain vertices are visited once `y` is
    done, chain frames satisfy `PF` structurally, an exit step preserves `XP`, and the call on
    `y` itself (entered from a pristine state) yields `XP` and closes its graph subtree. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

theorem chain_vis (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (q : PState W) (hA : AncVis par0 y q) :
    ∀ w, a w < c.c0 → c.c0 ≤ b w → w ∈ q.s.vis := by
  have O := C.old
  have c0e := O.c0eq
  have hxy : x ≠ y := fun e => by
    subst e
    have := O.ab x
    have := O.fwd
    omega
  intro w h1 h2
  by_cases hbw : b w = c.c0
  · have : w = x := O.binj _ _ (by omega)
    rw [this]
    exact hA x (Anc0.step (Anc0.refl x) C.ypar) hxy
  · obtain ⟨g1, g2⟩ := chain_anc O ancx w h1 (by omega)
    have hwy : w ≠ y := fun e => by
      rw [e] at g1
      have := O.fwd
      have := O.ab x
      omega
    exact hA w (Anc0.step (ancx w g1 g2) C.ypar) hwy

theorem pf_chain (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) {u : W} {q : PState W} (hyu : ¬ Anc0 par0 y u)
    (hau : a u < c.c0) (hAu : AncVis par0 u q) : PF c a b par0 u q := by
  have O := C.old
  intro k w hk hw hnv h1 _
  refine Classical.byContradiction fun hlt => ?_
  by_cases hwu : w = u
  · subst hwu
    have := step_a O C.ypar hk
    omega
  · have hub := O.ab u
    have hAk := lam_kid O hyu hk hw hwu (by omega) (by omega)
    have hne : k ≠ u := fun e => by rw [e] at hlt; omega
    exact hnv (hAu k hAk hne)

theorem xp_exit (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (y : W) {φ : PState W}
    (h : XP c a b par0 y φ) (u : W) (huv : u ∈ φ.s.vis) (hnl : (u, true) ∉ φ.s.log)
    (hxi : XI c a (⟨exitStep u φ.s, φ.par⟩ : PState W)) :
    XP c a b par0 y (⟨exitStep u φ.s, φ.par⟩ : PState W) := by
  have hlog : ∀ e ∈ (exitStep u φ.s).log, e ∈ φ.s.log ∨ e = (u, true) := fun e m =>
    exitStep_log u φ.s e m
  have hpost : ∀ v, v ∉ φ.s.vis → (exitStep u φ.s).post v = φ.s.post v := by
    intro v nv
    refine exitStep_post_frame u φ.s hnl v (fun m => ?_)
    rcases hlog _ m with m2 | m2
    · exact m2
    · exfalso
      have : v = u := by simpa using congrArg Prod.fst m2
      exact nv (this ▸ huv)
  have hgood : Good c.c0 (⟨exitStep u φ.s, φ.par⟩ : PState W) := by
    refine ⟨exitStep_inv c.c0 u φ.s h.pi.1.1 hnl, ?_⟩
    intro v m
    show v ∈ (exitStep u φ.s).vis
    rw [exitStep_vis]
    rcases hlog _ m with m2 | m2
    · exact h.pi.1.2 v m2
    · have : v = u := by simpa using congrArg Prod.fst m2
      rw [this]; exact huv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hxi⟩
  · intro v nv
    have nv' : v ∉ φ.s.vis := by
      intro m; apply nv; show v ∈ (exitStep u φ.s).vis; rw [exitStep_vis]; exact m
    refine ⟨?_, ?_⟩
    · show (exitStep u φ.s).pre v = a v
      rw [exitStep_pre]
      exact (h.st v nv').1
    · show (exitStep u φ.s).post v = b v
      rw [hpost v nv']
      exact (h.st v nv').2
  · intro g mg
    have mg' : g ∈ φ.s.gs := by
      have : g ∈ (exitStep u φ.s).gs := mg
      rwa [exitStep_gs] at this
    have := h.gsg g mg'
    refine ⟨this.1, ?_⟩
    show b g ≤ (exitStep u φ.s).chi
    rw [exitStep_chi]; exact this.2
  · intro w h1 h2
    show w ∈ (exitStep u φ.s).vis
    rw [exitStep_vis]; exact h.av w h1 h2
  · show y ∈ (exitStep u φ.s).vis
    rw [exitStep_vis]; exact h.yv
  · refine ⟨hgood, ?_, ?_, ?_⟩
    · intro v nv
      have nv' : v ∉ φ.s.vis := by
        intro m; apply nv; show v ∈ (exitStep u φ.s).vis; rw [exitStep_vis]; exact m
      show (exitStep u φ.s).pre v = a v
      rw [exitStep_pre]
      exact h.pi.2.1 v nv'
    · show y ∈ (exitStep u φ.s).vis
      rw [exitStep_vis]; exact h.yv
    · show (exitStep u φ.s).pre y = c.c0
      rw [exitStep_pre]; exact h.pi.2.2.2
  · intro z mz
    have mz' : z ∈ φ.s.vis := by
      have : z ∈ (exitStep u φ.s).vis := mz
      rwa [exitStep_vis] at this
    constructor
    · intro m
      rcases hlog _ m with m2 | m2
      · exact (h.pr z mz').mp m2
      · exact absurd (congrArg Prod.snd m2) (by simp)
    · intro hz
      exact exitStep_log_sup u φ.s _ ((h.pr z mz').mpr hz)

/-- the call on `y` from a pristine state: `XP` afterwards, and the graph subtree is closed -/
theorem call_y_xp (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x) :
    ∀ (n : Nat) (p : PState W), Env c a b par0 p → Pr b par0 y p → AncVis par0 y p →
      cnt c p ≤ n → p.s.log = [] → (∀ z ∈ p.s.vis, Anc0 par0 z y) →
      XP c a b par0 y (visit c n y p) ∧ Rel c.c0 p (visit c n y p) ∧
        CLx c a b par0 y (visit c n y p) := by
  intro n p E hPr A hcnt hlog hCh
  have O := C.old
  have hnv := hPr.2.1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    cases n with
    | zero =>
      exfalso
      have : 0 < cnt c p := List.countP_pos_iff.mpr ⟨y, C.hvs y, by simpa using hnv⟩
      omega
    | succ m => exact ⟨m, rfl⟩
  have hay : c.c0 ≤ a y := by have := O.fwd; have := O.ab x; have := O.c0eq; omega
  have hgs : y ∈ p.s.gs := by rw [hPr.1]; simp
  have hts : p.s.ts = c.c0 := by
    have := E.good.1.len
    rw [hlog] at this
    simpa using this
  have e1 := enter_rel c p y E.good hnv
  have E2 := env_enter_clear c a b par0 C.hroot y p E hnv
  have grow : ∀ z ∈ p.s.vis, z ∈ (enterStep c.t y p.s).vis := enterStep_vis c.t y p.s
  have c1 : cnt c (⟨enterStep c.t y p.s, clearKids c.root p.par y⟩ : PState W) < cnt c p :=
    cnt_lt c p _ y (C.hvs y) hnv grow (enterStep_visited c.t y p.s)
  have hy1 : y ∈ (enterStep c.t y p.s).vis := enterStep_visited c.t y p.s
  have hif : p.s.pre c.t ≤ p.s.pre y := by rw [C.t_eq]; exact Nat.le_refl _
  have hlog1 : (enterStep c.t y p.s).log = [(y, false)] := by
    unfold enterStep
    rw [if_pos hif, hlog]
    rfl
  have hpre1 : (enterStep c.t y p.s).pre y = c.c0 := by
    unfold enterStep
    rw [C.t_eq]
    simp [upd_same, hts]
  have hp2 : XP c a b par0 y (⟨enterStep c.t y p.s, clearKids c.root p.par y⟩ : PState W) := by
    refine ⟨E2.stamps, ?_, ?_, hy1, ⟨E2.good, fun v nv => (E2.stamps v nv).1, hy1, hpre1⟩, ?_, ?_⟩
    · intro g mg
      have mg' : g ∈ p.s.gs := by
        have : g ∈ (enterStep c.t y p.s).gs := mg
        rwa [enterStep_gs] at this
      rw [hPr.1] at mg'
      have : g = y := by simpa using mg'
      rw [this]
      refine ⟨hay, ?_⟩
      show b y ≤ (enterStep c.t y p.s).chi
      rw [enterStep_chi, hPr.2.2.2]
      exact Nat.le_refl _
    · intro w h1 h2
      exact grow w (A w h1 h2)
    · intro z mz
      rcases enterStep_vis_sub c.t y p.s z mz with e | e
      · subst e
        constructor
        · intro _; exact hay
        · intro _
          show (z, false) ∈ (enterStep c.t z p.s).log
          rw [hlog1]; simp
      · have hzy : z ≠ y := fun h => hnv (h ▸ e)
        have hax := anc_a O C.ypar (anc_last C.ypar (hCh z e) hzy)
        have := O.ab x
        have := O.c0eq
        constructor
        · intro m'
          have m'' : (z, false) ∈ (enterStep c.t y p.s).log := m'
          rw [hlog1] at m''
          simp at m''
          exact absurd m'' hzy
        · intro h; omega
    · intro g hg
      have hg' : (g, true) ∈ (enterStep c.t y p.s).log := hg
      rw [hlog1] at hg'
      simp at hg'
  have hF := fold_xp c a b par0 x y r C ancx m
    (fun v q hq' hv hg hcq => visit_xp c a b par0 x y r C ancx m v q hq' hv hg hcq) y
    (c.gsucc y) (fun v m => m)
    (⟨enterStep c.t y p.s, clearKids c.root p.par y⟩ : PState W) hp2
    ⟨by show y ∈ (enterStep c.t y p.s).gs; rw [enterStep_gs]; exact hgs, hy1⟩ (by omega)
  obtain ⟨FX, FR, FG, FC⟩ := hF
  generalize hφ : List.foldl (fun q v => childStep c (visit c m) true y v q)
    (⟨enterStep c.t y p.s, clearKids c.root p.par y⟩ : PState W) (c.gsucc y) = φ
    at FX FR FG FC
  have hvis : visit c (m + 1) y p = (⟨exitStep y φ.s, φ.par⟩ : PState W) := by
    simp only [visit, enterStep_gs, hgs, decide_true, ite_true]
    rw [hφ]
  have hnl : (y, true) ∉ φ.s.log := by
    intro m'
    by_cases m2 : (y, true) ∈ (enterStep c.t y p.s).log
    · rw [hlog1] at m2
      simp at m2
    · exact (FR.2.2.2.1 _ m' m2) hy1
  have hrdy : φ.s.post y ≤ φ.s.chi → ∀ v ∈ c.gsucc y, c.c0 ≤ a v → (v, false) ∈ φ.s.log :=
    fun _ v mv hav => (FX.pr v (FC v mv hav)).mpr hav
  have hxi := xi_exit c a φ y FR.1 FX.xi hnl hrdy
  have hxp := xp_exit c a b par0 y FX y (FR.2.1 y hy1) hnl hxi
  have rv := visit_rel c (m + 1) y p E.good hnv
  obtain ⟨_, Dn, Cv⟩ := call_y c a b par0 x y r C ancx (m + 1) p E hPr A hcnt
  have hCL : CLx c a b par0 y (visit c (m + 1) y p) := by
    intro w hw hcase k hk hb ha
    have hwp : w ∉ p.s.vis := by
      intro mw
      have hwy := hCh w mw
      rcases hcase with e | hn
      · exact hnv (e ▸ mw)
      · exact hn hwy
    by_cases hc0 : c.c0 ≤ a k
    · exact Cv w hw hwp k hk hc0 ha
    · exact chain_vis c a b par0 x y r C ancx _ Dn.2.2.2.2.2.2 k (by omega) hb
  rw [hvis] at rv hCL ⊢
  exact ⟨hxp, rv, hCL⟩

end LNF.Reducible.DfsIns
