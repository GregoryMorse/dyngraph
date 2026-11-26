module

public import LNF.Reducible.DfsInsertionXC

public section

/-! Tree frames of the second phase (after `y`'s graph search): the exit-time cover.
    `visit_xt`: a tree frame preserves the bundle `XP` (including `XI`) and closes its subtree:
    on exit every visited vertex off the strict ancestors of `u` has its window kids visited.
    The frame's child loop keeps `CLo`/`PF`/`Ldone`; `exit_cover` then supplies the visited
    graph successors that `xi_exit` needs. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

/-- the unvisited window kids of `u` are all still to be processed -/
@[expose] def Ldone (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (u : W) (q : PState W)
    (rest : List W) : Prop :=
  ∀ k, par0 k = some u → c.c0 ≤ b k → a k ≤ q.s.chi → k ∉ q.s.vis → k ∈ rest

/-- loop state of a tree frame `u` with kids `rest` still to process -/
structure XL (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (y : W) (n : Nat) (u : W)
    (q : PState W) (rest : List W) : Prop where
  xp : XP c a b par0 y q
  env : Env c a b par0 q
  gsv : GsVis q
  cn : cnt c q ≤ n
  uv : u ∈ q.s.vis
  av : AncVis par0 u q
  rootv : c.root ∈ q.s.vis
  clo : CLo c a b par0 u q
  pf : PF c a b par0 u q
  ld : Ldone c a b par0 u q rest

theorem pf_mono (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (u : W) {q q' : PState W}
    (hv : ∀ z ∈ q.s.vis, z ∈ q'.s.vis) (hc : q'.s.chi = q.s.chi) (h : PF c a b par0 u q) :
    PF c a b par0 u q' := by
  intro k w hk hw hnv h1 h2
  rw [hc] at h2
  exact h k w hk hw (fun m => hnv (hv k m)) h1 h2

theorem anc_kid_inv {par0 : W → Option W} {u h w : W} (hk : par0 h = some u)
    (hw : Anc0 par0 w h) : w = h ∨ Anc0 par0 w u := by
  cases hw with
  | refl => exact Or.inl rfl
  | step hw' hb =>
    rw [hk] at hb
    have := Option.some.inj hb
    subst this
    exact Or.inr hw'

theorem pf_kid (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) {u h : W} {q : PState W} {rest : List W} (spre : W → Nat)
    (hyu : ¬ Anc0 par0 y u) (hk : par0 h = some u) (hhy : h ≠ y)
    (hpf : PF c a b par0 u q) (hav : AncVis par0 u q) (huv : u ∈ q.s.vis)
    (hld : Ldone c a b par0 u q (h :: rest))
    (hsort : ∀ k ∈ rest, spre h ≤ spre k) (hsh : spre h = a h)
    (hsr : ∀ k ∈ rest, k ∉ q.s.vis → spre k = a k) :
    PF c a b par0 h q := by
  have O := C.old
  intro k w hk' hw hnvk h1 h2
  rcases anc_kid_inv hk hw with e | hw'
  · subst e
    have := step_a O C.ypar hk'
    omega
  · by_cases hwu : w = u
    · subst hwu
      rcases List.mem_cons.mp (hld k hk' h1 h2 hnvk) with e | m
      · rw [e]; exact Nat.le_refl _
      · have := hsort k m
        rw [hsh, hsr k m hnvk] at this
        exact this
    · have hle := hpf k w hk' hw' hnvk h1 h2
      refine Classical.byContradiction fun hlt => ?_
      have hnest := O.nest h u hk hhy
      have hkb := O.ab k
      have hhb := O.ab h
      have hAk := lam_kid O hyu hk' hw' hwu (by omega) (by omega)
      by_cases eku : k = u
      · exact hnvk (eku ▸ huv)
      · exact hnvk (hav k hAk eku)

theorem fold_xt (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (n : Nat) (hrp : par0 c.root = none)
    (hf : ∀ (h : W) (q : PState W), XP c a b par0 y q → Env c a b par0 q → GsVis q →
      h ∉ q.s.vis → cnt c q ≤ n → AncVis par0 h q → ¬ Anc0 par0 y h → c.root ∈ q.s.vis →
      h ≠ c.root → CLx c a b par0 h q → PF c a b par0 h q →
      XP c a b par0 y (visit c n h q) ∧ Rel c.c0 q (visit c n h q) ∧
        (visit c n h q).s.chi = q.s.chi ∧ (visit c n h q).s.gs = q.s.gs ∧
        (visit c n h q).par = q.par ∧ CLx c a b par0 h (visit c n h q))
    (u : W) (hyu : ¬ Anc0 par0 y u) (spre : W → Nat) (kids : List W)
    (hk : ∀ k ∈ kids, par0 k = some u) :
    kids.Pairwise (fun p q => spre p ≤ spre q) →
    ∀ acc : PState W, XL c a b par0 y n u acc kids →
      (∀ w ∈ kids, w ∉ acc.s.vis → spre w = a w) →
      XL c a b par0 y n u (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc) [] ∧
      Rel c.c0 acc (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc) ∧
      (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc).s.chi = acc.s.chi ∧
      (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc).s.gs = acc.s.gs ∧
      (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc).par = acc.par := by
  induction kids with
  | nil =>
    intro _ acc L _
    exact ⟨L, rel_refl _ _ L.env.good, rfl, rfl, rfl⟩
  | cons h rest ih =>
    intro hsort acc L hs
    simp only [List.foldl_cons]
    have hkh : par0 h = some u := hk h List.mem_cons_self
    have hkr : ∀ k ∈ rest, par0 k = some u := fun k m => hk k (List.mem_cons_of_mem _ m)
    have hsr := (List.pairwise_cons.mp hsort).2
    have hsl := (List.pairwise_cons.mp hsort).1
    by_cases hc : (overlap c acc.s h && decide (h ∉ acc.s.vis)) = true
    · have hnv : h ∉ acc.s.vis := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
      have hcs : childStep c (visit c n) false u h acc = visit c n h acc := by
        unfold childStep
        simp only [Bool.false_eq_true, ite_false]
        rw [if_pos hc]
      rw [hcs]
      have hhy : h ≠ y := fun e => hnv (e ▸ L.xp.yv)
      have hhr : h ≠ c.root := fun e => by rw [e, hrp] at hkh; cases hkh
      have hAh : AncVis par0 h acc := ancvis_child hkh L.uv L.av
      have hyh : ¬ Anc0 par0 y h := by
        intro hy
        rcases anc_kid_inv hkh hy with e | e
        · exact hhy e.symm
        · exact hyu e
      have hclx : CLx c a b par0 h acc := by
        intro w hw hcase k hk2 hb ha
        rcases hcase with e | hn
        · exact absurd (e ▸ hw) hnv
        · refine L.clo w hw (fun hwu => hn ?_) k hk2 hb ha
          exact Anc0.step hwu hkh
      have hpfh : PF c a b par0 h acc :=
        pf_kid c a b par0 x y r C spre hyu hkh hhy L.pf L.av L.uv L.ld
          (fun k m => (List.pairwise_cons.mp hsort).1 k m)
          (hs h List.mem_cons_self hnv)
          (fun k m nv => hs k (List.mem_cons_of_mem _ m) nv)
      obtain ⟨X, R, S1, S2, S3, CX⟩ := hf h acc L.xp L.env L.gsv hnv L.cn hAh hyh L.rootv hhr hclx
        hpfh
      have vm := R.2.1
      have Eq' := visit_env c a b par0 C.hroot n h acc L.env hnv
      have hent := visit_enters c C.hvs n h acc hnv L.cn
      have L' : XL c a b par0 y n u (visit c n h acc) rest := by
        refine ⟨X, Eq', ?_, Nat.le_trans (cnt_mono c _ _ vm) L.cn, vm u L.uv,
          fun w h1 h2 => vm w (L.av w h1 h2), vm _ L.rootv, ?_,
          pf_mono c a b par0 u vm S1 L.pf, ?_⟩
        · intro g mg
          rw [S2] at mg
          exact vm g (L.gsv g mg)
        · intro w hw hn k hk2 hb ha
          refine CX w hw ?_ k hk2 hb ha
          by_cases e : w = h
          · exact Or.inl e
          · refine Or.inr (fun hwh => hn ?_)
            rcases anc_kid_inv hkh hwh with e2 | e2
            · exact absurd e2 e
            · exact e2
        · intro k hk2 hb ha hnk
          have hnk' : k ∉ acc.s.vis := fun m => hnk (vm k m)
          rw [S1] at ha
          rcases List.mem_cons.mp (L.ld k hk2 hb ha hnk') with e | m
          · exact absurd (e ▸ hent) hnk
          · exact m
      obtain ⟨F1, F2, F3, F4, F5⟩ := ih hkr hsr (visit c n h acc) L'
        (fun w m nv => hs w (List.mem_cons_of_mem _ m) (fun m2 => nv (vm w m2)))
      exact ⟨F1, rel_trans _ _ _ _ R F2, F3.trans S1, F4.trans S2, F5.trans S3⟩
    · have hchild : childStep c (visit c n) false u h acc = acc := by
        unfold childStep
        simp only [Bool.false_eq_true, ite_false]
        rw [if_neg hc]
      rw [hchild]
      have L' : XL c a b par0 y n u acc rest := by
        refine ⟨L.xp, L.env, L.gsv, L.cn, L.uv, L.av, L.rootv, L.clo, L.pf, ?_⟩
        intro k hk2 hb ha hnk
        rcases List.mem_cons.mp (L.ld k hk2 hb ha hnk) with e | m
        · exfalso
          rw [e] at hnk ha hb
          apply hc
          have st := L.env.stamps h hnk
          unfold overlap
          rw [st.1, st.2]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨ha, hb⟩, hnk⟩
        · exact m
      exact ih hkr hsr acc L' (fun w m nv => hs w (List.mem_cons_of_mem _ m) nv)

theorem visit_xt (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (hrp : par0 c.root = none) (htot : ∀ v, v ≠ c.root → ∃ w, par0 v = some w) :
    ∀ (n : Nat) (u : W) (p : PState W), XP c a b par0 y p → Env c a b par0 p → GsVis p →
      u ∉ p.s.vis → cnt c p ≤ n → AncVis par0 u p → ¬ Anc0 par0 y u → c.root ∈ p.s.vis →
      u ≠ c.root → CLx c a b par0 u p → PF c a b par0 u p →
      XP c a b par0 y (visit c n u p) ∧ Rel c.c0 p (visit c n u p) ∧
        (visit c n u p).s.chi = p.s.chi ∧ (visit c n u p).s.gs = p.s.gs ∧
        (visit c n u p).par = p.par ∧ CLx c a b par0 u (visit c n u p) := by
  intro n
  induction n with
  | zero =>
    intro u p _ _ _ hnv hc
    exfalso
    have : 0 < cnt c p := List.countP_pos_iff.mpr ⟨u, C.hvs u, by simpa using hnv⟩
    omega
  | succ n ih =>
    intro u p hq E G hnv hc hAu hyu hroot hur hcl hpf
    have O := C.old
    have hng : u ∉ p.s.gs := fun m => hnv (G u m)
    have hgf : decide (u ∈ p.s.gs) = false := decide_eq_false hng
    have e1 := enter_rel c p u hq.pi.1 hnv
    have grow : ∀ z ∈ p.s.vis, z ∈ (enterStep c.t u p.s).vis := enterStep_vis c.t u p.s
    have c1 : cnt c (⟨enterStep c.t u p.s, p.par⟩ : PState W) < cnt c p :=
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
    have E1 := env_enter c a b par0 u p E hnv
    have G1 : GsVis (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
      intro g mg
      have mg' : g ∈ p.s.gs := by
        have : g ∈ (enterStep c.t u p.s).gs := mg
        rwa [enterStep_gs] at this
      exact grow g (G g mg')
    have kidsPar : ∀ k ∈ kidsOf c.vs (enterStep c.t u p.s).pre p.par u, par0 k = some u := by
      intro k m
      rcases E.pi k u (mem_kidsOf_par _ _ _ _ _ m) hnv with e | e
      · exact absurd e hur
      · exact e
    have L0 : XL c a b par0 y n u (⟨enterStep c.t u p.s, p.par⟩ : PState W)
        (kidsOf c.vs (enterStep c.t u p.s).pre p.par u) := by
      refine ⟨hp1, E1, G1, by omega, enterStep_visited c.t u p.s,
        fun w h1 h2 => grow w (hAu w h1 h2), grow _ hroot, ?_,
        pf_mono c a b par0 u grow (enterStep_chi c.t u p.s) hpf, ?_⟩
      · intro w hw hn k hk hb ha
        have ha' : a k ≤ p.s.chi := by
          have : a k ≤ (enterStep c.t u p.s).chi := ha
          rwa [enterStep_chi] at this
        have hwp : w ∈ p.s.vis := by
          rcases enterStep_vis_sub c.t u p.s w hw with e | e
          · exact absurd (by rw [e]; exact Anc0.refl u) hn
          · exact e
        exact grow k (hcl w hwp (Or.inr hn) k hk hb ha')
      · intro k hk hb ha hnk
        have hnk' : k ∉ p.s.vis := fun m => hnk (grow k m)
        have ha' : a k ≤ p.s.chi := by
          have : a k ≤ (enterStep c.t u p.s).chi := ha
          rwa [enterStep_chi] at this
        have hkg : k ∉ p.s.gs := fun m => hnk' (G k m)
        exact mem_kidsOf_of _ _ _ _ _ (C.hvs k) (E.pi2 k u hk hnv hnk' hkg)
    have F := fold_xt c a b par0 x y r C n hrp
      (fun h q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => ih h q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
      u hyu (enterStep c.t u p.s).pre _ kidsPar (kidsOf_sorted _ _ _ _) _ L0
      (fun w _ nv => (E1.stamps w nv).1)
    obtain ⟨FL, FR, _, _, _⟩ := F
    generalize hφ : List.foldl (fun q v => childStep c (visit c n) false u v q)
      (⟨enterStep c.t u p.s, p.par⟩ : PState W)
      (kidsOf c.vs (enterStep c.t u p.s).pre p.par u) = φ at FL FR
    have hvis : visit c (n + 1) u p = (⟨exitStep u φ.s, φ.par⟩ : PState W) := by
      simp only [visit, enterStep_gs, hgf, Bool.false_eq_true, ite_false]
      rw [hφ]
    have hu1 : u ∈ (enterStep c.t u p.s).vis := enterStep_visited c.t u p.s
    have hnl : (u, true) ∉ φ.s.log := by
      intro m
      by_cases m2 : (u, true) ∈ (enterStep c.t u p.s).log
      · rcases enterStep_log c.t u p.s _ m2 with m3 | m3
        · exact hnv (hq.pi.1.2 u m3)
        · simp at m3
      · exact (FR.2.2.2.1 _ m m2) hu1
    have hpost : φ.s.post u = b u := by
      have := FR.2.2.2.2.2.2 u (fun m => by
        by_cases m2 : (u, true) ∈ (⟨enterStep c.t u p.s, p.par⟩ : PState W).s.log
        · exact m2
        · exact absurd hu1 (FR.2.2.2.1 _ m m2))
      rw [this]
      show (enterStep c.t u p.s).post u = b u
      rw [enterStep_post]
      exact (E.stamps u hnv).2
    have hclx : CLx c a b par0 u φ := by
      intro w hw hcase k hk hb ha
      by_cases hwu : w = u
      · exact Classical.byContradiction fun hn => List.not_mem_nil (FL.ld k (hwu ▸ hk) hb ha hn)
      · rcases hcase with e | hn
        · exact absurd e hwu
        · exact FL.clo w hw hn k hk hb ha
    have hrdy : φ.s.post u ≤ φ.s.chi → ∀ v ∈ c.gsucc u, c.c0 ≤ a v → (v, false) ∈ φ.s.log := by
      intro hcond v mv hav
      have hv : v ∈ φ.s.vis := by
        rcases C.nofwd u v mv with ⟨_, hvy⟩ | hnf
        · rw [hvy]; exact FL.xp.yv
        · rw [hpost] at hcond
          exact exit_cover c a b par0 x y r C ancx u φ FL.xp.av FL.xp.yv FL.av FL.uv hyu FL.rootv
            htot hclx FL.pf v hav (by omega) (by omega)
      exact (FL.xp.pr v hv).mpr hav
    have hxi := xi_exit c a φ u FR.1 FL.xp.xi hnl hrdy
    have rv := visit_rel c (n + 1) u p hq.pi.1 hnv
    have gv := visit_gsg c a b par0 x y r C ancx (n + 1) u p hq.pi.1 hq.st hq.av hq.gsg hnv
    have pv := visit_pre_rule c a y C.t_eq (n + 1) u p hq.pi hnv
    have ts := visit_tree_stable c (n + 1) u p G hnv
    rw [hvis] at rv gv pv ts ⊢
    refine ⟨xp_rel c a b par0 y hq rv gv.1 pv hxi, rv, ts.1, ts.2.1, ts.2.2, ?_⟩
    intro w hw hcase k hk hb ha
    have hw' : w ∈ φ.s.vis := by
      have : w ∈ (exitStep u φ.s).vis := hw
      rwa [exitStep_vis] at this
    have ha' : a k ≤ φ.s.chi := by
      have : a k ≤ (exitStep u φ.s).chi := ha
      rwa [exitStep_chi] at this
    have := hclx w hw' hcase k hk hb ha'
    show k ∈ (exitStep u φ.s).vis
    rw [exitStep_vis]
    exact this

end LNF.Reducible.DfsIns
