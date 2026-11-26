module

public import LNF.Reducible.DfsInsertionXY

public section

/-! The pristine chain with the exit-time cover: a chain frame skips its pre-chain kids (they end
    before `c0`), calls the chain child (`y`'s graph phase at the bottom), then runs its later
    kids as phase-2 tree frames (`fold_xt`).  On exit `exit_cover` supplies the visited
    successors that `xi_exit` needs. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

theorem fold_desc_X (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (hrp : par0 c.root = none) (htot : ∀ v, v ≠ c.root → ∃ w, par0 v = some w) (n : Nat)
    (ihX : ∀ (w : W) (q : PState W), Anc0 par0 w y → w ≠ y → Env c a b par0 q → Pr b par0 y q →
      PV par0 y w q → w ∉ q.s.vis → AncVis par0 w q → q.s.log = [] → (∀ z, q.s.pre z = a z) →
      (∀ z ∈ q.s.vis, Anc0 par0 z y) → (w = c.root ∨ c.root ∈ q.s.vis) → cnt c q ≤ n →
      XP c a b par0 y (visit c n w q) ∧ Rel c.c0 q (visit c n w q) ∧
        CLx c a b par0 w (visit c n w q))
    (u : W) (hu : Anc0 par0 u y) (hne : u ≠ y) (spre : W → Nat) (p2 : PState W) (kids : List W)
    (hk : ∀ k ∈ kids, par0 k = some u) :
    kids.Pairwise (fun p q => spre p ≤ spre q) →
    DInv c a b par0 x y r u n p2 → (Pr b par0 y p2 ∧ PV par0 y u p2) → p2.s.log = [] →
    (∀ z, p2.s.pre z = a z) → (∀ z ∈ p2.s.vis, Anc0 par0 z y) → c.root ∈ p2.s.vis →
    (∀ w ∈ kids, w ∉ p2.s.vis → spre w = a w) → (∃ k ∈ kids, Anc0 par0 k y) →
    (∀ k, par0 k = some u → c.c0 ≤ b k → k ∉ p2.s.vis → k ∈ kids) →
    XL c a b par0 y n u (kids.foldl (fun q v => childStep c (visit c n) false u v q) p2) [] ∧
      Rel c.c0 p2 (kids.foldl (fun q v => childStep c (visit c n) false u v q) p2) := by
  have O := C.old
  have c0e := O.c0eq
  have hyu : ¬ Anc0 par0 y u := by
    intro h
    have h1 := anc_a O C.ypar h
    have h2 := anc_a O C.ypar hu
    exact hne (O.ainj _ _ (Nat.le_antisymm h2 h1))
  have hau : a u < c.c0 := by
    have h1 := anc_a O C.ypar (anc_last C.ypar hu hne)
    have := O.ab x
    omega
  induction kids with
  | nil => intro _ _ _ _ _ _ _ _ ⟨k, mk, _⟩ _; exact absurd mk List.not_mem_nil
  | cons h rest ihk =>
    intro hsort hD hPP hlog hId hCh hroot hs hex hLd
    obtain ⟨hPr, hPV⟩ := hPP
    have hkr : ∀ k ∈ rest, par0 k = some u := fun k m => hk k (List.mem_cons_of_mem _ m)
    have hsr := (List.pairwise_cons.mp hsort).2
    simp only [List.foldl_cons]
    by_cases hanc : Anc0 par0 h y
    · have hkh : par0 h = some u := hk h List.mem_cons_self
      have hc := cond_true_of_anc c a b par0 x y r u h C p2 hD.1 hPr hPV hkh hanc
      have hnv : h ∉ p2.s.vis := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
      have hcs : childStep c (visit c n) false u h p2 = visit c n h p2 := by
        unfold childStep
        simp only [Bool.false_eq_true, ite_false]
        rw [if_pos hc]
      rw [hcs]
      have hAV2 := ancvis_child hkh hD.2.1 hD.2.2.1
      have hPV2 : PV par0 y h p2 := fun z hz hzy => Anc0.step (hPV z hz hzy) hkh
      have SC : XP c a b par0 y (visit c n h p2) ∧ Rel c.c0 p2 (visit c n h p2) ∧
          CLx c a b par0 h (visit c n h p2) ∧ Env c a b par0 (visit c n h p2) ∧
          DnF c a b par0 x y r (visit c n h p2) := by
        by_cases hvy : h = y
        · subst hvy
          obtain ⟨X, R, CL⟩ := call_y_xp c a b par0 x h r C ancx n p2 hD.1 hPr hAV2 hD.2.2.2.1
            hlog hCh
          obtain ⟨E1, D1, _⟩ := call_y c a b par0 x h r C ancx n p2 hD.1 hPr hAV2 hD.2.2.2.1
          exact ⟨X, R, CL, E1, D1⟩
        · obtain ⟨X, R, CL⟩ := ihX h p2 hanc hvy hD.1 hPr hPV2 hnv hAV2 hlog hId hCh (Or.inr hroot)
            hD.2.2.2.1
          obtain ⟨E1, D1⟩ := descent c a b par0 x y r C ancx n h p2 hanc hvy hD.1 hPr hPV2 hnv hAV2
            hD.2.2.2.1
          exact ⟨X, R, CL, E1, D1⟩
      obtain ⟨X, R, CL, E1, D1⟩ := SC
      have vm := R.2.1
      have hent := visit_enters c C.hvs n h p2 hnv hD.2.2.2.1
      have L : XL c a b par0 y n u (visit c n h p2) rest := by
        have hAu' : AncVis par0 u (visit c n h p2) := fun w h1 h2 => vm w (hD.2.2.1 w h1 h2)
        refine ⟨X, E1, D1.2.2.2.1, Nat.le_trans (cnt_mono c _ _ vm) hD.2.2.2.1,
          vm u hD.2.1, hAu', vm _ hroot, ?_, pf_chain c a b par0 x y r C hyu hau hAu', ?_⟩
        · intro w hw hn k hk2 hb ha
          refine CL w hw ?_ k hk2 hb ha
          by_cases e : w = h
          · exact Or.inl e
          · refine Or.inr (fun hwh => hn ?_)
            rcases anc_kid_inv hkh hwh with e2 | e2
            · exact absurd e2 e
            · exact e2
        · intro k hk2 hb _ hnk
          have hnk' : k ∉ p2.s.vis := fun m => hnk (vm k m)
          rcases List.mem_cons.mp (hLd k hk2 hb hnk') with e | m
          · exact absurd (e ▸ hent) hnk
          · exact m
      obtain ⟨FL, FR, _, _, _⟩ := fold_xt c a b par0 x y r C n hrp
        (fun h' q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
          visit_xt c a b par0 x y r C ancx hrp htot n h' q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
        u hyu spre rest hkr (List.pairwise_cons.mp hsort).2 (visit c n h p2) L
        (fun w m nv => hs w (List.mem_cons_of_mem _ m) (fun m2 => nv (vm w m2)))
      exact ⟨FL, rel_trans _ _ _ _ R FR⟩
    · have hex2 : ∃ k ∈ rest, Anc0 par0 k y := by
        obtain ⟨k, mk, hky⟩ := hex
        rcases List.mem_cons.mp mk with e | m2
        · subst e; exact absurd hky hanc
        · exact ⟨k, m2, hky⟩
      have hkh : par0 h = some u := hk h List.mem_cons_self
      have hchild : childStep c (visit c n) false u h p2 = p2 ∧ (h ∉ p2.s.vis → b h < c.c0) := by
        by_cases hvh : h ∈ p2.s.vis
        · refine ⟨?_, fun hn => absurd hvh hn⟩
          unfold childStep
          simp only [Bool.false_eq_true, ite_false]
          rw [if_neg (by simp [hvh])]
        · have hb := na_below c a b par0 x y r C ancx u h hkh hanc
            (na_head c a b par0 x y r C u h p2 spre rest hPV hkr hex2
              (fun k mk => (List.pairwise_cons.mp hsort).1 k mk)
              (hs h List.mem_cons_self hvh)
              (fun k mk nv => hs k (List.mem_cons_of_mem _ mk) nv))
          have e2 : ¬ c.c0 ≤ p2.s.post h := by
            rw [(hD.1.stamps h hvh).2]; omega
          refine ⟨?_, fun _ => hb⟩
          unfold childStep
          simp only [Bool.false_eq_true, ite_false]
          rw [if_neg (by simp [overlap, e2])]
      rw [hchild.1]
      exact ihk hkr hsr hD ⟨hPr, hPV⟩ hlog hId hCh hroot
        (fun w m nv => hs w (List.mem_cons_of_mem _ m) nv) hex2
        (fun k hk2 hb hnk => by
          rcases List.mem_cons.mp (hLd k hk2 hb hnk) with e | m
          · exfalso
            rw [e] at hnk hb
            have := hchild.2 hnk
            omega
          · exact m)

theorem descentX (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (hrp : par0 c.root = none) (htot : ∀ v, v ≠ c.root → ∃ w, par0 v = some w) :
    ∀ (n : Nat) (u : W) (p : PState W), Anc0 par0 u y → u ≠ y → Env c a b par0 p →
      Pr b par0 y p → PV par0 y u p → u ∉ p.s.vis → AncVis par0 u p → p.s.log = [] →
      (∀ z, p.s.pre z = a z) → (∀ z ∈ p.s.vis, Anc0 par0 z y) →
      (u = c.root ∨ c.root ∈ p.s.vis) → cnt c p ≤ n →
      XP c a b par0 y (visit c n u p) ∧ Rel c.c0 p (visit c n u p) ∧
        CLx c a b par0 u (visit c n u p) := by
  intro n
  induction n with
  | zero =>
    intro u p _ _ _ _ _ hnv _ _ _ _ _ hc
    exfalso
    have : 0 < cnt c p := List.countP_pos_iff.mpr ⟨u, C.hvs u, by simpa using hnv⟩
    omega
  | succ n ih =>
    intro u p hanc huy E hPr hPV hnv hAV hlog hId hCh hrt hc
    have O := C.old
    obtain ⟨hgs, hyv, hpar, hchi⟩ := hPr
    have hng : u ∉ p.s.gs := by rw [hgs]; simpa using huy
    have hgf : decide (u ∈ p.s.gs) = false := decide_eq_false hng
    have E1 := env_enter c a b par0 u p E hnv
    have grow : ∀ z ∈ p.s.vis, z ∈ (enterStep c.t u p.s).vis := enterStep_vis c.t u p.s
    have c1 : cnt c (⟨enterStep c.t u p.s, p.par⟩ : PState W) < cnt c p :=
      cnt_lt c p _ u (C.hvs u) hnv grow (enterStep_visited c.t u p.s)
    have hPr1 : Pr b par0 y (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
      refine ⟨?_, ?_, hpar, ?_⟩
      · show (enterStep c.t u p.s).gs = [y]; rw [enterStep_gs]; exact hgs
      · intro m
        rcases enterStep_vis_sub c.t u p.s y m with e | e
        · exact huy e.symm
        · exact hyv e
      · show (enterStep c.t u p.s).chi = b y; rw [enterStep_chi]; exact hchi
    have hPV1 : PV par0 y u (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
      intro z hz hzy
      rcases enterStep_vis_sub c.t u p.s z hz with e | e
      · rw [e]; exact Anc0.refl u
      · exact hPV z e hzy
    have hnstamp : ¬ p.s.pre c.t ≤ p.s.pre u := by
      have hau : a u < a y := by
        have h1 := anc_a O C.ypar hanc
        exact Nat.lt_of_le_of_ne h1 (fun e => huy (O.ainj _ _ e))
      rw [C.t_eq, (E.stamps y hyv).1, (E.stamps u hnv).1]; omega
    have hlog0 : (enterStep c.t u p.s).log = [] := by
      unfold enterStep
      rw [if_neg hnstamp]
      exact hlog
    have hpre0 : (enterStep c.t u p.s).pre = p.s.pre := by
      unfold enterStep
      rw [if_neg hnstamp]
    have D0 : DInv c a b par0 x y r u n (⟨enterStep c.t u p.s, p.par⟩ : PState W) :=
      ⟨E1, enterStep_visited c.t u p.s, fun w hw hne => grow w (hAV w hw hne),
        by omega, Or.inl ⟨hPr1, hPV1⟩⟩
    have kidsPar : ∀ k ∈ kidsOf c.vs (enterStep c.t u p.s).pre p.par u, par0 k = some u := by
      intro k m
      rw [← hpar]
      exact mem_kidsOf_par _ _ _ _ _ m
    obtain ⟨k, hk, hky⟩ := anc_child hanc huy
    have kin : k ∈ kidsOf c.vs (enterStep c.t u p.s).pre p.par u :=
      mem_kidsOf_of _ _ _ _ _ (C.hvs k) (by rw [hpar]; exact hk)
    have hroot1 : c.root ∈ (⟨enterStep c.t u p.s, p.par⟩ : PState W).s.vis := by
      rcases hrt with e | m
      · rw [← e]; exact enterStep_visited c.t u p.s
      · exact grow _ m
    have hyu : ¬ Anc0 par0 y u := by
      intro h
      have h1 := anc_a O C.ypar h
      have h2 := anc_a O C.ypar hanc
      exact huy (O.ainj _ _ (Nat.le_antisymm h2 h1))
    have F := fold_desc_X c a b par0 x y r C ancx hrp htot n
      (fun w q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
        ih w q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)
      u hanc huy (enterStep c.t u p.s).pre (⟨enterStep c.t u p.s, p.par⟩ : PState W)
      (kidsOf c.vs (enterStep c.t u p.s).pre p.par u) kidsPar (kidsOf_sorted _ _ _ _) D0
      ⟨hPr1, hPV1⟩ hlog0 (fun z => by
        show (enterStep c.t u p.s).pre z = a z
        rw [hpre0]; exact hId z)
      (fun z hz => by
        rcases enterStep_vis_sub c.t u p.s z hz with e | e
        · rw [e]; exact hanc
        · exact hCh z e) hroot1
      (fun w _ nv => (E1.stamps w nv).1) ⟨k, kin, hky⟩
      (fun k' hk' _ _ => mem_kidsOf_of _ _ _ _ _ (C.hvs k') (by rw [hpar]; exact hk'))
    obtain ⟨FL, FR⟩ := F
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
      · rw [hlog0] at m2
        simp at m2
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
    have hxp := xp_exit c a b par0 y FL.xp u FL.uv hnl hxi
    have rv := finish_rel c p φ u E.good hnv FL.uv
      (rel_trans _ _ _ _ (enter_rel c p u E.good hnv) FR) hnl
    rw [hvis]
    refine ⟨hxp, rv, ?_⟩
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
