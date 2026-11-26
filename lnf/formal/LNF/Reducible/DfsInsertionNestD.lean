module

import LNF.Reducible.DfsInsertionNestV
import LNF.Reducible.DfsInsertionDescentP
public import LNF.Reducible.DfsInsertionGsG
import LNF.Reducible.DfsInsertionDescentS

public section

/-! Nesting invariants along the chain descent (pristine tree frames, then `y`'s graph phase). -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

/-- what a finished chain call leaves behind (its entry stamp need not be a fresh clock value) -/
@[expose] def ChainOut (c : Cfg W) (a b : W → Nat) (p : PState W) (u : W) (q : PState W) : Prop :=
  CN p q u ∧ q.par u = p.par u ∧ (∀ w ∈ p.s.vis, q.s.pre w < q.s.pre u) ∧
    ((u, true) ∈ q.s.log ∨ q.s.chi < b u) ∧ (b u ≤ p.s.chi → (u, true) ∈ q.s.log) ∧
    GsG c a b q

theorem nest_y (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (hrp : par0 c.root = none) (hanc : Anc0 par0 c.root y) (hrne : c.root ≠ y)
    (m : Nat) (acc : PState W) (E : Env c a b par0 acc) (hPr : Pr b par0 y acc)
    (A : AncVis par0 y acc) (hlog : acc.s.log = []) (hId : ∀ w, acc.s.pre w = a w)
    (hCh : ∀ z ∈ acc.s.vis, Anc0 par0 z y) (hcnt : cnt c acc ≤ m + 1)
    (hP3 : PI3 c.root par0 acc) :
    ChainOut c a b acc y (visit c (m + 1) y acc) := by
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
  have hgy : decide (y ∈ (enterStep c.t y acc.s).gs) = true := by
    rw [enterStep_gs, hPr.1]; simp
  have hxy : x ≠ y := fun e => by
    have := O.fwd; have := O.ab y; rw [e] at *; omega
  have hpu0 : acc.par y ≠ some y := by
    rw [hpar0, C.ypar]; intro e; exact hxy (Option.some.inj e)
  have hvis1 : (enterStep c.t y acc.s).vis = y :: acc.s.vis := e_vis
  have hpre1 : (enterStep c.t y acc.s).pre y = c.c0 := by rw [e_pre, py]
  have hpost1 : (enterStep c.t y acc.s).post y = b y := by
    rw [enterStep_post]; exact (E.stamps y hnv).2
  have hlog1 : (y, true) ∉ (enterStep c.t y acc.s).log := by
    intro m'
    rcases enterStep_log c.t y acc.s _ m' with m3 | m3
    · rw [hlog] at m3; exact absurd m3 (by simp)
    · simp at m3
  have hchi1 : (enterStep c.t y acc.s).chi = acc.s.chi := enterStep_chi c.t y acc.s
  have hP31 : PI3 c.root par0 (⟨enterStep c.t y acc.s, acc.par⟩ : PState W) := by
    intro v w m' nv
    have := hP3 v w m' (fun mem => nv (enterStep_vis c.t y acc.s v mem))
    rw [show (⟨enterStep c.t y acc.s, acc.par⟩ : PState W).s.gs = acc.s.gs from
      enterStep_gs c.t y acc.s]
    exact this
  have rel := visit_rel c (m + 1) y acc E.good hnv
  have main : ∃ (lo : Nat) (f : PState W),
      NFI c a b par0 y true y (⟨enterStep c.t y acc.s, clearKids c.root acc.par y⟩ : PState W) f lo ∧
      visit c (m + 1) y acc = ⟨exitStep y f.s, f.par⟩ := by
    simp only [visit]
    split
    · have D2' := d2_clear c (enterStep c.t y acc.s) acc.par y D1
      have P2 : Ph2 c a b par0 y
          (⟨enterStep c.t y acc.s, clearKids c.root acc.par y⟩ : PState W) :=
        ⟨P1.1, P1.2.1, P1.2.2.1, D2'⟩
      have hP32 : PI3 c.root par0
          (⟨enterStep c.t y acc.s, clearKids c.root acc.par y⟩ : PState W) := by
        intro v w m' nv
        replace m' : clearKids c.root acc.par y v = some w := m'
        unfold clearKids at m'
        by_cases e : acc.par v = some y
        · simp only [e, ite_true, Option.some.injEq] at m'
          exact Or.inl m'.symm
        · simp only [e, ite_false] at m'
          exact hP31 v w m' nv
      have I0 : NFI c a b par0 y true y
          (⟨enterStep c.t y acc.s, clearKids c.root acc.par y⟩ : PState W)
          (⟨enterStep c.t y acc.s, clearKids c.root acc.par y⟩ : PState W) 0 :=
        ⟨fn_refl _ _, rel_refl _ _ e1.1, P2, G1, hP32, pfix_refl _, hu1,
          fun _ v hv => absurd hv.1 hv.2, fun h => absurd h (by simp)⟩
      rw [hgy]
      obtain ⟨lo', F, _⟩ := fold_nest c a b par0 x y r C ancx m
        (visit_nest c a b par0 x y r C ancx m) true y
        (⟨enterStep c.t y acc.s, clearKids c.root acc.par y⟩ : PState W)
        (enterStep c.t y acc.s).pre (c.gsucc y) (fun h => absurd h (by simp))
        (fun h => absurd h (by simp)) (fun h => absurd h (by simp)) 0 _ I0
        (fun h => absurd h (by simp)) (fun h => absurd h (by simp)) hc1
      exact ⟨lo', _, F, rfl⟩
    · rename_i hg
      rw [hgy] at hg
      exact absurd hg (by simp)
  obtain ⟨lo, f, F, hq⟩ := main
  have hp2par : clearKids c.root acc.par y y = acc.par y := by
    unfold clearKids; rw [if_neg hpu0]
  have hcn := nest_fin c a b par0 y true lo acc y c.c0 hnv
    (fun w hw => by
      rw [hpar0, C.ypar] at hw; cases hw
      exact A x (Anc0.step (Anc0.refl x) C.ypar) hxy)
    (⟨enterStep c.t y acc.s, clearKids c.root acc.par y⟩ : PState W) f e_vis hp2par hpre1 hpost1
    hchi1 hlog1 F
  have hdef : ∀ w, (visit c (m + 1) y acc).s.pre w = (⟨exitStep y f.s, f.par⟩ : PState W).s.pre w := by
    intro w; rw [hq]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hcn
  rw [hq]
  have hGs : GsG c a b acc := by
    intro g mg
    rw [hPr.1] at mg
    have hg : g = y := by simpa using mg
    rw [hg]
    refine ⟨?_, ?_⟩
    · have := O.fwd; have := O.ab x; omega
    · rw [hPr.2.2.2]; exact Nat.le_refl _
  have hGq := (visit_gsg c a b par0 x y r C ancx (m + 1) y acc E.good
    (fun v nv => E.stamps v nv) A hGs hnv).1
  rw [hq] at hGq
  refine ⟨h1, h2, fun w mw => ?_, h4, h5, hGq⟩
  have hw1 := (frame_visited rel w mw).1
  rw [hq] at hw1
  rw [hw1, hId w, h3]
  exact hlow w (hCh w mw) (fun e => hnv (e ▸ mw))

theorem fold_desc_N (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (hrp : par0 c.root = none) (hanc0 : Anc0 par0 c.root y) (hrne : c.root ≠ y) (n : Nat)
    (ihN : ∀ (w : W) (q : PState W), Anc0 par0 w y → w ≠ y → Env c a b par0 q → Pr b par0 y q →
      PV par0 y w q → w ∉ q.s.vis → AncVis par0 w q → q.s.log = [] → (∀ z, q.s.pre z = a z) →
      (∀ z ∈ q.s.vis, Anc0 par0 z y) → PI3 c.root par0 q → cnt c q ≤ n →
      ChainOut c a b q w (visit c n w q))
    (u : W) (spre : W → Nat) (p2 : PState W) (kids : List W) (hk : ∀ k ∈ kids, par0 k = some u)
    (hk2 : ∀ k ∈ kids, p2.par k = some u) :
    kids.Pairwise (fun p q => spre p ≤ spre q) →
    DInv c a b par0 x y r u n p2 → (Pr b par0 y p2 ∧ PV par0 y u p2) → p2.s.log = [] →
    (∀ z, p2.s.pre z = a z) → (∀ z ∈ p2.s.vis, Anc0 par0 z y) → PI3 c.root par0 p2 →
    (∀ w ∈ kids, w ∉ p2.s.vis → spre w = a w) → (∃ k ∈ kids, Anc0 par0 k y) →
    ∃ lo, NFI c a b par0 y false u p2
      (kids.foldl (fun q v => childStep c (visit c n) false u v q) p2) lo ∧
      GsG c a b (kids.foldl (fun q v => childStep c (visit c n) false u v q) p2) := by
  have O := C.old
  induction kids with
  | nil => intro _ _ _ _ _ _ _ _ ⟨k, mk, _⟩; exact absurd mk List.not_mem_nil
  | cons h rest ihk =>
    intro hsort hD hPP hlog hId hCh hP3 hs hex
    obtain ⟨hPr, hPV⟩ := hPP
    have hkr : ∀ k ∈ rest, par0 k = some u := fun k m => hk k (List.mem_cons_of_mem _ m)
    have hk2r : ∀ k ∈ rest, p2.par k = some u := fun k m => hk2 k (List.mem_cons_of_mem _ m)
    have hsr := (List.pairwise_cons.mp hsort).2
    simp only [List.foldl_cons]
    by_cases hanc : Anc0 par0 h y
    · have hc := cond_true_of_anc c a b par0 x y r u h C p2 hD.1 hPr hPV
        (hk h List.mem_cons_self) hanc
      have hnv : h ∉ p2.s.vis := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
      have hcs : childStep c (visit c n) false u h p2 = visit c n h p2 := by
        unfold childStep
        simp only [Bool.false_eq_true, ite_false]
        rw [if_pos hc]
      have hAV2 := ancvis_child (hk h List.mem_cons_self) hD.2.1 hD.2.2.1
      have hPV2 : PV par0 y h p2 := fun z hz hzy =>
        Anc0.step (hPV z hz hzy) (hk h List.mem_cons_self)
      obtain ⟨s1, s2, s3, s4⟩ := step_desc c a b par0 x y r C ancx n
        (descent c a b par0 x y r C ancx n) u h (hk h List.mem_cons_self) p2 hD
      have hd1 := s4 ⟨hPr, hPV⟩ hanc
      have E1 := s1.1
      rw [hcs] at hd1 E1
      have SC : ((visit c n h p2).s.pre y = c.c0 ∧ D2 c (visit c n h p2)) ∧
          ChainOut c a b p2 h (visit c n h p2) := by
        by_cases hvy : h = y
        · subst hvy
          have hn : ∃ m, n = m + 1 := by
            cases n with
            | zero =>
              exfalso
              have : 0 < cnt c p2 := List.countP_pos_iff.mpr ⟨h, C.hvs h, by simpa using hnv⟩
              have := hD.2.2.2.1
              omega
            | succ m => exact ⟨m, rfl⟩
          obtain ⟨m, rfl⟩ := hn
          exact ⟨⟨(call_y_S c a b par0 x h r C ancx (m + 1) p2 hD.1 hPr hAV2 hD.2.2.2.1 hlog).1,
            (psi_y c a b par0 x h r C ancx hrp hanc0 hrne m p2 hD.1 hPr hAV2 hlog hId hCh
              hD.2.2.2.1).1⟩,
            nest_y c a b par0 x h r C ancx hrp hanc0 hrne m p2 hD.1 hPr hAV2 hlog hId hCh
              hD.2.2.2.1 hP3⟩
        · exact ⟨⟨(descentS c a b par0 x y r C ancx n h p2 hanc hvy hD.1 hPr hPV2 hnv hAV2 hlog
              hD.2.2.2.1).2.2.1,
            descentP c a b par0 x y r C ancx hrp hanc0 hrne n h p2 hanc hvy hD.1 hPr hPV2 hnv hAV2
              hlog hId hCh hD.2.2.2.1⟩,
            ihN h p2 hanc hvy hD.1 hPr hPV2 hnv hAV2 hlog hId hCh hP3 hD.2.2.2.1⟩
      obtain ⟨⟨Spy, SD2⟩, out⟩ := SC
      have P : Ph2 c a b par0 y (visit c n h p2) :=
        ⟨⟨E1.good, fun v nv => (E1.stamps v nv).1, hd1.2.2.1, Spy⟩,
          fun v nv => E1.stamps v nv, hd1.2.2.2.2.2.2, SD2⟩
      have vm : ∀ z ∈ p2.s.vis, z ∈ (visit c n h p2).s.vis := visit_vis_mono c n h p2
      have hcnt2 : cnt c (visit c n h p2) ≤ n := Nat.le_trans (cnt_mono c _ _ vm) hD.2.2.2.1
      have rel1 := visit_rel c n h p2 hD.1.good hnv
      have hcu : (visit c n h p2).par h = some u := by
        rw [out.2.1]; exact hk2 h List.mem_cons_self
      have hfn := fn_step (c0 := c.c0) (acc := p2) (acc' := p2) (fn_refl p2 u) hD.2.1
        (fun x m => m) rfl rfl rfl rfl (fun _ _ => rfl) rel1 (visit_pfix c n h p2 hnv) out.1 hcu
        (fun v hv => absurd hv.1 hv.2) out.2.2.1
      have I0 : NFI c a b par0 y false u p2 (visit c n h p2) (a h) := by
        refine ⟨hfn, rel1, P, hd1.2.2.2.1, visit_pi3 c par0 n h p2 hP3, visit_pfix c n h p2 hnv,
          hD.2.1, fun e => absurd e (by simp), fun _ => ⟨?_, ?_⟩⟩
        · intro k hk3 hknv
          exact (visit_pkeep c n h p2 hnv).2.2 k hknv (fun m => hknv (hd1.2.2.2.1 k m)) u hD.2.1 hk3
        · intro w hw hpw
          rcases out.1.par_in w ⟨hw.1, hw.2⟩ with e | ⟨w2, e, hw3⟩
          · subst e
            exact ⟨Nat.le_refl _, hk w List.mem_cons_self, out.2.2.2.1⟩
          · exfalso
            rw [e] at hpw
            cases hpw
            exact hw3.2 hD.2.1
      rw [hcs]
      obtain ⟨lo2, F, _⟩ := fold_nest c a b par0 x y r C ancx n
        (visit_nest c a b par0 x y r C ancx n) false u p2 spre rest (fun _ => hk2r)
        (fun _ => hkr) (fun _ => hsr) (a h) (visit c n h p2) I0
        (fun _ k mk nvk => by
          have nv2 : k ∉ p2.s.vis := fun m => nvk (vm k m)
          have hlt := (List.pairwise_cons.mp hsort).1 k mk
          rw [hs h List.mem_cons_self hnv, hs k (List.mem_cons_of_mem _ mk) nv2] at hlt
          exact hlt)
        (fun _ w mw nvw => hs w (List.mem_cons_of_mem _ mw) (fun m => nvw (vm w m))) hcnt2
      have hFG := fold_gsg c a b par0 x y r C ancx (visit c n)
        (fun v q hG2 hS2 hA2 hq2 hv2 => visit_gsg c a b par0 x y r C ancx n v q hG2 hS2 hA2 hq2 hv2)
        false u rest (visit c n h p2) E1.good (fun v nv => E1.stamps v nv) P.2.2.1
        out.2.2.2.2.2
      exact ⟨lo2, F, hFG.1⟩
    · have hex2 : ∃ k ∈ rest, Anc0 par0 k y := by
        obtain ⟨k, mk, hky⟩ := hex
        rcases List.mem_cons.mp mk with e | m2
        · subst e; exact absurd hky hanc
        · exact ⟨k, m2, hky⟩
      have hchild : childStep c (visit c n) false u h p2 = p2 := by
        by_cases hvh : h ∈ p2.s.vis
        · unfold childStep
          simp only [Bool.false_eq_true, ite_false]
          rw [if_neg (by simp [hvh])]
        · have hb := na_below c a b par0 x y r C ancx u h (hk h List.mem_cons_self) hanc
            (na_head c a b par0 x y r C u h p2 spre rest hPV hkr hex2
              (fun k mk => (List.pairwise_cons.mp hsort).1 k mk)
              (hs h List.mem_cons_self hvh)
              (fun k mk nv => hs k (List.mem_cons_of_mem _ mk) nv))
          have e2 : ¬ c.c0 ≤ p2.s.post h := by
            rw [(hD.1.stamps h hvh).2]; omega
          unfold childStep
          simp only [Bool.false_eq_true, ite_false]
          rw [if_neg (by simp [overlap, e2])]
      rw [hchild]
      exact ihk hkr hk2r hsr hD ⟨hPr, hPV⟩ hlog hId hCh hP3
        (fun w m nv => hs w (List.mem_cons_of_mem _ m) nv) hex2

theorem descentN (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (hrp : par0 c.root = none) (hanc0 : Anc0 par0 c.root y) (hrne : c.root ≠ y) :
    ∀ (n : Nat) (u : W) (p : PState W), Anc0 par0 u y → u ≠ y → Env c a b par0 p →
      Pr b par0 y p → PV par0 y u p → u ∉ p.s.vis → AncVis par0 u p → p.s.log = [] →
      (∀ z, p.s.pre z = a z) → (∀ z ∈ p.s.vis, Anc0 par0 z y) → PI3 c.root par0 p →
      cnt c p ≤ n → ChainOut c a b p u (visit c n u p) := by
  intro n
  induction n with
  | zero =>
    intro u p _ _ _ _ _ hnv _ _ _ _ _ hc
    exfalso
    have : 0 < cnt c p := List.countP_pos_iff.mpr ⟨u, C.hvs u, by simpa using hnv⟩
    omega
  | succ n ih =>
    intro u p hanc huy E hPr hPV hnv hAV hlog hId hCh hP3 hc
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
    have kidsPar2 : ∀ k ∈ kidsOf c.vs (enterStep c.t u p.s).pre p.par u,
        (⟨enterStep c.t u p.s, p.par⟩ : PState W).par k = some u :=
      fun k m => mem_kidsOf_par _ _ _ _ _ m
    obtain ⟨k, hk, hky⟩ := anc_child hanc huy
    have kin : k ∈ kidsOf c.vs (enterStep c.t u p.s).pre p.par u :=
      mem_kidsOf_of _ _ _ _ _ (C.hvs k) (by rw [hpar]; exact hk)
    have hP31 : PI3 c.root par0 (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
      intro v w m2 nv
      have := hP3 v w m2 (fun mem => nv (enterStep_vis c.t u p.s v mem))
      rw [show (⟨enterStep c.t u p.s, p.par⟩ : PState W).s.gs = p.s.gs from
        enterStep_gs c.t u p.s]
      exact this
    obtain ⟨lo, F, hGf⟩ := fold_desc_N c a b par0 x y r C ancx hrp hanc0 hrne n
      (fun w q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
        ih w q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)
      u (enterStep c.t u p.s).pre (⟨enterStep c.t u p.s, p.par⟩ : PState W)
      (kidsOf c.vs (enterStep c.t u p.s).pre p.par u) kidsPar kidsPar2 (kidsOf_sorted _ _ _ _)
      D0 ⟨hPr1, hPV1⟩ hlog0 (fun z => by
        show (enterStep c.t u p.s).pre z = a z
        rw [hpre0]; exact hId z)
      (fun z hz => by
        rcases enterStep_vis_sub c.t u p.s z hz with e | e
        · rw [e]; exact hanc
        · exact hCh z e) hP31
      (fun w _ nv => (E1.stamps w nv).1) ⟨k, kin, hky⟩
    have hpar_u : ∀ w, p.par u = some w → w ∈ p.s.vis := by
      intro w hw
      rw [hpar] at hw
      have hlt := step_a O C.ypar hw
      exact hAV w (Anc0.step (Anc0.refl w) hw) (fun e => by rw [e] at hlt; omega)
    have hcn := nest_fin c a b par0 y false lo p u (a u) hnv hpar_u
      (⟨enterStep c.t u p.s, p.par⟩ : PState W) _ (by show (enterStep c.t u p.s).vis = u :: p.s.vis; unfold enterStep; split <;> rfl) rfl
      (by show (enterStep c.t u p.s).pre u = a u; rw [hpre0]; exact hId u)
      (by show (enterStep c.t u p.s).post u = b u; rw [enterStep_post]; exact (E.stamps u hnv).2)
      (enterStep_chi c.t u p.s)
      (by show (u, true) ∉ (enterStep c.t u p.s).log; rw [hlog0]; simp) F
    simp only [visit, enterStep_gs, hgf, Bool.false_eq_true, ite_false]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hcn
    have pexitG : ∀ q : PState W, GsG c a b q → GsG c a b (⟨exitStep u q.s, q.par⟩ : PState W) := by
      intro q hq g mg
      have mg2 : g ∈ q.s.gs := by
        have : g ∈ (exitStep u q.s).gs := mg
        rwa [exitStep_gs] at this
      have := hq g mg2
      refine ⟨this.1, ?_⟩
      show b g ≤ (exitStep u q.s).chi
      rw [exitStep_chi]; exact this.2
    refine ⟨h1, h2, fun w mw => ?_, h4, h5, pexitG _ hGf⟩
    have hw2 : w ∈ (⟨enterStep c.t u p.s, p.par⟩ : PState W).s.vis := enterStep_vis c.t u p.s w mw
    have hu2 : u ∈ (⟨enterStep c.t u p.s, p.par⟩ : PState W).s.vis := enterStep_visited c.t u p.s
    have e1 := (frame_visited F.rel w hw2).1
    have e2 := (frame_visited F.rel u hu2).1
    have hle := anc_a O C.ypar (hPV w mw (hCh w mw))
    have hne : a w ≠ a u := fun e => hnv ((O.ainj _ _ e) ▸ mw)
    show (exitStep u _).pre w < (exitStep u _).pre u
    rw [exitStep_pre]
    rw [e1, e2]
    show (enterStep c.t u p.s).pre w < (enterStep c.t u p.s).pre u
    rw [hpre0, hId w, hId u]
    omega

end LNF.Reducible.DfsIns
