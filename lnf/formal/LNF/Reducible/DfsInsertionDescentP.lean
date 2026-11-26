module

import LNF.Reducible.DfsInsertionDescentS
public import LNF.Reducible.DfsInsertionPsi

public section

/-! The parent-before-child / root-first invariant `D2` along the chain descent. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

def DInv3 (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r u : W) (n : Nat)
    (p2 acc : PState W) : Prop :=
  DInv c a b par0 x y r u n acc ∧ PRel c.root p2 acc ∧
    ((Pr b par0 y acc ∧ PV par0 y u acc) →
      acc.s.log = [] ∧ (∀ w, acc.s.pre w = a w) ∧ (∀ z ∈ acc.s.vis, Anc0 par0 z y)) ∧
    (DnF c a b par0 x y r acc → acc.s.pre y = c.c0 ∧ D2 c acc)

theorem fold_desc_P (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (hrp : par0 c.root = none) (hanc0 : Anc0 par0 c.root y) (hrne : c.root ≠ y) (n : Nat)
    (ihD : ∀ (w : W) (q : PState W), Anc0 par0 w y → w ≠ y → Env c a b par0 q → Pr b par0 y q →
      PV par0 y w q → w ∉ q.s.vis → AncVis par0 w q → cnt c q ≤ n →
      Env c a b par0 (visit c n w q) ∧ DnF c a b par0 x y r (visit c n w q))
    (ihS : ∀ (w : W) (q : PState W), Anc0 par0 w y → w ≠ y → Env c a b par0 q → Pr b par0 y q →
      PV par0 y w q → w ∉ q.s.vis → AncVis par0 w q → q.s.log = [] → cnt c q ≤ n →
      Env c a b par0 (visit c n w q) ∧ DnF c a b par0 x y r (visit c n w q) ∧
        (visit c n w q).s.pre y = c.c0 ∧ StampS c.c0 a b q (visit c n w q))
    (ihP : ∀ (w : W) (q : PState W), Anc0 par0 w y → w ≠ y → Env c a b par0 q → Pr b par0 y q →
      PV par0 y w q → w ∉ q.s.vis → AncVis par0 w q → q.s.log = [] → (∀ z, q.s.pre z = a z) →
      (∀ z ∈ q.s.vis, Anc0 par0 z y) → cnt c q ≤ n → D2 c (visit c n w q))
    (u : W) (hu_anc : Anc0 par0 u y) (hu_ne : u ≠ y)
    (spre : W → Nat) (p2 : PState W) (kids : List W) (hk : ∀ k ∈ kids, par0 k = some u)
    (hk2 : ∀ k ∈ kids, p2.par k = some u) :
    kids.Pairwise (fun p q => spre p ≤ spre q) →
    ∀ acc : PState W, DInv3 c a b par0 x y r u n p2 acc →
      (∀ w ∈ kids, w ∉ acc.s.vis → spre w = a w) → (∃ k ∈ kids, Anc0 par0 k y) →
      D2 c (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc) := by
  have O := C.old
  induction kids with
  | nil => intro _ _ _ _ ⟨k, mk, _⟩; exact absurd mk List.not_mem_nil
  | cons h rest ihk =>
    intro hsort acc hD3 hs hex
    obtain ⟨hD, hR, hpr, hdnf⟩ := hD3
    have ihV := visit_psi c a b par0 x y r C ancx n
    by_cases hdn : DnF c a b par0 x y r acc
    · obtain ⟨hpy, hD2⟩ := hdnf hdn
      have P : Ph2 c a b par0 y acc :=
        ⟨⟨hD.1.good, fun v nv => (hD.1.stamps v nv).1, hdn.2.2.1, hpy⟩,
          fun v nv => hD.1.stamps v nv, hdn.2.2.2.2.2.2, hD2⟩
      exact (fold_psi c a b par0 x y r C ancx n ihV false u p2 (h :: rest) (fun _ => hk2) acc P
        hdn.2.2.2.1 hR hD.2.1 hD.2.2.2.1).1.2.2.2
    have hkr : ∀ k ∈ rest, par0 k = some u := fun k m => hk k (List.mem_cons_of_mem _ m)
    have hk2r : ∀ k ∈ rest, p2.par k = some u := fun k m => hk2 k (List.mem_cons_of_mem _ m)
    obtain ⟨hPr, hPV⟩ : Pr b par0 y acc ∧ PV par0 y u acc := by
      rcases hD.2.2.2.2 with hh | hh
      · exact hh
      · exact absurd hh hdn
    obtain ⟨hlog', hId, hCh⟩ := hpr ⟨hPr, hPV⟩
    have hsr := (List.pairwise_cons.mp hsort).2
    simp only [List.foldl_cons]
    by_cases hanc : Anc0 par0 h y
    · have hc := cond_true_of_anc c a b par0 x y r u h C acc hD.1 hPr hPV
        (hk h List.mem_cons_self) hanc
      have hnv : h ∉ acc.s.vis := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
      have hcs : childStep c (visit c n) false u h acc = visit c n h acc := by
        unfold childStep
        simp only [Bool.false_eq_true, ite_false]
        rw [if_pos hc]
      have hAV2 := ancvis_child (hk h List.mem_cons_self) hD.2.1 hD.2.2.1
      have hPV2 : PV par0 y h acc := fun z hz hzy =>
        Anc0.step (hPV z hz hzy) (hk h List.mem_cons_self)
      obtain ⟨s1, s2, s3, s4⟩ := step_desc c a b par0 x y r C ancx n ihD u h
        (hk h List.mem_cons_self) acc hD
      have hd1 := s4 ⟨hPr, hPV⟩ hanc
      have E1 := s1.1
      rw [hcs] at hd1 E1
      have Scall : (visit c n h acc).s.pre y = c.c0 ∧ D2 c (visit c n h acc) := by
        by_cases hvy : h = y
        · subst hvy
          have hn : ∃ m, n = m + 1 := by
            cases n with
            | zero =>
              exfalso
              have : 0 < cnt c acc := List.countP_pos_iff.mpr ⟨h, C.hvs h, by simpa using hnv⟩
              have := hD.2.2.2.1
              omega
            | succ m => exact ⟨m, rfl⟩
          obtain ⟨m, rfl⟩ := hn
          exact ⟨(call_y_S c a b par0 x h r C ancx (m + 1) acc hD.1 hPr hAV2 hD.2.2.2.1 hlog').1,
            (psi_y c a b par0 x h r C ancx hrp hanc0 hrne m acc hD.1 hPr hAV2 hlog' hId hCh
              hD.2.2.2.1).1⟩
        · exact ⟨(ihS h acc hanc hvy hD.1 hPr hPV2 hnv hAV2 hlog' hD.2.2.2.1).2.2.1,
            ihP h acc hanc hvy hD.1 hPr hPV2 hnv hAV2 hlog' hId hCh hD.2.2.2.1⟩
      rw [hcs]
      have P : Ph2 c a b par0 y (visit c n h acc) :=
        ⟨⟨E1.good, fun v nv => (E1.stamps v nv).1, hd1.2.2.1, Scall.1⟩,
          fun v nv => E1.stamps v nv, hd1.2.2.2.2.2.2, Scall.2⟩
      have vm : ∀ z ∈ acc.s.vis, z ∈ (visit c n h acc).s.vis := visit_vis_mono c n h acc
      have hR' : PRel c.root p2 (visit c n h acc) := prel_trans _ hR (visit_prel c n h acc)
      have hcnt' : cnt c (visit c n h acc) ≤ n :=
        Nat.le_trans (cnt_mono c _ _ vm) hD.2.2.2.1
      exact (fold_psi c a b par0 x y r C ancx n (visit_psi c a b par0 x y r C ancx n) false u p2
        rest (fun _ => hk2r) _ P hd1.2.2.2.1 hR' (vm u hD.2.1) hcnt').1.2.2.2
    · have hex2 : ∃ k ∈ rest, Anc0 par0 k y := by
        obtain ⟨k, mk, hky⟩ := hex
        rcases List.mem_cons.mp mk with e | m2
        · subst e; exact absurd hky hanc
        · exact ⟨k, m2, hky⟩
      have hchild : childStep c (visit c n) false u h acc = acc := by
        by_cases hvh : h ∈ acc.s.vis
        · unfold childStep
          simp only [Bool.false_eq_true, ite_false]
          rw [if_neg (by simp [hvh])]
        · have hb := na_below c a b par0 x y r C ancx u h (hk h List.mem_cons_self) hanc
            (na_head c a b par0 x y r C u h acc spre rest hPV hkr hex2
              (fun k mk => (List.pairwise_cons.mp hsort).1 k mk)
              (hs h List.mem_cons_self hvh)
              (fun k mk nv => hs k (List.mem_cons_of_mem _ mk) nv))
          have e2 : ¬ c.c0 ≤ acc.s.post h := by
            rw [(hD.1.stamps h hvh).2]; omega
          unfold childStep
          simp only [Bool.false_eq_true, ite_false]
          rw [if_neg (by simp [overlap, e2])]
      rw [hchild]
      exact ihk hkr hk2r hsr acc ⟨hD, hR, hpr, hdnf⟩
        (fun w m nv => hs w (List.mem_cons_of_mem _ m) nv) hex2

theorem descentP (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (hrp : par0 c.root = none) (hanc0 : Anc0 par0 c.root y) (hrne : c.root ≠ y) :
    ∀ (n : Nat) (u : W) (p : PState W), Anc0 par0 u y → u ≠ y → Env c a b par0 p →
      Pr b par0 y p → PV par0 y u p → u ∉ p.s.vis → AncVis par0 u p → p.s.log = [] →
      (∀ z, p.s.pre z = a z) → (∀ z ∈ p.s.vis, Anc0 par0 z y) → cnt c p ≤ n →
      D2 c (visit c n u p) := by
  intro n
  induction n with
  | zero =>
    intro u p _ _ _ _ _ hnv _ _ _ _ hc
    exfalso
    have : 0 < cnt c p := List.countP_pos_iff.mpr ⟨u, C.hvs u, by simpa using hnv⟩
    omega
  | succ n ih =>
    intro u p hanc huy E hPr hPV hnv hAV hlog hId hCh hc
    have O := C.old
    obtain ⟨hgs, hyv, hpar, hchi⟩ := hPr
    have hPr' : Pr b par0 y p := ⟨hgs, hyv, hpar, hchi⟩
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
    have hau : a u < a y := by
      have h1 := anc_a O C.ypar hanc
      exact Nat.lt_of_le_of_ne h1 (fun e => huy (O.ainj _ _ e))
    have hnstamp : ¬ p.s.pre c.t ≤ p.s.pre u := by
      rw [C.t_eq, (E.stamps y hyv).1, (E.stamps u hnv).1]; omega
    have hlog0 : (enterStep c.t u p.s).log = [] := by
      unfold enterStep
      rw [if_neg hnstamp]
      exact hlog
    have hpre0 : (enterStep c.t u p.s).pre = p.s.pre := by
      unfold enterStep
      rw [if_neg hnstamp]
    have D0 : DInv3 c a b par0 x y r u n (⟨enterStep c.t u p.s, p.par⟩ : PState W)
        (⟨enterStep c.t u p.s, p.par⟩ : PState W) :=
      ⟨⟨E1, enterStep_visited c.t u p.s, fun w hw hne => grow w (hAV w hw hne),
        by omega, Or.inl ⟨hPr1, hPV1⟩⟩, prel_refl _ _,
        fun _ => ⟨hlog0, fun z => by
            show (enterStep c.t u p.s).pre z = a z
            rw [hpre0]; exact hId z,
          fun z hz => by
            rcases enterStep_vis_sub c.t u p.s z hz with e | e
            · rw [e]; exact hanc
            · exact hCh z e⟩,
        fun d => absurd d.2.2.1 hPr1.2.1⟩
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
    have F := fold_desc_P c a b par0 x y r C ancx hrp hanc0 hrne n
      (fun w q h1 h2 h3 h4 h5 h6 h7 h8 =>
        descent c a b par0 x y r C ancx n w q h1 h2 h3 h4 h5 h6 h7 h8)
      (fun w q h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
        descentS c a b par0 x y r C ancx n w q h1 h2 h3 h4 h5 h6 h7 h8 h9)
      (fun w q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
        ih w q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)
      u hanc huy (enterStep c.t u p.s).pre (⟨enterStep c.t u p.s, p.par⟩ : PState W)
      (kidsOf c.vs (enterStep c.t u p.s).pre p.par u) kidsPar kidsPar2 (kidsOf_sorted _ _ _ _) _ D0
      (fun w _ nv => (E1.stamps w nv).1) ⟨k, kin, hky⟩
    simp only [visit, enterStep_gs, hgf, Bool.false_eq_true, ite_false]
    exact d2_exit c u _ F

end LNF.Reducible.DfsIns
