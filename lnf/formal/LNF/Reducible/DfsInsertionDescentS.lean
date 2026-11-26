module

public import LNF.Reducible.DfsInsertionStamps

public section

/-! Stamping rules along the whole run: the descent to `y` with the combined pre/post rule.
    In the pristine phase the log is empty (no non-ancestor is ever entered), so `y` is stamped
    `c0`; afterwards the pre/post rules of `DfsInsertionStamps` apply. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

/-- the call on `y` as part of the stamping rule -/
theorem call_y_S (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (n : Nat) (acc : PState W) (E : Env c a b par0 acc) (hPr : Pr b par0 y acc)
    (A : AncVis par0 y acc) (hcnt : cnt c acc ≤ n) (hlog : acc.s.log = []) :
    (visit c n y acc).s.pre y = c.c0 ∧ StampS c.c0 a b acc (visit c n y acc) := by
  have O := C.old
  have hay : c.c0 ≤ a y := by have := O.fwd; have := O.ab x; have := O.c0eq; omega
  have hnv := hPr.2.1
  have hn : ∃ m, n = m + 1 := by
    cases n with
    | zero =>
      exfalso
      have : 0 < cnt c acc := List.countP_pos_iff.mpr ⟨y, C.hvs y, by simpa using hnv⟩
      omega
    | succ m => exact ⟨m, rfl⟩
  obtain ⟨m, rfl⟩ := hn
  have hts : acc.s.ts = c.c0 := by
    have := E.good.1.len
    rw [hlog] at this
    simpa using this
  obtain ⟨hpr, hpy⟩ := visit_y_pre c a y C.t_eq hay m acc E.good (fun v nv => (E.stamps v nv).1)
    hnv hts
  refine ⟨hpy, ?_⟩
  have hAV := av_of_ancvis c a b par0 x y r C ancx acc A
  have hch : acc.s.chi < b r := by rw [hPr.2.2.2]; exact O.ry.2
  have hgs : y ∈ acc.s.gs := by rw [hPr.1]; simp
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := visit_graph c a b par0 x y r C (m + 1) y acc
    ⟨E, hAV, hch⟩ (Or.inr rfl) hnv hgs (by rw [hPr.2.2.2]; exact Nat.le_refl _) hcnt
    (by intro g mm; rw [hPr.1] at mm; exact Or.inr (by simpa using mm))
  have hev := visit_ev c (m + 1) y acc E.good hnv (by rw [C.t_eq, (E.stamps y hnv).1]; exact hay)
  intro z mz nz
  refine ⟨hpr z mz nz, ?_⟩
  have hz9 := c9 z mz nz
  have hle := (hev _ hz9 (by rw [hlog]; simp)).2 rfl
  rw [(E.stamps z nz).2] at hle
  exact ⟨fun _ => hle, fun _ => hz9⟩

theorem fold_rel (c : Cfg W) (n : Nat) (u : W) (kids : List W) :
    ∀ acc : PState W, Good c.c0 acc →
      Rel c.c0 acc (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc) := by
  intro acc hg
  exact fold_inv c (visit c n) false u (fun q => Rel c.c0 acc q)
    (fun v q hq => rel_trans _ _ _ _ hq
      (childStep_rel c (visit c n) (fun w q' hq' hw => visit_rel c n w q' hq' hw) false u v q hq.1))
    kids acc (rel_refl _ _ hg)

def DInv2 (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r u : W) (n : Nat)
    (acc : PState W) : Prop :=
  DInv c a b par0 x y r u n acc ∧ ((Pr b par0 y acc ∧ PV par0 y u acc) → acc.s.log = []) ∧
    (DnF c a b par0 x y r acc → acc.s.pre y = c.c0)

theorem fold_desc_S (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x) (n : Nat)
    (ihP : ∀ (w : W) (q : PState W), Anc0 par0 w y → w ≠ y → Env c a b par0 q → Pr b par0 y q →
      PV par0 y w q → w ∉ q.s.vis → AncVis par0 w q → cnt c q ≤ n →
      Env c a b par0 (visit c n w q) ∧ DnF c a b par0 x y r (visit c n w q))
    (ih : ∀ (w : W) (q : PState W), Anc0 par0 w y → w ≠ y → Env c a b par0 q → Pr b par0 y q →
      PV par0 y w q → w ∉ q.s.vis → AncVis par0 w q → q.s.log = [] → cnt c q ≤ n →
      Env c a b par0 (visit c n w q) ∧ DnF c a b par0 x y r (visit c n w q) ∧
        (visit c n w q).s.pre y = c.c0 ∧ StampS c.c0 a b q (visit c n w q))
    (u : W) (hu_anc : Anc0 par0 u y) (hu_ne : u ≠ y)
    (spre : W → Nat) (kids : List W) (hk : ∀ k ∈ kids, par0 k = some u) :
    kids.Pairwise (fun p q => spre p ≤ spre q) →
    ∀ acc : PState W, DInv2 c a b par0 x y r u n acc →
      (∀ w ∈ kids, w ∉ acc.s.vis → spre w = a w) → (∃ k ∈ kids, Anc0 par0 k y) →
      (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc).s.pre y = c.c0 ∧
      StampS c.c0 a b acc (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc) := by
  have O := C.old
  induction kids with
  | nil => intro _ _ _ _ ⟨k, mk, _⟩; exact absurd mk List.not_mem_nil
  | cons h rest ihk =>
    intro hsort acc hD2 hs hex
    obtain ⟨hD, hlog, hpy⟩ := hD2
    by_cases hdn : DnF c a b par0 x y r acc
    · have F := fold_S_dn c a b y C.t_eq acc.s.chi n u (h :: rest) acc
        ⟨hD.1.good, fun v nv => (hD.1.stamps v nv).1, hdn.2.2.1, hpy hdn⟩
        ⟨hD.1.good, fun v nv => (hD.1.stamps v nv).2⟩ hdn.2.2.2.1 rfl
      refine ⟨?_, F.1⟩
      exact (preinv_rel (c0 := c.c0) (a := a) (y := y)
        ⟨hD.1.good, fun v nv => (hD.1.stamps v nv).1, hdn.2.2.1, hpy hdn⟩ F.2.2).2.2.2
    have hkr : ∀ k ∈ rest, par0 k = some u := fun k m => hk k (List.mem_cons_of_mem _ m)
    obtain ⟨hPr, hPV⟩ : Pr b par0 y acc ∧ PV par0 y u acc := by
      rcases hD.2.2.2.2 with hh | hh
      · exact hh
      · exact absurd hh hdn
    have hlog' := hlog ⟨hPr, hPV⟩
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
      obtain ⟨s1, s2, s3, s4⟩ := step_desc c a b par0 x y r C ancx n ihP u h
        (hk h List.mem_cons_self) acc hD
      have hd1 := s4 ⟨hPr, hPV⟩ hanc
      have E1 := s1.1
      rw [hcs] at hd1 E1
      have Scall : (visit c n h acc).s.pre y = c.c0 ∧
          StampS c.c0 a b acc (visit c n h acc) := by
        by_cases hvy : h = y
        · subst hvy
          exact call_y_S c a b par0 x h r C ancx n acc hD.1 hPr hAV2 hD.2.2.2.1 hlog'
        · exact (ih h acc hanc hvy hD.1 hPr hPV2 hnv hAV2 hlog' hD.2.2.2.1).2.2
      rw [hcs]
      have pi : PreInv c.c0 a y (visit c n h acc) :=
        ⟨E1.good, fun v nv => (E1.stamps v nv).1, hd1.2.2.1, Scall.1⟩
      have F := fold_S_dn c a b y C.t_eq (visit c n h acc).s.chi n u rest (visit c n h acc)
        pi ⟨E1.good, fun v nv => (E1.stamps v nv).2⟩ hd1.2.2.2.1 rfl
      refine ⟨(preinv_rel pi F.2.2).2.2.2, ?_⟩
      exact stampS_trans F.2.2 F.2.1.symm Scall.2 F.1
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
      exact ihk hkr hsr acc ⟨hD, hlog, hpy⟩
        (fun w m nv => hs w (List.mem_cons_of_mem _ m) nv) hex2

theorem descentS (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x) :
    ∀ (n : Nat) (u : W) (p : PState W), Anc0 par0 u y → u ≠ y → Env c a b par0 p →
      Pr b par0 y p → PV par0 y u p → u ∉ p.s.vis → AncVis par0 u p → p.s.log = [] →
      cnt c p ≤ n →
      Env c a b par0 (visit c n u p) ∧ DnF c a b par0 x y r (visit c n u p) ∧
        (visit c n u p).s.pre y = c.c0 ∧ StampS c.c0 a b p (visit c n u p) := by
  intro n
  induction n with
  | zero =>
    intro u p _ _ _ _ _ hnv _ _ hc
    exfalso
    have : 0 < cnt c p := List.countP_pos_iff.mpr ⟨u, C.hvs u, by simpa using hnv⟩
    omega
  | succ n ih =>
    intro u p hanc huy E hPr hPV hnv hAV hlog hc
    have O := C.old
    obtain ⟨hD1, hD2⟩ := descent c a b par0 x y r C ancx (n + 1) u p hanc huy E hPr hPV hnv hAV hc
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
    have hlog0 : (enterStep c.t u p.s).log = [] := by
      unfold enterStep
      rw [if_neg]
      · exact hlog
      · rw [C.t_eq, (E.stamps y hyv).1, (E.stamps u hnv).1]; omega
    have hcu : a u < c.c0 := by
      have h1 := anc_a O C.ypar (Anc0.refl y)
      have h2 := anc_a O C.ypar (anc_last C.ypar hanc huy)
      have h3 := O.ab x
      have := O.c0eq
      omega
    have D0 : DInv2 c a b par0 x y r u n (⟨enterStep c.t u p.s, p.par⟩ : PState W) :=
      ⟨⟨E1, enterStep_visited c.t u p.s, fun w hw hne => grow w (hAV w hw hne),
        by omega, Or.inl ⟨hPr1, hPV1⟩⟩, fun _ => hlog0,
        fun d => absurd d.2.2.1 hPr1.2.1⟩
    have kidsPar : ∀ k ∈ kidsOf c.vs (enterStep c.t u p.s).pre p.par u, par0 k = some u := by
      intro k m
      rw [← hpar]
      exact mem_kidsOf_par _ _ _ _ _ m
    obtain ⟨k, hk, hky⟩ := anc_child hanc huy
    have kin : k ∈ kidsOf c.vs (enterStep c.t u p.s).pre p.par u :=
      mem_kidsOf_of _ _ _ _ _ (C.hvs k) (by rw [hpar]; exact hk)
    refine ⟨hD1, hD2, ?_⟩
    have F := fold_desc_S c a b par0 x y r C ancx n
      (fun w q h1 h2 h3 h4 h5 h6 h7 h8 =>
        descent c a b par0 x y r C ancx n w q h1 h2 h3 h4 h5 h6 h7 h8)
      ih u hanc huy (enterStep c.t u p.s).pre _ kidsPar (kidsOf_sorted _ _ _ _) _ D0
      (fun w _ nv => (E1.stamps w nv).1) ⟨k, kin, hky⟩
    have FR := fold_rel c n u (kidsOf c.vs (enterStep c.t u p.s).pre p.par u)
      (⟨enterStep c.t u p.s, p.par⟩ : PState W) E1.good
    generalize hp3 : List.foldl (fun q v => childStep c (visit c n) false u v q)
      (⟨enterStep c.t u p.s, p.par⟩ : PState W) (kidsOf c.vs (enterStep c.t u p.s).pre p.par u) = p3
      at F FR
    have hvis : (visit c (n + 1) u p).s = exitStep u p3.s := by
      simp only [visit, enterStep_gs, hgf, Bool.false_eq_true, ite_false]
      rw [hp3]
    have hu1 : u ∈ (enterStep c.t u p.s).vis := enterStep_visited c.t u p.s
    have hnt : (u, true) ∉ p3.s.log := by
      intro m
      have hm1 : (u, true) ∈ (enterStep c.t u p.s).log := by
        by_cases m2 : (u, true) ∈ (enterStep c.t u p.s).log
        · exact m2
        · exact absurd hu1 (FR.2.2.2.1 _ m m2)
      rw [hlog0] at hm1
      simp at hm1
    have hnf : (u, false) ∉ p3.s.log := by
      intro m
      have hm1 : (u, false) ∈ (enterStep c.t u p.s).log := by
        by_cases m2 : (u, false) ∈ (enterStep c.t u p.s).log
        · exact m2
        · exact absurd hu1 (FR.2.2.2.1 _ m m2)
      rw [hlog0] at hm1
      simp at hm1
    have hpost : p3.s.post u = b u := by
      have := FR.2.2.2.2.2.2 u (fun m => by
        by_cases m2 : (u, true) ∈ (⟨enterStep c.t u p.s, p.par⟩ : PState W).s.log
        · exact m2
        · exact absurd hu1 (FR.2.2.2.1 _ m m2))
      rw [this]
      show (enterStep c.t u p.s).post u = b u
      rw [enterStep_post]
      exact (E.stamps u hnv).2
    have key : (u, true) ∈ (exitStep u p3.s).log ↔ b u ≤ p3.s.chi := by
      unfold exitStep
      by_cases hc : b u ≤ p3.s.chi
      · have hc' : p3.s.post u ≤ p3.s.chi := by rw [hpost]; exact hc
        rw [if_pos hc']; simp [hc]
      · have hc' : ¬ p3.s.post u ≤ p3.s.chi := by rw [hpost]; exact hc
        rw [if_neg hc']; simp [hc, hnt]
    refine ⟨?_, ?_⟩
    · rw [hvis, exitStep_pre]; exact F.1
    · intro z mz nz
      rw [hvis] at mz ⊢
      have mz' : z ∈ p3.s.vis := by rwa [exitStep_vis] at mz
      by_cases hzu : z = u
      · subst hzu
        refine ⟨?_, ?_⟩
        · rw [exit_log_false]
          constructor
          · intro m; exact absurd m hnf
          · intro h; omega
        · rw [exitStep_chi]; exact key
      · have nz1 : z ∉ (⟨enterStep c.t u p.s, p.par⟩ : PState W).s.vis := by
          intro m
          rcases enterStep_vis_sub c.t u p.s z m with e | e
          · exact hzu e
          · exact nz e
        have f := F.2 z mz' nz1
        refine ⟨?_, ?_⟩
        · rw [exit_log_false]; exact f.1
        · rw [exit_log_other u z hzu, exitStep_chi]; exact f.2

end LNF.Reducible.DfsIns
