module

public import LNF.Reducible.DfsInsertionRunN
import LNF.Reducible.DfsInsertionQR
import LNF.Reducible.DfsInsertionGsG
import LNF.Reducible.DfsInsertionNestD

public section

/-! `sibling_disjoint` of the final tree of the whole insertion run. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

theorem run_sibling (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (N : Nat) (p0 : PState W) (hanc : Anc0 par0 c.root y) (hrne : c.root ≠ y)
    (E : Env c a b par0 p0) (hPr : Pr b par0 y p0) (hv0 : p0.s.vis = [])
    (hPV : PV par0 y c.root p0) (hAV : AncVis par0 c.root p0) (hlog : p0.s.log = [])
    (hc : cnt c p0 ≤ N) (htot : ∀ v, v ≠ c.root → ∃ w, par0 v = some w)
    (hrp : par0 c.root = none) (hId : ∀ z, p0.s.pre z = a z) :
    ∀ v w s, v ≠ w → (visit c N c.root p0).par v = some s → (visit c N c.root p0).par w = some s →
      (visit c N c.root p0).s.post v < (visit c N c.root p0).s.pre w ∨
      (visit c N c.root p0).s.post w < (visit c N c.root p0).s.pre v := by
  have O := C.old
  have c0e := O.c0eq
  have hnv : c.root ∉ p0.s.vis := by rw [hv0]; simp
  have np : ∀ z, z ∉ p0.s.vis := by intro z; rw [hv0]; simp
  have hxb := O.ab x
  have hyb := O.ab y
  have hfwd := O.fwd
  have hP3 : PI3 c.root par0 p0 := by
    intro v w m _
    rw [hPr.2.2.1] at m
    exact Or.inr (Or.inl m)
  have hQ0 : QR c par0 b p0 := by
    intro v w m
    rw [hPr.2.2.1] at m
    exact Or.inl m
  obtain ⟨hEnv, hDnF⟩ := descent c a b par0 x y r C ancx N c.root p0 hanc hrne E hPr hPV hnv hAV hc
  obtain ⟨_, hst⟩ := run_stamps c a b par0 x y r C ancx N p0 hanc hrne E hPr hv0 hPV hAV hlog hc
  obtain ⟨hcov1, hcov2⟩ := run_cov c a b par0 x y r C ancx N p0 hanc hrne E hPr hv0 hPV hAV hlog
    hc htot
  have hts := run_ts_le c a b par0 x y r C ancx N p0 hanc hrne E hPr hv0 hPV hAV hlog hc htot
  have hpinj := (run_numbering c a b par0 x y r C ancx N p0 hanc hrne E hPr hv0 hPV hAV hlog hc
    htot).1
  have rel := visit_rel c N c.root p0 E.good hnv
  have hP3f := visit_pi3 c par0 N c.root p0 hP3
  have hQRf := (visit_qr c par0 a b N c.root p0 E.good (fun v nv => E.stamps v nv) hQ0 hnv).1
  have hout := descentN c a b par0 x y r C ancx hrp hanc hrne N c.root p0 hanc hrne E hPr hPV hnv
    hAV hlog hId (fun z m => by rw [hv0] at m; simp at m) hP3 hc
  have hrx : Anc0 par0 c.root x := anc_last C.ypar hanc hrne
  have hnyx : ¬ Anc0 par0 y x := by
    intro h
    have := anc_a O C.ypar h
    have := O.fwd
    omega
  have hcr := contain O hrx hnyx
  have hW := visit_win c N c.root p0 E.good hnv (by
    refine ⟨?_, ?_⟩
    · rw [(E.stamps _ hnv).1, hPr.2.2.2]
      have := anc_a O C.ypar hanc
      have := O.ab y
      omega
    · rw [(E.stamps _ hnv).2]; omega)
  have hwin : ∀ z, z ∈ (visit c N c.root p0).s.vis →
      a z ≤ (visit c N c.root p0).s.chi ∧ c.c0 ≤ b z := by
    intro z mz
    have := hW z mz (np z)
    rw [(E.stamps z (np z)).1, (E.stamps z (np z)).2] at this
    exact this
  have hchib : b y ≤ (visit c N c.root p0).s.chi := by
    have := rel.2.2.2.2.1; rw [hPr.2.2.2] at this; exact this
  generalize visit c N c.root p0 = f at *
  have hc0chi : c.c0 ≤ f.s.chi := by
    have := O.fwd; have := O.ab y; omega
  have lp : ∀ z, (z, true) ∈ f.s.log → c.c0 ≤ f.s.post z ∧ f.s.post z ≤ f.s.chi := by
    intro z hl
    have rg := rel.1.1.range _ hl
    simp only [stamp, ite_true] at rg
    omega
  have lpre : ∀ z, (z, false) ∈ f.s.log → c.c0 ≤ f.s.pre z ∧ f.s.pre z ≤ f.s.chi := by
    intro z hl
    have rg := rel.1.1.range _ hl
    simp only [stamp, Bool.false_eq_true, ite_false] at rg
    omega
  have fr : ∀ z, (z, true) ∉ f.s.log → f.s.post z = b z := by
    intro z hl
    rw [rel.2.2.2.2.2.2 z (fun m => absurd m hl)]
    exact (E.stamps z (np z)).2
  have fpre : ∀ z, (z, false) ∉ f.s.log → f.s.pre z = a z := by
    intro z hl
    rw [rel.2.2.2.2.2.1 z (fun m => absurd m hl)]
    exact hId z
  have hGsG : GsG c a b f := hout.2.2.2.2.2
  have unv_out : ∀ z, z ∉ f.s.vis → b z < c.c0 ∨ f.s.chi < a z := by
    intro z hz
    by_cases hb : c.c0 ≤ b z ∧ b z ≤ f.s.chi
    · exact absurd (hcov2 z hb.1 hb.2) hz
    · by_cases hlo : b z < c.c0
      · exact Or.inl hlo
      · right
        have hchi : f.s.chi < b z := by omega
        by_cases ha : c.c0 ≤ a z
        · exact Classical.byContradiction fun hn => hz (hcov1 z ha (by omega))
        · exfalso
          have haz : a z < c.c0 := by omega
          have hxy : x ≠ y := fun e => by have := O.fwd; have := O.ab y; rw [e] at *; omega
          rcases O.lam z x with h | h | h | h
          · have hne : a z ≠ a x := fun e => by
              have := O.ainj _ _ e
              rw [this] at hchi; omega
            have h1 : a z < a x := by omega
            have h2 : b x < b z := by omega
            have hzx := ancx z h1 h2
            have hzy : Anc0 par0 z y := Anc0.step hzx C.ypar
            have hzne : z ≠ y := fun e => by
              have := O.fwd; rw [e] at haz; omega
            exact hz (hDnF.2.2.2.2.2.2 z hzy hzne)
          · omega
          · omega
          · omega
  have hU : ∀ k s, k ∉ f.s.vis → f.par k = some s → par0 k = some s := by
    intro k s hk hp
    rcases hQRf k s hp with r1 | ⟨_, r2, _, _⟩ | ⟨_, g, mg, r2⟩
    · exact r1
    · exact absurd (hDnF.2.2.2.1 k r2) hk
    · exfalso
      have hky : k ≠ y := fun e => hk (e ▸ hDnF.2.2.1)
      have hn := O.nest k g r2 hky
      have hg := hGsG g mg
      have := O.ab k
      exact hk (hcov1 k (by omega) (by omega))
  have hNoGs : ∀ k s, k ∉ f.s.vis → par0 k = some s → s ∉ f.s.gs := by
    intro k s hk h0 hs
    have hky : k ≠ y := fun e => hk (e ▸ hDnF.2.2.1)
    have hn := O.nest k s h0 hky
    have hg := hGsG s hs
    have := O.ab k
    exact hk (hcov1 k (by omega) (by omega))
  have vu : ∀ v k s, v ∈ f.s.vis → k ∉ f.s.vis → f.par v = some s → f.par k = some s →
      f.s.post v < f.s.pre k ∨ f.s.post k < f.s.pre v := by
    intro v k s hv hk hpv hpk
    have hk0 := hU k s hk hpk
    have hkn : (k, true) ∉ f.s.log := fun m => hk (rel.1.2 k m)
    have hkp : (k, false) ∉ f.s.log := fun m => hk (rel.1.1.preVis k m)
    rw [fr k hkn, fpre k hkp]
    have hkab := O.ab k
    have hvw := hwin v hv
    rcases hQRf v s hpv with r1 | ⟨_, _, r3, _⟩ | ⟨_, g, mg, r2⟩
    · have hvk : v ≠ k := fun e => hk (e ▸ hv)
      rcases O.sib v k s r1 hk0 hvk with h | h
      · left
        by_cases Lq : (v, true) ∈ f.s.log
        · have := (lp v Lq).2
          rcases unv_out k hk with h2 | h2
          · omega
          · omega
        · rw [fr v Lq]; exact h
      · right
        by_cases Lp : (v, false) ∈ f.s.log
        · have := (lpre v Lp).1
          rcases unv_out k hk with h2 | h2
          · omega
          · omega
        · rw [fpre v Lp]; exact h
    · exact absurd r3 (hNoGs k s hk hk0)
    · have hg := hGsG g mg
      have hvy : v ≠ y := by
        intro e
        rw [e, C.ypar] at r2
        have hgx : g = x := (Option.some.inj r2).symm
        rw [hgx] at hg
        omega
      have hn := O.nest v g r2 hvy
      have hLp : (v, false) ∈ f.s.log := ((hst v hv).1).mpr (by omega)
      have hLq : (v, true) ∈ f.s.log := ((hst v hv).2).mpr (by omega)
      have h1 := (lpre v hLp).1
      have h2 := (lp v hLq).2
      rcases unv_out k hk with h3 | h3
      · right; omega
      · left; omega
  intro v w s hne hpv hpw
  by_cases hv : v ∈ f.s.vis <;> by_cases hw : w ∈ f.s.vis
  · rcases Nat.lt_or_ge (f.s.pre v) (f.s.pre w) with h | h
    · left
      exact hout.1.nst.sib v w s ⟨hv, np v⟩ ⟨hw, np w⟩ hne hpv hpw h
    · right
      have hne2 : f.s.pre w ≠ f.s.pre v := fun e => hne (hpinj _ _ e).symm
      exact hout.1.nst.sib w v s ⟨hw, np w⟩ ⟨hv, np v⟩ (Ne.symm hne) hpw hpv (by omega)
  · exact vu v w s hv hw hpv hpw
  · exact (vu w v s hw hv hpw hpv).symm
  · have hv0' := hU v s hv hpv
    have hw0 := hU w s hw hpw
    have hvn : (v, true) ∉ f.s.log := fun m => hv (rel.1.2 v m)
    have hwp : (w, false) ∉ f.s.log := fun m => hw (rel.1.1.preVis w m)
    have hwn : (w, true) ∉ f.s.log := fun m => hw (rel.1.2 w m)
    have hvp : (v, false) ∉ f.s.log := fun m => hv (rel.1.1.preVis v m)
    rw [fr v hvn, fpre w hwp, fr w hwn, fpre v hvp]
    exact O.sib v w s hv0' hw0 hne

end LNF.Reducible.DfsIns
