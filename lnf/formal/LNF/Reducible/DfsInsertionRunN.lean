module

import LNF.Reducible.DfsInsertionNestD
import LNF.Reducible.DfsInsertionQI
public import LNF.Reducible.DfsInsertionRunP
import LNF.Reducible.DfsInsertionDescentP

public section

/-! `parent_inside` (post side) and `root_inside` of the final tree of the whole insertion run. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

theorem run_post_inside (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (N : Nat) (p0 : PState W) (hanc : Anc0 par0 c.root y) (hrne : c.root ≠ y)
    (E : Env c a b par0 p0) (hPr : Pr b par0 y p0) (hv0 : p0.s.vis = [])
    (hPV : PV par0 y c.root p0) (hAV : AncVis par0 c.root p0) (hlog : p0.s.log = [])
    (hc : cnt c p0 ≤ N) (htot : ∀ v, v ≠ c.root → ∃ w, par0 v = some w)
    (hrp : par0 c.root = none) (hrootlow : ∀ v, v ≠ c.root → a c.root < a v)
    (hId : ∀ z, p0.s.pre z = a z)
    (hrootb : ∀ v, v ≠ c.root → b v < b c.root) (hrb : b r ≤ b c.root) :
    (∀ v w, (visit c N c.root p0).par v = some w →
      (visit c N c.root p0).s.post v ≤ (visit c N c.root p0).s.post w) ∧
    (∀ v, v ≠ c.root →
      (visit c N c.root p0).s.pre c.root ≤ (visit c N c.root p0).s.pre v ∧
      (visit c N c.root p0).s.post v ≤ (visit c N c.root p0).s.post c.root) := by
  have O := C.old
  have c0e := O.c0eq
  have hnv : c.root ∉ p0.s.vis := by rw [hv0]; simp
  have np : ∀ z, z ∉ p0.s.vis := by intro z; rw [hv0]; simp
  have hxb := O.ab x
  have hrlow : a c.root < c.c0 := by
    have := anc_a O C.ypar (anc_last C.ypar hanc hrne)
    omega
  have hP3 : PI3 c.root par0 p0 := by
    intro v w m _
    rw [hPr.2.2.1] at m
    exact Or.inr (Or.inl m)
  have hQ0 : QI c.root b p0 := by
    intro v w m
    rw [hPr.2.2.1] at m
    by_cases e : v = y
    · right; right
      rw [hPr.2.2.2, e]; exact Nat.le_refl _
    · right; left
      exact (O.nest v w m e).2
  obtain ⟨hEnv, hDnF⟩ := descent c a b par0 x y r C ancx N c.root p0 hanc hrne E hPr hPV hnv hAV hc
  have hD2 := descentP c a b par0 x y r C ancx hrp hanc hrne N c.root p0 hanc hrne E hPr hPV hnv
    hAV hlog hId (fun z m => by rw [hv0] at m; simp at m) hc
  obtain ⟨_, hst⟩ := run_stamps c a b par0 x y r C ancx N p0 hanc hrne E hPr hv0 hPV hAV hlog hc
  obtain ⟨_, hcov2⟩ := run_cov c a b par0 x y r C ancx N p0 hanc hrne E hPr hv0 hPV hAV hlog hc htot
  have hts := run_ts_le c a b par0 x y r C ancx N p0 hanc hrne E hPr hv0 hPV hAV hlog hc htot
  have rel := visit_rel c N c.root p0 E.good hnv
  have hP3f := visit_pi3 c par0 N c.root p0 hP3
  have hQf := (visit_qi c a b N c.root p0 E.good (fun v nv => E.stamps v nv) hQ0 hnv).1
  have hout := descentN c a b par0 x y r C ancx hrp hanc hrne N c.root p0 hanc hrne E hPr hPV hnv
    hAV hlog hId (fun z m => by rw [hv0] at m; simp at m) hP3 hc
  generalize visit c N c.root p0 = f at *
  have lp : ∀ z, (z, true) ∈ f.s.log → c.c0 ≤ f.s.post z ∧ f.s.post z ≤ f.s.chi := by
    intro z hl
    have rg := rel.1.1.range _ hl
    simp only [stamp, ite_true] at rg
    omega
  have fr : ∀ z, (z, true) ∉ f.s.log → f.s.post z = b z := by
    intro z hl
    rw [rel.2.2.2.2.2.2 z (fun m => absurd m hl)]
    exact (E.stamps z (np z)).2
  have fpre : ∀ z, (z, false) ∉ f.s.log → f.s.pre z = a z := by
    intro z hl
    rw [rel.2.2.2.2.2.1 z (fun m => absurd m hl)]
    exact hId z
  have F3 : ∀ z ∈ f.s.vis, (z, true) ∈ f.s.log ↔ b z ≤ f.s.chi := fun z hz => (hst z hz).2
  have rootvis := hD2.2.2.1
  have F4 : (c.root, true) ∉ f.s.log := by
    intro m
    have h1 := (F3 _ rootvis).mp m
    have h2 := hDnF.1
    omega
  refine ⟨?_, ?_⟩
  · intro v w hw
    by_cases hv : v ∈ f.s.vis
    · have hwv : w ∈ f.s.vis := (hD2.2.1 v hv w hw).1
      by_cases Lv : (v, true) ∈ f.s.log <;> by_cases Lw : (w, true) ∈ f.s.log
      · exact Nat.le_of_lt (hout.1.nst.ps2 v w ⟨hv, np v⟩ ⟨hwv, np w⟩ hw Lv Lw)
      · have h1 := (lp v Lv).2
        have h2 : ¬ b w ≤ f.s.chi := fun h => Lw ((F3 w hwv).mpr h)
        rw [fr w Lw]; omega
      · exfalso
        have h1 : ¬ b v ≤ f.s.chi := fun h => Lv ((F3 v hv).mpr h)
        have h2 := (F3 w hwv).mp Lw
        rcases hQf v w hw with e | e | e
        · rw [e] at Lw; exact F4 Lw
        · omega
        · omega
      · rw [fr v Lv, fr w Lw]
        rcases hQf v w hw with e | e | e
        · rw [e]
          refine Nat.le_of_lt (hrootb v (fun h => ?_))
          rw [h, hD2.2.2.2.1] at hw
          exact absurd hw (by simp)
        · exact Nat.le_of_lt e
        · exact absurd ((F3 v hv).mpr e) Lv
    · have hLv : (v, true) ∉ f.s.log := fun m => hv (rel.1.2 v m)
      have hnotgs : v ∉ f.s.gs := fun m => hv (hDnF.2.2.2.1 v m)
      have hvr : v ≠ c.root := fun h => hv (h ▸ rootvis)
      rcases hP3f v w hw hv with e | e | e
      · rw [fr v hLv, e, fr c.root F4]
        exact Nat.le_of_lt (hrootb v hvr)
      · have hvy : v ≠ y := fun h => hv (h ▸ hDnF.2.2.1)
        have hb := (O.nest v w e hvy).2
        by_cases Lw : (w, true) ∈ f.s.log
        · have hwv := rel.1.2 w Lw
          have h2 := (F3 w hwv).mp Lw
          have h3 := (lp w Lw).1
          rw [fr v hLv]
          have : b v < c.c0 := Classical.byContradiction fun hn =>
            hv (hcov2 v (by omega) (by omega))
          omega
        · rw [fr v hLv, fr w Lw]; omega
      · exact absurd e hnotgs
  · intro v hvr
    have hrootpre : f.s.pre c.root = a c.root := by
      apply fpre
      intro m
      have := ((hst _ rootvis).1).mp m
      omega
    refine ⟨?_, ?_⟩
    · by_cases hv : v ∈ f.s.vis
      · have := hD2.2.2.2.2 v hv hvr
        omega
      · have hn : (v, false) ∉ f.s.log := fun m => hv (rel.1.1.preVis v m)
        rw [hrootpre, fpre v hn]
        exact Nat.le_of_lt (hrootlow v hvr)
    · rw [fr c.root F4]
      by_cases Lv : (v, true) ∈ f.s.log
      · have := (lp v Lv).2
        have := hDnF.1
        omega
      · rw [fr v Lv]
        exact Nat.le_of_lt (hrootb v hvr)

end LNF.Reducible.DfsIns
