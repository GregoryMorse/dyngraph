module

import LNF.Reducible.DfsInsertionDescentP
public import LNF.Reducible.DfsInsertionRunS

public section

/-! `parent_strict` of the final tree of the whole insertion run. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

theorem run_parent_strict (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (N : Nat) (p0 : PState W) (hanc : Anc0 par0 c.root y) (hrne : c.root ≠ y)
    (E : Env c a b par0 p0) (hPr : Pr b par0 y p0) (hv0 : p0.s.vis = [])
    (hPV : PV par0 y c.root p0) (hAV : AncVis par0 c.root p0) (hlog : p0.s.log = [])
    (hc : cnt c p0 ≤ N) (htot : ∀ v, v ≠ c.root → ∃ w, par0 v = some w)
    (hrp : par0 c.root = none) (hrootlow : ∀ v, v ≠ c.root → a c.root < a v)
    (hId : ∀ z, p0.s.pre z = a z) :
    ∀ v w, (visit c N c.root p0).par v = some w →
      (visit c N c.root p0).s.pre w < (visit c N c.root p0).s.pre v := by
  have O := C.old
  have c0e := O.c0eq
  have hnv : c.root ∉ p0.s.vis := by rw [hv0]; simp
  obtain ⟨hEnv, hDnF⟩ := descent c a b par0 x y r C ancx N c.root p0 hanc hrne E hPr hPV hnv hAV hc
  have hD2 := descentP c a b par0 x y r C ancx hrp hanc hrne N c.root p0 hanc hrne E hPr hPV hnv
    hAV hlog hId (fun z m => by rw [hv0] at m; simp at m) hc
  obtain ⟨_, hst⟩ := run_stamps c a b par0 x y r C ancx N p0 hanc hrne E hPr hv0 hPV hAV hlog hc
  obtain ⟨hcov1, _⟩ := run_cov c a b par0 x y r C ancx N p0 hanc hrne E hPr hv0 hPV hAV hlog hc htot
  have hts := run_ts_le c a b par0 x y r C ancx N p0 hanc hrne E hPr hv0 hPV hAV hlog hc htot
  have rel := visit_rel c N c.root p0 E.good hnv
  have prel := visit_prel c N c.root p0
  have hxb := O.ab x
  have hrlow : a c.root < c.c0 := by
    have := anc_a O C.ypar (anc_last C.ypar hanc hrne)
    omega
  intro v w hw
  by_cases hv : v ∈ (visit c N c.root p0).s.vis
  · exact (hD2.2.1 v hv w hw).2
  · rcases prel.2.2 v hv with e | e | e
    · rw [hw, hPr.2.2.1] at e
      have hav : (visit c N c.root p0).s.pre v = a v := (hEnv.stamps v hv).1
      rw [hav]
      by_cases hwv : w ∈ (visit c N c.root p0).s.vis
      · by_cases hl : (w, false) ∈ (visit c N c.root p0).s.log
        · have h1 := (hst w hwv).1.mp hl
          have rg := rel.1.1.range _ hl
          simp only [stamp, Bool.false_eq_true, ite_false] at rg
          have hlt := step_a O C.ypar e.symm
          refine Classical.byContradiction fun hnot => ?_
          exact hv (hcov1 v (by omega) (by omega))
        · rw [rel.2.2.2.2.2.1 w (fun m => absurd m hl), hId]
          exact step_a O C.ypar e.symm
      · rw [(hEnv.stamps w hwv).1]
        exact step_a O C.ypar e.symm
    · have hwr : w = c.root := by
        rw [hw] at e; exact Option.some.inj e
      have hvr : v ≠ c.root := by
        intro h
        rw [h, hD2.2.2.2.1] at hw
        exact absurd hw (by simp)
      have rootvis := hD2.2.2.1
      have hl : (c.root, false) ∉ (visit c N c.root p0).s.log := by
        intro m
        have := (hst c.root rootvis).1.mp m
        omega
      rw [hwr, rel.2.2.2.2.2.1 c.root (fun m => absurd m hl), hId, (hEnv.stamps v hv).1]
      exact hrootlow v hvr
    · exact absurd (hDnF.2.2.2.1 v e) hv

end LNF.Reducible.DfsIns
