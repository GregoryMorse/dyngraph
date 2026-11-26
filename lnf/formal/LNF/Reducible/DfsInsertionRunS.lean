module

import LNF.Reducible.DfsInsertionDescentS
import LNF.Reducible.DfsInsertionRun
public import LNF.Reducible.DfsInsertionOrd

public section

/-! Whole-run stamp characterization of the insertion model. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

/-- Every vertex entered by the run is pre-stamped iff its old `pre` is at least `c0`, and
    post-stamped iff its old `post` is at most the final `chi`; `pre y = c0` at the end. -/
theorem run_stamps (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (N : Nat) (p0 : PState W) (hanc : Anc0 par0 c.root y) (hrne : c.root ≠ y)
    (E : Env c a b par0 p0) (hPr : Pr b par0 y p0) (hv0 : p0.s.vis = [])
    (hPV : PV par0 y c.root p0) (hAV : AncVis par0 c.root p0) (hlog : p0.s.log = [])
    (hc : cnt c p0 ≤ N) :
    (visit c N c.root p0).s.pre y = c.c0 ∧
    ∀ z ∈ (visit c N c.root p0).s.vis,
      ((z, false) ∈ (visit c N c.root p0).s.log ↔ c.c0 ≤ a z) ∧
      ((z, true) ∈ (visit c N c.root p0).s.log ↔ b z ≤ (visit c N c.root p0).s.chi) := by
  have hnv : c.root ∉ p0.s.vis := by rw [hv0]; simp
  obtain ⟨_, _, hp, hS⟩ := descentS c a b par0 x y r C ancx N c.root p0 hanc hrne E hPr hPV hnv
    hAV hlog hc
  exact ⟨hp, fun z mz => hS z mz (by rw [hv0]; simp)⟩

/-- Without any density assumption: the events inject into the window, so `ts <= chi + 1`. -/
theorem count_le (c0 : Nat) (a b : W → Nat) (f : PState W) (hG : Good c0 f)
    (ainj : ∀ u v, a u = a v → u = v) (binj : ∀ u v, b u = b v → u = v)
    (abne : ∀ u v, a u ≠ b v) (hc0 : c0 ≤ f.s.chi)
    (hst : ∀ z ∈ f.s.vis, ((z, false) ∈ f.s.log ↔ c0 ≤ a z) ∧
      ((z, true) ∈ f.s.log ↔ b z ≤ f.s.chi))
    (hwin : ∀ z ∈ f.s.vis, a z ≤ f.s.chi ∧ c0 ≤ b z) :
    f.s.ts ≤ f.s.chi + 1 := by
  let phi : W × Bool → Nat := fun e => if e.2 then b e.1 else a e.1
  have logvis : ∀ e ∈ f.s.log, e.1 ∈ f.s.vis := by
    intro e m
    cases e with
    | mk z bb =>
      cases bb
      · exact hG.1.preVis z m
      · exact hG.2 z m
  have inj : ∀ e ∈ f.s.log, ∀ e' ∈ f.s.log, phi e = phi e' → e = e' := by
    intro e _ e' _ h
    obtain ⟨z, bb⟩ := e
    obtain ⟨z', bb'⟩ := e'
    cases bb <;> cases bb' <;> simp only [phi, Bool.false_eq_true, ite_false, ite_true] at h
    · rw [ainj _ _ h]
    · exact absurd h (abne _ _)
    · exact absurd h.symm (abne _ _)
    · rw [binj _ _ h]
  have hnd : (f.s.log.map phi).Nodup :=
    List.pairwise_map.mpr
      ((hG.1.nodup).imp_of_mem (fun {e e'} me me' hne h => hne (inj e me e' me' h)))
  have hsub : f.s.log.map phi ⊆ List.range' c0 (f.s.chi + 1 - c0) := by
    intro t m
    rw [List.mem_range'_1]
    rw [List.mem_map] at m
    obtain ⟨e, m, rfl⟩ := m
    obtain ⟨z, bb⟩ := e
    have mz := logvis _ m
    have w := hwin z mz
    have s := hst z mz
    cases bb
    · have := s.1.mp m
      simp only [phi, Bool.false_eq_true, ite_false]
      omega
    · have := s.2.mp m
      simp only [phi, ite_true]
      omega
  have hl := hnd.length_le_of_subset hsub
  simp only [List.length_map, List.length_range'] at hl
  have := hG.1.len
  omega

/-- Counting: the events of the run realize exactly the window `[c0, chi]` once, so the final
    timestamp is `chi + 1`. -/
theorem count_ts (c0 : Nat) (a b : W → Nat) (f : PState W) (hG : Good c0 f)
    (ainj : ∀ u v, a u = a v → u = v) (binj : ∀ u v, b u = b v → u = v)
    (abne : ∀ u v, a u ≠ b v) (hc0 : c0 ≤ f.s.chi)
    (hst : ∀ z ∈ f.s.vis, ((z, false) ∈ f.s.log ↔ c0 ≤ a z) ∧
      ((z, true) ∈ f.s.log ↔ b z ≤ f.s.chi))
    (hwin : ∀ z ∈ f.s.vis, a z ≤ f.s.chi ∧ c0 ≤ b z)
    (hcov1 : ∀ v, c0 ≤ a v → a v ≤ f.s.chi → v ∈ f.s.vis)
    (hcov2 : ∀ v, c0 ≤ b v → b v ≤ f.s.chi → v ∈ f.s.vis)
    (dens : ∀ t, c0 ≤ t → t ≤ f.s.chi → ∃ v, a v = t ∨ b v = t) :
    f.s.ts = f.s.chi + 1 := by
  let phi : W × Bool → Nat := fun e => if e.2 then b e.1 else a e.1
  have logvis : ∀ e ∈ f.s.log, e.1 ∈ f.s.vis := by
    intro e m
    cases e with
    | mk z bb =>
      cases bb
      · exact hG.1.preVis z m
      · exact hG.2 z m
  have inj : ∀ e ∈ f.s.log, ∀ e' ∈ f.s.log, phi e = phi e' → e = e' := by
    intro e _ e' _ h
    obtain ⟨z, bb⟩ := e
    obtain ⟨z', bb'⟩ := e'
    cases bb <;> cases bb' <;> simp only [phi, Bool.false_eq_true, ite_false, ite_true] at h
    · rw [ainj _ _ h]
    · exact absurd h (abne _ _)
    · exact absurd h.symm (abne _ _)
    · rw [binj _ _ h]
  have hnd : (f.s.log.map phi).Nodup := List.pairwise_map.mpr
    ((hG.1.nodup).imp_of_mem (fun {e e'} me me' hne h => hne (inj e me e' me' h)))
  have hmem : ∀ t, t ∈ f.s.log.map phi ↔ t ∈ List.range' c0 (f.s.chi + 1 - c0) := by
    intro t
    rw [List.mem_range'_1, List.mem_map]
    constructor
    · rintro ⟨e, m, rfl⟩
      obtain ⟨z, bb⟩ := e
      have mz := logvis _ m
      have w := hwin z mz
      have s := hst z mz
      cases bb
      · have := s.1.mp m
        simp only [phi, Bool.false_eq_true, ite_false]
        omega
      · have := s.2.mp m
        simp only [phi, ite_true]
        omega
    · intro h
      obtain ⟨v, hv⟩ := dens t (by omega) (by omega)
      rcases hv with hv | hv
      · have mv := hcov1 v (by omega) (by omega)
        exact ⟨(v, false), (hst v mv).1.mpr (by omega), by simp [phi, hv]⟩
      · have mv := hcov2 v (by omega) (by omega)
        exact ⟨(v, true), (hst v mv).2.mpr (by omega), by simp [phi, hv]⟩
  have hperm : (f.s.log.map phi).Perm (List.range' c0 (f.s.chi + 1 - c0)) :=
    (List.perm_ext_iff_of_nodup hnd (List.nodup_range' ..)).mpr hmem
  have hl := hperm.length_eq
  simp only [List.length_map, List.length_range'] at hl
  have := hG.1.len
  omega

/-- Window completeness of the run (both for old `pre` and old `post` values). -/
theorem run_cov (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (N : Nat) (p0 : PState W) (hanc : Anc0 par0 c.root y) (hrne : c.root ≠ y)
    (E : Env c a b par0 p0) (hPr : Pr b par0 y p0) (hv0 : p0.s.vis = [])
    (hPV : PV par0 y c.root p0) (hAV : AncVis par0 c.root p0) (hlog : p0.s.log = [])
    (hc : cnt c p0 ≤ N) (htot : ∀ v, v ≠ c.root → ∃ w, par0 v = some w) :
    (∀ v, c.c0 ≤ a v → a v ≤ (visit c N c.root p0).s.chi → v ∈ (visit c N c.root p0).s.vis) ∧
    (∀ v, c.c0 ≤ b v → b v ≤ (visit c N c.root p0).s.chi → v ∈ (visit c N c.root p0).s.vis) := by
  have O := C.old
  have c0e := O.c0eq
  have hnv : c.root ∉ p0.s.vis := by rw [hv0]; simp
  have np : ∀ z, z ∉ p0.s.vis := by intro z; rw [hv0]; simp
  obtain ⟨_, D, _⟩ := descentU c a b par0 x y r C ancx N c.root p0 hanc hrne E hPr hPV hnv hAV hc
  obtain ⟨hpy, hst⟩ := run_stamps c a b par0 x y r C ancx N p0 hanc hrne E hPr hv0 hPV hAV hlog hc
  have cov := coverage c a b par0 x y r C ancx N p0 hanc hrne E hPr hv0 hPV hAV hc htot
  have rootvis := visit_enters c C.hvs N c.root p0 hnv hc
  have rel := visit_rel c N c.root p0 E.good hnv
  have hchi : b y ≤ (visit c N c.root p0).s.chi := by
    have := rel.2.2.2.2.1; rw [hPr.2.2.2] at this; exact this
  have hxb := O.ab x
  have hyb := O.ab y
  have hfwd := O.fwd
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
      omega
    · rw [(E.stamps _ hnv).2]; omega)
  have hcov1 : ∀ v, c.c0 ≤ a v → a v ≤ (visit c N c.root p0).s.chi →
      v ∈ (visit c N c.root p0).s.vis := by
    intro v h1 h2
    by_cases hv : v = c.root
    · rw [hv]; exact rootvis
    · exact cov v hv h1 h2
  refine ⟨hcov1, ?_⟩
  intro v h1 h2
  by_cases hav : c.c0 ≤ a v
  · exact hcov1 v hav (by have := O.ab v; omega)
  · have hvb : c.c0 ≤ b v := h1
    by_cases hbe : b v = c.c0
    · have hvx : v = x := O.binj _ _ (hbe.trans c0e)
      have hxy : x ≠ y := fun e => by rw [e] at hfwd; omega
      rw [hvx]
      exact D.2.2.2.2.2.2 x (Anc0.step (Anc0.refl x) C.ypar) hxy
    · obtain ⟨g1, g2⟩ := chain_anc O ancx v (by omega) (by omega)
      have hwy : v ≠ y := fun e => by rw [e] at hav; have := O.fwd; omega
      exact D.2.2.2.2.2.2 v (Anc0.step (ancx v g1 g2) C.ypar) hwy

/-- The final timestamp of the whole insertion run is `chi_final + 1`. -/
theorem run_ts (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (N : Nat) (p0 : PState W) (hanc : Anc0 par0 c.root y) (hrne : c.root ≠ y)
    (E : Env c a b par0 p0) (hPr : Pr b par0 y p0) (hv0 : p0.s.vis = [])
    (hPV : PV par0 y c.root p0) (hAV : AncVis par0 c.root p0) (hlog : p0.s.log = [])
    (hc : cnt c p0 ≤ N) (htot : ∀ v, v ≠ c.root → ∃ w, par0 v = some w)
    (dens : ∀ t, c.c0 ≤ t → t ≤ (visit c N c.root p0).s.chi → ∃ v, a v = t ∨ b v = t) :
    (visit c N c.root p0).s.ts = (visit c N c.root p0).s.chi + 1 := by
  have O := C.old
  have c0e := O.c0eq
  have hnv : c.root ∉ p0.s.vis := by rw [hv0]; simp
  have np : ∀ z, z ∉ p0.s.vis := by intro z; rw [hv0]; simp
  obtain ⟨_, D, _⟩ := descentU c a b par0 x y r C ancx N c.root p0 hanc hrne E hPr hPV hnv hAV hc
  obtain ⟨hpy, hst⟩ := run_stamps c a b par0 x y r C ancx N p0 hanc hrne E hPr hv0 hPV hAV hlog hc
  have cov := coverage c a b par0 x y r C ancx N p0 hanc hrne E hPr hv0 hPV hAV hc htot
  have rootvis := visit_enters c C.hvs N c.root p0 hnv hc
  have rel := visit_rel c N c.root p0 E.good hnv
  have hchi : b y ≤ (visit c N c.root p0).s.chi := by
    have := rel.2.2.2.2.1; rw [hPr.2.2.2] at this; exact this
  have hxb := O.ab x
  have hyb := O.ab y
  have hfwd := O.fwd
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
      omega
    · rw [(E.stamps _ hnv).2]; omega)
  have hcov1 : ∀ v, c.c0 ≤ a v → a v ≤ (visit c N c.root p0).s.chi →
      v ∈ (visit c N c.root p0).s.vis := by
    intro v h1 h2
    by_cases hv : v = c.root
    · rw [hv]; exact rootvis
    · exact cov v hv h1 h2
  refine count_ts c.c0 a b (visit c N c.root p0) rel.1 O.ainj O.binj O.abne (by omega)
    hst ?_ hcov1 ?_ dens
  · intro z mz
    have := hW z mz (np z)
    rw [(E.stamps z (np z)).1, (E.stamps z (np z)).2] at this
    exact this
  · intro v h1 h2
    by_cases hav : c.c0 ≤ a v
    · exact hcov1 v hav (by have := O.ab v; omega)
    · have hvb : c.c0 ≤ b v := h1
      by_cases hbe : b v = c.c0
      · have hvx : v = x := O.binj _ _ (hbe.trans c0e)
        have hxy : x ≠ y := fun e => by rw [e] at hfwd; omega
        rw [hvx]
        exact D.2.2.2.2.2.2 x (Anc0.step (Anc0.refl x) C.ypar) hxy
      · obtain ⟨g1, g2⟩ := chain_anc O ancx v (by omega) (by omega)
        have hwy : v ≠ y := fun e => by rw [e] at hav; have := O.fwd; omega
        exact D.2.2.2.2.2.2 v (Anc0.step (ancx v g1 g2) C.ypar) hwy

/-- The new numbering (final `pre`/`post`) is injective and its event values are pairwise
    distinct: window values come from the log, all other values are untouched old ones. -/
theorem new_numbering (c0 : Nat) (a b : W → Nat) (f : PState W) (hG : Good c0 f)
    (ainj : ∀ u v, a u = a v → u = v) (binj : ∀ u v, b u = b v → u = v)
    (abne : ∀ u v, a u ≠ b v) (hts : f.s.ts ≤ f.s.chi + 1)
    (hst : ∀ z ∈ f.s.vis, ((z, false) ∈ f.s.log ↔ c0 ≤ a z) ∧
      ((z, true) ∈ f.s.log ↔ b z ≤ f.s.chi))
    (hcov1 : ∀ v, c0 ≤ a v → a v ≤ f.s.chi → v ∈ f.s.vis)
    (hcov2 : ∀ v, c0 ≤ b v → b v ≤ f.s.chi → v ∈ f.s.vis)
    (hpreF : ∀ v, (v, false) ∉ f.s.log → f.s.pre v = a v)
    (hpostF : ∀ v, (v, true) ∉ f.s.log → f.s.post v = b v) :
    (∀ u v, f.s.pre u = f.s.pre v → u = v) ∧ (∀ u v, f.s.post u = f.s.post v → u = v) ∧
    (∀ u v, f.s.pre u ≠ f.s.post v) := by
  have A : ∀ v, (v, false) ∉ f.s.log → ¬ (c0 ≤ a v ∧ a v ≤ f.s.chi) := by
    intro v nl ⟨h1, h2⟩
    exact nl ((hst v (hcov1 v h1 h2)).1.mpr h1)
  have B : ∀ v, (v, true) ∉ f.s.log → ¬ (c0 ≤ b v ∧ b v ≤ f.s.chi) := by
    intro v nl ⟨h1, h2⟩
    exact nl ((hst v (hcov2 v h1 h2)).2.mpr h2)
  have CP : ∀ v, (v, false) ∈ f.s.log → c0 ≤ f.s.pre v ∧ f.s.pre v ≤ f.s.chi := by
    intro v m
    have := hG.1.range _ m
    simp only [stamp, Bool.false_eq_true, ite_false] at this
    omega
  have CQ : ∀ v, (v, true) ∈ f.s.log → c0 ≤ f.s.post v ∧ f.s.post v ≤ f.s.chi := by
    intro v m
    have := hG.1.range _ m
    simp only [stamp, ite_true] at this
    omega
  have inj := hG.1.inj
  refine ⟨?_, ?_, ?_⟩
  · intro u v h
    by_cases lu : (u, false) ∈ f.s.log <;> by_cases lv : (v, false) ∈ f.s.log
    · have := inj _ lu _ lv (by simpa [stamp] using h)
      exact (Prod.mk.inj this).1
    · have := CP u lu
      have := A v lv
      rw [hpreF v lv] at h
      exfalso; apply this; omega
    · have := CP v lv
      have := A u lu
      rw [hpreF u lu] at h
      exfalso; apply this; omega
    · rw [hpreF u lu, hpreF v lv] at h
      exact ainj _ _ h
  · intro u v h
    by_cases lu : (u, true) ∈ f.s.log <;> by_cases lv : (v, true) ∈ f.s.log
    · have := inj _ lu _ lv (by simpa [stamp] using h)
      exact (Prod.mk.inj this).1
    · have := CQ u lu
      have := B v lv
      rw [hpostF v lv] at h
      exfalso; apply this; omega
    · have := CQ v lv
      have := B u lu
      rw [hpostF u lu] at h
      exfalso; apply this; omega
    · rw [hpostF u lu, hpostF v lv] at h
      exact binj _ _ h
  · intro u v h
    by_cases lu : (u, false) ∈ f.s.log <;> by_cases lv : (v, true) ∈ f.s.log
    · have := inj _ lu _ lv (by simpa [stamp] using h)
      exact absurd (Prod.mk.inj this).2 (by decide)
    · have := CP u lu
      have := B v lv
      rw [hpostF v lv] at h
      apply this; omega
    · have := CQ v lv
      have := A u lu
      rw [hpreF u lu] at h
      apply this; omega
    · rw [hpreF u lu, hpostF v lv] at h
      exact abne _ _ h

/-- Every interval of the new numbering is valid: `pre' z < post' z`. -/
theorem new_interval (c0 : Nat) (a b : W → Nat) (f : PState W) (hG : Good c0 f)
    (ab : ∀ w, a w < b w) (hts : f.s.ts ≤ f.s.chi + 1) (hord : OrdS f.s)
    (hst : ∀ z ∈ f.s.vis, ((z, false) ∈ f.s.log ↔ c0 ≤ a z) ∧
      ((z, true) ∈ f.s.log ↔ b z ≤ f.s.chi))
    (hwin : ∀ z ∈ f.s.vis, a z ≤ f.s.chi ∧ c0 ≤ b z)
    (hpreF : ∀ v, (v, false) ∉ f.s.log → f.s.pre v = a v)
    (hpostF : ∀ v, (v, true) ∉ f.s.log → f.s.post v = b v) :
    ∀ z, f.s.pre z < f.s.post z := by
  intro z
  by_cases l1 : (z, false) ∈ f.s.log <;> by_cases l2 : (z, true) ∈ f.s.log
  · exact hord z l1 l2
  · have mz := hG.1.preVis z l1
    have r := hG.1.range _ l1
    simp only [stamp, Bool.false_eq_true, ite_false] at r
    have w := hwin z mz
    have s := hst z mz
    rw [hpostF z l2]
    have : ¬ b z ≤ f.s.chi := fun h => l2 (s.2.mpr h)
    omega
  · have mz := hG.2 z l2
    have r := hG.1.range _ l2
    simp only [stamp, ite_true] at r
    have s := hst z mz
    rw [hpreF z l1]
    have : ¬ c0 ≤ a z := fun h => l1 (s.1.mpr h)
    omega
  · rw [hpreF z l1, hpostF z l2]
    exact ab z

/-- `ts_final <= chi_final + 1` for the whole run (no density needed). -/
theorem run_ts_le (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (N : Nat) (p0 : PState W) (hanc : Anc0 par0 c.root y) (hrne : c.root ≠ y)
    (E : Env c a b par0 p0) (hPr : Pr b par0 y p0) (hv0 : p0.s.vis = [])
    (hPV : PV par0 y c.root p0) (hAV : AncVis par0 c.root p0) (hlog : p0.s.log = [])
    (hc : cnt c p0 ≤ N) (htot : ∀ v, v ≠ c.root → ∃ w, par0 v = some w) :
    (visit c N c.root p0).s.ts ≤ (visit c N c.root p0).s.chi + 1 := by
  have O := C.old
  have c0e := O.c0eq
  have hnv : c.root ∉ p0.s.vis := by rw [hv0]; simp
  have np : ∀ z, z ∉ p0.s.vis := by intro z; rw [hv0]; simp
  obtain ⟨_, hst⟩ := run_stamps c a b par0 x y r C ancx N p0 hanc hrne E hPr hv0 hPV hAV hlog hc
  have rel := visit_rel c N c.root p0 E.good hnv
  have hchi : b y ≤ (visit c N c.root p0).s.chi := by
    have := rel.2.2.2.2.1; rw [hPr.2.2.2] at this; exact this
  have hxb := O.ab x
  have hyb := O.ab y
  have hfwd := O.fwd
  have hrx : Anc0 par0 c.root x := anc_last C.ypar hanc hrne
  have hnyx : ¬ Anc0 par0 y x := by
    intro h
    have := anc_a O C.ypar h
    omega
  have hcr := contain O hrx hnyx
  have hW := visit_win c N c.root p0 E.good hnv (by
    refine ⟨?_, ?_⟩
    · rw [(E.stamps _ hnv).1, hPr.2.2.2]
      have := anc_a O C.ypar hanc
      omega
    · rw [(E.stamps _ hnv).2]; omega)
  exact count_le c.c0 a b (visit c N c.root p0) rel.1 O.ainj O.binj O.abne (by omega) (by
    intro z mz; exact hst z mz) (by
    intro z mz
    have := hW z mz (np z)
    rw [(E.stamps z (np z)).1, (E.stamps z (np z)).2] at this
    exact this)

/-- Frame facts and numbering for the whole run: final `pre`/`post` are injective and distinct. -/
theorem run_numbering (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (N : Nat) (p0 : PState W) (hanc : Anc0 par0 c.root y) (hrne : c.root ≠ y)
    (E : Env c a b par0 p0) (hPr : Pr b par0 y p0) (hv0 : p0.s.vis = [])
    (hPV : PV par0 y c.root p0) (hAV : AncVis par0 c.root p0) (hlog : p0.s.log = [])
    (hc : cnt c p0 ≤ N) (htot : ∀ v, v ≠ c.root → ∃ w, par0 v = some w) :
    (∀ u v, (visit c N c.root p0).s.pre u = (visit c N c.root p0).s.pre v → u = v) ∧
    (∀ u v, (visit c N c.root p0).s.post u = (visit c N c.root p0).s.post v → u = v) ∧
    (∀ u v, (visit c N c.root p0).s.pre u ≠ (visit c N c.root p0).s.post v) := by
  have O := C.old
  have hnv : c.root ∉ p0.s.vis := by rw [hv0]; simp
  have np : ∀ z, z ∉ p0.s.vis := by intro z; rw [hv0]; simp
  obtain ⟨_, hst⟩ := run_stamps c a b par0 x y r C ancx N p0 hanc hrne E hPr hv0 hPV hAV hlog hc
  obtain ⟨hcov1, hcov2⟩ := run_cov c a b par0 x y r C ancx N p0 hanc hrne E hPr hv0 hPV hAV hlog
    hc htot
  have hts := run_ts_le c a b par0 x y r C ancx N p0 hanc hrne E hPr hv0 hPV hAV hlog hc htot
  have rel := visit_rel c N c.root p0 E.good hnv
  exact new_numbering c.c0 a b (visit c N c.root p0) rel.1 O.ainj O.binj O.abne hts hst hcov1 hcov2
    (fun v nl => by
      rw [rel.2.2.2.2.2.1 v (fun m => absurd m nl)]
      exact (E.stamps v (np v)).1)
    (fun v nl => by
      rw [rel.2.2.2.2.2.2 v (fun m => absurd m nl)]
      exact (E.stamps v (np v)).2)

/-- Every interval of the final numbering of the whole run is valid. -/
theorem run_interval (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (N : Nat) (p0 : PState W) (hanc : Anc0 par0 c.root y) (hrne : c.root ≠ y)
    (E : Env c a b par0 p0) (hPr : Pr b par0 y p0) (hv0 : p0.s.vis = [])
    (hPV : PV par0 y c.root p0) (hAV : AncVis par0 c.root p0) (hlog : p0.s.log = [])
    (hc : cnt c p0 ≤ N) (htot : ∀ v, v ≠ c.root → ∃ w, par0 v = some w) :
    ∀ z, (visit c N c.root p0).s.pre z < (visit c N c.root p0).s.post z := by
  have O := C.old
  have c0e := O.c0eq
  have hnv : c.root ∉ p0.s.vis := by rw [hv0]; simp
  have np : ∀ z, z ∉ p0.s.vis := by intro z; rw [hv0]; simp
  obtain ⟨_, hst⟩ := run_stamps c a b par0 x y r C ancx N p0 hanc hrne E hPr hv0 hPV hAV hlog hc
  have rel := visit_rel c N c.root p0 E.good hnv
  have hts := run_ts_le c a b par0 x y r C ancx N p0 hanc hrne E hPr hv0 hPV hAV hlog hc htot
  have hord := visit_ord c N c.root p0 E.good hnv (by
    intro z m; rw [hlog] at m; exact absurd m (by simp))
  have hchi : b y ≤ (visit c N c.root p0).s.chi := by
    have := rel.2.2.2.2.1; rw [hPr.2.2.2] at this; exact this
  have hxb := O.ab x
  have hyb := O.ab y
  have hfwd := O.fwd
  have hrx : Anc0 par0 c.root x := anc_last C.ypar hanc hrne
  have hnyx : ¬ Anc0 par0 y x := by
    intro h
    have := anc_a O C.ypar h
    omega
  have hcr := contain O hrx hnyx
  have hW := visit_win c N c.root p0 E.good hnv (by
    refine ⟨?_, ?_⟩
    · rw [(E.stamps _ hnv).1, hPr.2.2.2]
      have := anc_a O C.ypar hanc
      omega
    · rw [(E.stamps _ hnv).2]; omega)
  exact new_interval c.c0 a b (visit c N c.root p0) rel.1 O.ab hts hord hst (by
    intro z mz
    have := hW z mz (np z)
    rw [(E.stamps z (np z)).1, (E.stamps z (np z)).2] at this
    exact this)
    (fun v nl => by
      rw [rel.2.2.2.2.2.1 v (fun m => absurd m nl)]
      exact (E.stamps v (np v)).1)
    (fun v nl => by
      rw [rel.2.2.2.2.2.2 v (fun m => absurd m nl)]
      exact (E.stamps v (np v)).2)

end LNF.Reducible.DfsIns
