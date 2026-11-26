module

public import LNF.Reducible.DfsInsertionOptRun
public import LNF.DfsFramework

public section

/-! The `FrameworkFacts` of the concrete insertion run, except `inside` (the no-forward-cross
    property between two windowed vertices), which is isolated as an explicit premise. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

open ReducibleFlow.Formal LNF
open Classical

universe u

/-- everything the run-level theorems need about the caller's setup -/
structure RunHyps {W : Type u} (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (p0 : PState W) : Prop where
  C : Ctx c a b par0 x y r
  ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x
  hanc : Anc0 par0 c.root y
  hrne : c.root ≠ y
  E : Env c a b par0 p0
  hPr : Pr b par0 y p0
  hv0 : p0.s.vis = []
  hPV : PV par0 y c.root p0
  hAV : AncVis par0 c.root p0
  hlog : p0.s.log = []
  htot : ∀ v, v ≠ c.root → ∃ w, par0 v = some w
  hrp : par0 c.root = none
  hrootlow : ∀ v, v ≠ c.root → a c.root < a v
  hId : ∀ z, p0.s.pre z = a z

/-- the final state of a run: stamps, windows and coverage in one place -/
structure FinalFacts {W : Type u} (c : Cfg W) (a b : W → Nat) (y : W) (f : PState W) : Prop where
  pre_iff : ∀ z, (z, false) ∈ f.s.log ↔ (z ∈ f.s.vis ∧ c.c0 ≤ a z)
  post_iff : ∀ z, (z, true) ∈ f.s.log ↔ (z ∈ f.s.vis ∧ b z ≤ f.s.chi)
  pre_rng : ∀ z, (z, false) ∈ f.s.log → c.c0 ≤ f.s.pre z ∧ f.s.pre z ≤ f.s.chi
  post_rng : ∀ z, (z, true) ∈ f.s.log → c.c0 ≤ f.s.post z ∧ f.s.post z ≤ f.s.chi
  pre_fr : ∀ z, (z, false) ∉ f.s.log → f.s.pre z = a z
  post_fr : ∀ z, (z, true) ∉ f.s.log → f.s.post z = b z
  cov1 : ∀ v, c.c0 ≤ a v → a v ≤ f.s.chi → v ∈ f.s.vis
  cov2 : ∀ v, c.c0 ≤ b v → b v ≤ f.s.chi → v ∈ f.s.vis
  win : ∀ z ∈ f.s.vis, a z ≤ f.s.chi ∧ c.c0 ≤ b z
  c0chi : c.c0 ≤ f.s.chi
  chiy : b y ≤ f.s.chi

theorem run_final_facts {W : Type u} [DecidableEq W] (c : Cfg W) (a b : W → Nat)
    (par0 : W → Option W) (x y r : W) (p0 : PState W) (H : RunHyps c a b par0 x y r p0)
    (N : Nat) (hc : cnt c p0 ≤ N) :
    FinalFacts c a b y (visit c N c.root p0) := by
  obtain ⟨C, ancx, hanc, hrne, E, hPr, hv0, hPV, hAV, hlog, htot, hrp, hrootlow, hId⟩ := H
  have O := C.old
  have c0e := O.c0eq
  have hnv : c.root ∉ p0.s.vis := by rw [hv0]; simp
  have np : ∀ z, z ∉ p0.s.vis := by intro z; rw [hv0]; simp
  have hxb := O.ab x
  have hyb := O.ab y
  have hfwd := O.fwd
  obtain ⟨_, hst⟩ := run_stamps c a b par0 x y r C ancx N p0 hanc hrne E hPr hv0 hPV hAV hlog hc
  obtain ⟨hcov1, hcov2⟩ := run_cov c a b par0 x y r C ancx N p0 hanc hrne E hPr hv0 hPV hAV hlog
    hc htot
  have hts := run_ts_le c a b par0 x y r C ancx N p0 hanc hrne E hPr hv0 hPV hAV hlog hc htot
  have rel := visit_rel c N c.root p0 E.good hnv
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
  have hwin : ∀ z, z ∈ (visit c N c.root p0).s.vis →
      a z ≤ (visit c N c.root p0).s.chi ∧ c.c0 ≤ b z := by
    intro z mz
    have := hW z mz (np z)
    rw [(E.stamps z (np z)).1, (E.stamps z (np z)).2] at this
    exact this
  have hchib : b y ≤ (visit c N c.root p0).s.chi := by
    have := rel.2.2.2.2.1; rw [hPr.2.2.2] at this; exact this
  generalize visit c N c.root p0 = f at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hcov1, hcov2, hwin, by omega, hchib⟩
  · intro z
    constructor
    · intro hl
      have hv := rel.1.1.preVis z hl
      exact ⟨hv, ((hst z hv).1).mp hl⟩
    · rintro ⟨hv, h⟩
      exact ((hst z hv).1).mpr h
  · intro z
    constructor
    · intro hl
      have hv := rel.1.2 z hl
      exact ⟨hv, ((hst z hv).2).mp hl⟩
    · rintro ⟨hv, h⟩
      exact ((hst z hv).2).mpr h
  · intro z hl
    have rg := rel.1.1.range _ hl
    simp only [stamp, Bool.false_eq_true, ite_false] at rg
    omega
  · intro z hl
    have rg := rel.1.1.range _ hl
    simp only [stamp, ite_true] at rg
    omega
  · intro z hl
    rw [rel.2.2.2.2.2.1 z (fun m => absurd m hl)]
    exact hId z
  · intro z hl
    rw [rel.2.2.2.2.2.2 z (fun m => absurd m hl)]
    exact (E.stamps z (np z)).2

/-- old window predicate and the new one -/
@[expose] def WinO {W : Type u} (c : Cfg W) (a b : W → Nat) (chi : Nat) (z : W) : Prop :=
  (c.c0 ≤ a z ∧ a z ≤ chi) ∨ (c.c0 ≤ b z ∧ b z ≤ chi)

def WinN {W : Type u} (c : Cfg W) (f : PState W) (z : W) : Prop :=
  (c.c0 ≤ f.s.pre z ∧ f.s.pre z ≤ f.s.chi) ∨ (c.c0 ≤ f.s.post z ∧ f.s.post z ≤ f.s.chi)

/-- the per-vertex `FrameworkFacts` other than `inside`, for the final state of the run -/
structure FwGen {W : Type u} (c : Cfg W) (a b : W → Nat) (f : PState W) : Prop where
  outside_pre : ∀ z, ¬ WinO c a b f.s.chi z → f.s.pre z = a z
  outside_post : ∀ z, ¬ WinO c a b f.s.chi z → f.s.post z = b z
  same_window : ∀ z, WinN c f z ↔ WinO c a b f.s.chi z
  early_pre : ∀ z, a z < c.c0 → f.s.pre z = a z
  old_outside : ∀ u v, v ∈ c.gsucc u → ¬ WinO c a b f.s.chi u → ¬ b u < a v
  late_target : ∀ u v, v ∈ c.gsucc u → f.s.chi < f.s.pre v → ¬ f.s.post u < f.s.pre v

theorem fw_gen {W : Type u} [DecidableEq W] (c : Cfg W) (a b : W → Nat) (par0 : W → Option W)
    (x y r : W) (C : Ctx c a b par0 x y r) (f : PState W) (F : FinalFacts c a b y f) :
    FwGen c a b f := by
  have O := C.old
  have hxb := O.ab x
  have hyb := O.ab y
  have c0e := O.c0eq
  have xwin : WinO c a b f.s.chi x := Or.inr ⟨by omega, by have := F.c0chi; omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    apply F.pre_fr
    intro hl
    obtain ⟨hv, h1⟩ := (F.pre_iff z).mp hl
    exact hz (Or.inl ⟨h1, (F.win z hv).1⟩)
  · intro z hz
    apply F.post_fr
    intro hl
    obtain ⟨hv, h1⟩ := (F.post_iff z).mp hl
    exact hz (Or.inr ⟨(F.win z hv).2, h1⟩)
  · intro z
    constructor
    · rintro (h | h)
      · by_cases hl : (z, false) ∈ f.s.log
        · obtain ⟨hv, h1⟩ := (F.pre_iff z).mp hl
          exact Or.inl ⟨h1, (F.win z hv).1⟩
        · rw [F.pre_fr z hl] at h; exact Or.inl h
      · by_cases hl : (z, true) ∈ f.s.log
        · obtain ⟨hv, h1⟩ := (F.post_iff z).mp hl
          exact Or.inr ⟨(F.win z hv).2, h1⟩
        · rw [F.post_fr z hl] at h; exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (F.pre_rng z ((F.pre_iff z).mpr ⟨F.cov1 z h.1 h.2, h.1⟩))
      · exact Or.inr (F.post_rng z ((F.post_iff z).mpr ⟨F.cov2 z h.1 h.2, h.2⟩))
  · intro z hz
    apply F.pre_fr
    intro hl
    have := ((F.pre_iff z).mp hl).2
    omega
  · intro u v hv hu
    rcases C.nofwd u v hv with ⟨e1, e2⟩ | h
    · subst e1; exact absurd xwin hu
    · exact h
  · intro u v hv hlt
    have vf : (v, false) ∉ f.s.log := fun m => by have := (F.pre_rng v m).2; omega
    rw [F.pre_fr v vf] at hlt ⊢
    rcases C.nofwd u v hv with ⟨e1, e2⟩ | h
    · have h1 := F.chiy; rw [← e2] at h1 hyb; omega
    · intro hp
      by_cases ul : (u, true) ∈ f.s.log
      · have := ((F.post_iff u).mp ul).2; exact h (by omega)
      · rw [F.post_fr u ul] at hp; exact h hp

variable {V : Type u}

theorem opt_run_framework (K : Configuration V) (vl : List V) (hvl : ∀ v, v ∈ vl) (x y : V)
    (r : Option V) (ax : Reach (parentEdge K.jungle.parent) r (some x))
    (ay : Reach (parentEdge K.jungle.parent) r (some y))
    (fwd : K.jungle.post (some x) < K.jungle.pre (some y)) :
    let E := fun u v => K.edge u v ∨ (u = x ∧ v = y)
    let c := optCfg vl E K.jungle x y
    let p0 := optInit K.jungle x y
    let f := visit c (cnt c p0) none p0
    ∃ T : StructuredTree V, T.pre = f.s.pre ∧ T.post = f.s.post ∧
      (∀ v, f.par (some v) = some (T.parent v)) ∧
      ((∀ u v, E u v → K.jungle.inWindow c.c0 f.s.chi u → K.jungle.inWindow c.c0 f.s.chi v →
          ¬ T.toJungle.ForwardCross u v) →
        FrameworkFacts E K.jungle T.toJungle c.c0 f.s.chi) := by
  intro E c p0 f
  obtain ⟨T, h1, h2, h3⟩ := opt_run_structured K vl hvl x y r ax ay fwd
  have C := optCtx K vl hvl x y r ax ay fwd
  have ancx := optAncx K.jungle x y fwd
  have hanc : Anc0 p0.par c.root (some y) := by
    have vx := K.jungle.interval_valid (some x)
    have sp := (K.jungle.ancestry_intervals none (some x)).mp (K.jungle.spans x)
    have h0 : Anc0 p0.par none (some x) := by
      apply ancx
      · refine Nat.lt_of_le_of_ne sp.1 (fun e => ?_)
        have := K.jungle.pre_injective _ _ e
        cases this
      · refine Nat.lt_of_le_of_ne sp.2 (fun e => ?_)
        have := K.jungle.post_injective _ _ e.symm
        cases this
    exact Anc0.step h0 (by simp [p0, optInit])
  have hrne : c.root ≠ some y := by simp [c, optCfg]
  have hPr : Pr K.jungle.post p0.par (some y) p0 := ⟨rfl, by simp [p0, optInit], rfl, rfl⟩
  have htot : ∀ v, v ≠ c.root → ∃ w, p0.par v = some w := by
    intro v hv
    cases v with
    | none => exact absurd rfl hv
    | some v' =>
      by_cases e : v' = y
      · exact ⟨some x, by simp [p0, optInit, e]⟩
      · exact ⟨K.jungle.parent v', by simp [p0, optInit, e]⟩
  have hPV : PV p0.par (some y) c.root p0 := fun z hz _ => absurd hz (by simp [p0, optInit])
  have hAV : AncVis p0.par c.root p0 := by
    intro w h hne
    cases h with
    | refl => exact absurd rfl hne
    | step _ hb =>
      have hr : c.root = none := rfl
      rw [hr] at hb
      simp [p0, optInit] at hb
  have hrp : p0.par c.root = none := rfl
  have hrootlow : ∀ v, v ≠ c.root → K.jungle.pre c.root < K.jungle.pre v := by
    intro v hv
    cases v with
    | none => exact absurd rfl hv
    | some v' =>
      have sp := (K.jungle.ancestry_intervals none (some v')).mp (K.jungle.spans v')
      exact Nat.lt_of_le_of_ne sp.1 (fun e => by
        have := K.jungle.pre_injective _ _ e
        cases this)
  have H : RunHyps c K.jungle.pre K.jungle.post p0.par (some x) (some y) r p0 :=
    ⟨C, ancx, hanc, hrne, optEnv K vl hvl x y, hPr, rfl, hPV, hAV, rfl, htot, hrp, hrootlow,
      fun z => rfl⟩
  have F := run_final_facts c K.jungle.pre K.jungle.post p0.par (some x) (some y) r p0 H
    (cnt c p0) (Nat.le_refl _)
  have G := fw_gen c K.jungle.pre K.jungle.post p0.par (some x) (some y) r C f F
  have hg : ∀ u v, E u v → some v ∈ c.gsucc (some u) := by
    intro u v h
    simp [c, optCfg, h, hvl]
  refine ⟨T, h1, h2, h3, fun hin => ?_⟩
  have e1 : ∀ z, T.toJungle.pre z = f.s.pre z := fun z => by rw [← h1]; rfl
  have e2 : ∀ z, T.toJungle.post z = f.s.post z := fun z => by rw [← h2]; rfl
  have fc : ∀ u v, T.toJungle.ForwardCross u v ↔ f.s.post (some u) < f.s.pre (some v) := by
    intro u v
    show T.toJungle.post (some u) < T.toJungle.pre (some v) ↔ _
    rw [e1, e2]
  have hg2 : ∀ u v, E u v → some v ∈ c.gsucc (some u) := hg
  exact
    { outside_pre := fun v hv => by rw [e1]; exact G.outside_pre (some v) hv
      outside_post := fun v hv => by rw [e2]; exact G.outside_post (some v) hv
      same_window := fun v => by
        show ((c.c0 ≤ T.toJungle.pre (some v) ∧ T.toJungle.pre (some v) ≤ f.s.chi) ∨
          (c.c0 ≤ T.toJungle.post (some v) ∧ T.toJungle.post (some v) ≤ f.s.chi)) ↔ _
        rw [e1, e2]; exact G.same_window (some v)
      early_pre := fun v hv => by rw [e1]; exact G.early_pre (some v) hv
      inside := hin
      old_outside := fun u v e hu => G.old_outside (some u) (some v) (hg2 u v e) hu
      late_target := fun u v e _ hl h => G.late_target (some u) (some v) (hg2 u v e)
        (by rw [← e1]; exact hl) ((fc u v).mp h) }

end LNF.Reducible.DfsIns
