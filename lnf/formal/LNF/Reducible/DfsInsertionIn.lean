module

public import LNF.Reducible.DfsInsertionXZ
public import LNF.Reducible.DfsInsertionFw

public section

/-! `inside` (Yang Lemma 10) for the concrete insertion run: the run-level exit-time cover
    (`XP` of the final state) gives the no-forward-cross property between windowed vertices,
    and `opt_run_framework`'s only premise is discharged. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

open ReducibleFlow.Formal LNF
open Classical

universe u

theorem run_xp {W : Type u} [DecidableEq W] (c : Cfg W) (a b : W → Nat) (par0 : W → Option W)
    (x y r : W) (p0 : PState W) (H : RunHyps c a b par0 x y r p0) (N : Nat) (hc : cnt c p0 ≤ N) :
    XP c a b par0 y (visit c N c.root p0) := by
  obtain ⟨C, ancx, hanc, hrne, E, hPr, hv0, hPV, hAV, hlog, htot, hrp, hrootlow, hId⟩ := H
  have hnv : c.root ∉ p0.s.vis := by rw [hv0]; simp
  exact (descentX c a b par0 x y r C ancx hrp htot N c.root p0 hanc hrne E hPr hPV hnv hAV hlog
    hId (fun z m => by rw [hv0] at m; simp at m) (Or.inl rfl) hc).1

theorem run_inside_gen {W : Type u} [DecidableEq W] (c : Cfg W) (a b : W → Nat)
    (par0 : W → Option W) (x y r : W) (C : Ctx c a b par0 x y r) (f : PState W)
    (F : FinalFacts c a b y f) (hxi : XI c a f) :
    ∀ u v, v ∈ c.gsucc u → WinO c a b f.s.chi u → ¬ f.s.post u < f.s.pre v := by
  have O := C.old
  intro u v hv hw hlt
  by_cases hu : (u, true) ∈ f.s.log
  · by_cases hav : c.c0 ≤ a v
    · have := (hxi u hu v hv hav).2
      omega
    · have hvf : (v, false) ∉ f.s.log := fun m => hav ((F.pre_iff v).mp m).2
      rw [F.pre_fr v hvf] at hlt
      have := (F.post_rng u hu).1
      omega
  · rw [F.post_fr u hu] at hlt
    have hchi : f.s.chi < b u := by
      rcases hw with h | h
      · have huv := F.cov1 u h.1 h.2
        refine Classical.byContradiction fun hn => hu ((F.post_iff u).mpr ⟨huv, by omega⟩)
      · exact absurd (F.cov2 u h.1 h.2) (fun huv => hu ((F.post_iff u).mpr ⟨huv, h.2⟩))
    by_cases hvl : (v, false) ∈ f.s.log
    · have := (F.pre_rng v hvl).2
      omega
    · rw [F.pre_fr v hvl] at hlt
      rcases C.nofwd u v hv with ⟨_, e2⟩ | h
      · subst e2
        have hay : c.c0 ≤ a v := by
          have := O.fwd; have := O.ab x; have := O.c0eq; omega
        have hyc : a v ≤ f.s.chi := by
          have := F.chiy; have := O.ab v; omega
        exact hvl ((F.pre_iff v).mpr ⟨F.cov1 v hay hyc, hay⟩)
      · exact h hlt

variable {V : Type u}

/-- the concrete insertion run yields a structured tree whose `FrameworkFacts` all hold: the
    `inside` premise of `opt_run_framework` is discharged by the exit-time cover -/
theorem opt_run_facts (K : Configuration V) (vl : List V) (hvl : ∀ v, v ∈ vl) (x y : V)
    (r : Option V) (ax : Reach (parentEdge K.jungle.parent) r (some x))
    (ay : Reach (parentEdge K.jungle.parent) r (some y))
    (fwd : K.jungle.post (some x) < K.jungle.pre (some y)) :
    let E := fun u v => K.edge u v ∨ (u = x ∧ v = y)
    let c := optCfg vl E K.jungle x y
    let p0 := optInit K.jungle x y
    let f := visit c (cnt c p0) none p0
    ∃ T : StructuredTree V, T.pre = f.s.pre ∧ T.post = f.s.post ∧
      (∀ v, f.par (some v) = some (T.parent v)) ∧
      FrameworkFacts E K.jungle T.toJungle c.c0 f.s.chi ∧
      (∀ a b, T.toJungle.realTreeEdge a b → E a b) := by
  intro E c p0 f
  obtain ⟨T, h1, h2, h3, hfw⟩ := opt_run_framework K vl hvl x y r ax ay fwd
  refine ⟨T, h1, h2, h3, ?_, ?_⟩
  case refine_2 =>
    intro a b hab
    have C0 := optCtx K vl hvl x y r ax ay fwd
    have Ef := visit_env c K.jungle.pre K.jungle.post p0.par C0.hroot (cnt c p0) none p0
      (optEnv K vl hvl x y) (by simp [p0, optInit])
    have hpb : f.par (some b) = some (some a) := by
      rw [h3 b]
      have : T.parent b = some a := hab
      rw [this]
    have hm := Ef.te (some b) (some a) hpb
    obtain ⟨b', hb', hbb⟩ := List.mem_map.mp hm
    have hbb' : b' = b := Option.some.inj hbb
    subst hbb'
    exact @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hb').2
  refine hfw ?_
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
  have X := run_xp c K.jungle.pre K.jungle.post p0.par (some x) (some y) r p0 H (cnt c p0)
    (Nat.le_refl _)
  have G := run_inside_gen c K.jungle.pre K.jungle.post p0.par (some x) (some y) r C f F X.xi
  intro u v hE hu hv hfc
  have hg : some v ∈ c.gsucc (some u) :=
    List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hvl v, @decide_eq_true (E u v) (Classical.propDecidable _) hE⟩, rfl⟩
  have e1 : ∀ z, T.toJungle.pre z = f.s.pre z := fun z => by rw [← h1]; rfl
  have e2 : ∀ z, T.toJungle.post z = f.s.post z := fun z => by rw [← h2]; rfl
  have hfc' : f.s.post (some u) < f.s.pre (some v) := by
    have : T.toJungle.post (some u) < T.toJungle.pre (some v) := hfc
    rwa [e1, e2] at this
  refine G (some u) (some v) hg ?_ hfc'
  exact hu

/-- the insertion run produces a `Configuration` of the graph with the new edge `x -> y` (no
    forward-cross edge), whose stamps are those of the run -/
theorem opt_run_config (K : Configuration V) (vl : List V) (hvl : ∀ v, v ∈ vl) (x y : V)
    (r : Option V) (ax : Reach (parentEdge K.jungle.parent) r (some x))
    (ay : Reach (parentEdge K.jungle.parent) r (some y))
    (fwd : K.jungle.post (some x) < K.jungle.pre (some y)) :
    let E := fun u v => K.edge u v ∨ (u = x ∧ v = y)
    let c := optCfg vl E K.jungle x y
    let p0 := optInit K.jungle x y
    let f := visit c (cnt c p0) none p0
    ∃ K' : Configuration V, K'.edge = E ∧ K'.jungle.pre = f.s.pre ∧ K'.jungle.post = f.s.post ∧
      (∀ v, f.par (some v) = some (K'.jungle.parent v)) ∧
      FrameworkFacts E K.jungle K'.jungle c.c0 f.s.chi := by
  intro E c p0 f
  obtain ⟨T, h1, h2, h3, hfw, htree⟩ := opt_run_facts K vl hvl x y r ax ay fwd
  exact ⟨Configuration.ofFramework hfw htree, rfl, h1, h2, h3, hfw⟩

end LNF.Reducible.DfsIns
