module

public import LNF.Reducible.DfsInsertionSetup
import LNF.Reducible.DfsInsertionDescent
public import LNF.Reducible.DfsInsertionRunS
import LNF.Reducible.DfsInsertionRunP
import LNF.Reducible.DfsInsertionPar

public section

/-! The old jungle yields the geometric facts (`OldFacts`) of the insertion proofs. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

open ReducibleFlow.Formal LNF
open Classical

universe u
variable {V : Type u}

theorem jungle_sib (J : Jungle V) (v w : V) (hne : v ≠ w) (h : J.parent v = J.parent w) :
    J.post (some v) < J.pre (some w) ∨ J.post (some w) < J.pre (some v) := by
  have inside : ∀ v w : V, v ≠ w → J.parent v = J.parent w → J.pre (some v) ≤ J.pre (some w) →
      J.post (some w) ≤ J.post (some v) → False := by
    intro v w hne h h1 h2
    have walk := (J.ancestry_intervals (some v) (some w)).mpr ⟨h1, h2⟩
    cases walk with
    | refl => exact absurd rfl hne
    | tail wk edge =>
      obtain ⟨w', e, par⟩ := edge
      have ew : w' = w := (Option.some.inj e).symm
      subst ew
      rw [← h] at par
      subst par
      have := (J.ancestry_intervals (some v) (J.parent v)).mp wk
      have := J.parent_strict v
      omega
  have lam := J.interval_laminar (some v) (some w)
  have iv := J.interval_valid (some v)
  have iw := J.interval_valid (some w)
  rcases lam with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1 | h1
  · exact (inside v w hne h h1 h2).elim
  · exact (inside w v hne.symm h.symm h1 h2).elim
  · exact Or.inl h1
  · exact Or.inr h1

theorem optOld (J : Jungle V) (x y : V) (r : Option V)
    (ax : Reach (parentEdge J.parent) r (some x)) (ay : Reach (parentEdge J.parent) r (some y))
    (fwd : J.post (some x) < J.pre (some y)) :
    OldFacts J.pre J.post (optInit J x y).par (J.post (some x)) (some x) (some y) r := by
  have hx := (J.ancestry_intervals _ _).mp ax
  have hy := (J.ancestry_intervals _ _).mp ay
  have vx := J.interval_valid (some x)
  have vy := J.interval_valid (some y)
  have rne : r ≠ some x := fun e => by
    rw [e] at ay
    have := (J.ancestry_intervals _ _).mp ay
    omega
  have rne2 : r ≠ some y := fun e => by
    rw [e] at ax
    have := (J.ancestry_intervals _ _).mp ax
    omega
  refine ⟨J.interval_valid, J.pre_injective, J.post_injective, J.events_distinct,
    fun u v => J.interval_laminar u v, ?_, ?_, rfl, fwd, ?_, ?_⟩
  · intro v w m hvy
    cases v with
    | none => simp [optInit] at m
    | some v' =>
      have hne : v' ≠ y := fun e => hvy (by rw [e])
      simp only [optInit, hne, ite_false, Option.some.injEq] at m
      subst m
      have lt := J.parent_strict v'
      have ins := (J.ancestry_intervals (J.parent v') (some v')).mp
        (Reach.tail Reach.refl ⟨v', rfl, rfl⟩)
      refine ⟨lt, Nat.lt_of_le_of_ne ins.2 (fun e => ?_)⟩
      have := J.post_injective _ _ e
      rw [this] at lt
      exact absurd lt (Nat.lt_irrefl _)
  · intro v w s hv hw hne
    cases v with
    | none => simp [optInit] at hv
    | some v' =>
      cases w with
      | none => simp [optInit] at hw
      | some w' =>
        have hne' : v' ≠ w' := fun e => hne (by rw [e])
        by_cases e1 : v' = y <;> by_cases e2 : w' = y
        · exact absurd (e1.trans e2.symm) hne'
        · simp only [optInit, e1, e2, ite_true, ite_false, Option.some.injEq] at hv hw
          subst hv
          have ins := (J.ancestry_intervals (some x) (some w')).mp
            (Reach.tail Reach.refl ⟨w', rfl, hw⟩)
          have lt := J.parent_strict w'
          rw [hw] at lt
          have ne : J.post (some w') ≠ J.post (some x) := fun e => by
            have := J.post_injective _ _ e
            rw [this] at lt; exact absurd lt (Nat.lt_irrefl _)
          right
          rw [e1]
          omega
        · simp only [optInit, e1, e2, ite_true, ite_false, Option.some.injEq] at hv hw
          subst hw
          have ins := (J.ancestry_intervals (some x) (some v')).mp
            (Reach.tail Reach.refl ⟨v', rfl, hv⟩)
          have lt := J.parent_strict v'
          rw [hv] at lt
          have ne : J.post (some v') ≠ J.post (some x) := fun e => by
            have := J.post_injective _ _ e
            rw [this] at lt; exact absurd lt (Nat.lt_irrefl _)
          left
          rw [e2]
          omega
        · simp only [optInit, e1, e2, ite_false, Option.some.injEq] at hv hw
          exact jungle_sib J v' w' hne' (hv.trans hw.symm)
  · exact ⟨Nat.lt_of_le_of_ne hx.1 (fun e => rne (J.pre_injective _ _ e)),
      Nat.lt_of_le_of_ne hx.2 (fun e => rne (J.post_injective _ _ e.symm))⟩
  · exact ⟨Nat.lt_of_le_of_ne (by omega) (fun e => by
        have := J.pre_injective _ _ e
        rw [this] at ay
        exact rne2 this),
      Nat.lt_of_le_of_ne hy.2 (fun e => rne2 (J.post_injective _ _ e.symm))⟩

theorem optAncx (J : Jungle V) (x y : V) (fwd : J.post (some x) < J.pre (some y)) :
    ∀ w : Option V, J.pre w < J.pre (some x) → J.post (some x) < J.post w →
      Anc0 (optInit J x y).par w (some x) := by
  have vx := J.interval_valid (some x)
  have key : ∀ (w t : Option V), Reach (parentEdge J.parent) w t → J.pre t ≤ J.pre (some x) →
      J.post (some x) ≤ J.post t → Anc0 (optInit J x y).par w t := by
    intro w t walk
    induction walk with
    | refl => intro _ _; exact Anc0.refl _
    | @tail m t' _ edge ih =>
      intro h1 h2
      obtain ⟨v, rfl, par⟩ := edge
      have ins := (J.ancestry_intervals m (some v)).mp (Reach.tail Reach.refl ⟨v, rfl, par⟩)
      have hvy : v ≠ y := by
        intro e
        rw [e] at h1
        have := J.interval_valid (some y)
        omega
      refine Anc0.step (ih (by omega) (by omega)) ?_
      simp only [optInit, hvy, ite_false, par]
  intro w h1 h2
  have : Reach (parentEdge J.parent) w (some x) :=
    (J.ancestry_intervals _ _).mpr ⟨Nat.le_of_lt h1, Nat.le_of_lt h2⟩
  exact key w (some x) this (Nat.le_refl _) (Nat.le_refl _)

theorem optCtx (K : Configuration V) (vl : List V) (hvl : ∀ v, v ∈ vl) (x y : V)
    (r : Option V)
    (ax : Reach (parentEdge K.jungle.parent) r (some x))
    (ay : Reach (parentEdge K.jungle.parent) r (some y))
    (fwd : K.jungle.post (some x) < K.jungle.pre (some y)) :
    Ctx (optCfg vl (fun u v => K.edge u v ∨ (u = x ∧ v = y)) K.jungle x y)
      K.jungle.pre K.jungle.post (optInit K.jungle x y).par (some x) (some y) r := by
  have J := K.jungle
  refine ⟨optOld K.jungle x y r ax ay fwd, rfl, ?_,
    optCfg_hroot vl hvl _ K.jungle x y, ?_, by simp [optInit],
    optInit_te vl hvl _ K.jungle x y (fun a b h => Or.inl (K.real_tree_edges a b h))
      (Or.inr ⟨rfl, rfl⟩)⟩
  · intro v
    cases v with
    | none => simp [optCfg]
    | some w => simp [optCfg, hvl]
  · intro u v m
    cases u with
    | none =>
      right
      have vv := K.jungle.interval_valid v
      cases v with
      | none => have := K.jungle.interval_valid none; omega
      | some v' =>
        have sp := (K.jungle.ancestry_intervals none (some v')).mp (K.jungle.spans v')
        have := K.jungle.interval_valid (some v')
        omega
    | some w =>
      simp only [optCfg, List.mem_map, List.mem_filter, decide_eq_true_eq] at m
      obtain ⟨v', ⟨_, hE⟩, rfl⟩ := m
      rcases hE with hE | ⟨rfl, rfl⟩
      · right
        have dv := K.dfs_valid (some w) (some v') (Or.inl ⟨w, v', rfl, rfl, hE⟩)
        have i1 := K.jungle.interval_valid (some w)
        have i2 := K.jungle.interval_valid (some v')
        intro lt
        rcases dv with d | d | d
        · have := (K.jungle.ancestry_intervals _ _).mp d; omega
        · have := (K.jungle.ancestry_intervals _ _).mp d; omega
        · omega
      · exact Or.inl ⟨rfl, rfl⟩

theorem optEnv (K : Configuration V) (vl : List V) (hvl : ∀ v, v ∈ vl) (x y : V) :
    Env (optCfg vl (fun u v => K.edge u v ∨ (u = x ∧ v = y)) K.jungle x y)
      K.jungle.pre K.jungle.post (optInit K.jungle x y).par (optInit K.jungle x y) :=
  ⟨optInit_good K.jungle x y, fun v _ => ⟨rfl, rfl⟩, Nat.le_refl _,
    fun v w m _ => Or.inr m,
    optInit_te vl hvl _ K.jungle x y (fun a b h => Or.inl (K.real_tree_edges a b h))
      (Or.inr ⟨rfl, rfl⟩),
    fun v w m _ _ _ => m⟩

/-- The run of the insertion model from the caller's initial state: the final `pre`/`post`
    are injective, pairwise distinct, and every interval is valid. -/
theorem opt_run_numbering (K : Configuration V) (vl : List V) (hvl : ∀ v, v ∈ vl) (x y : V)
    (r : Option V) (ax : Reach (parentEdge K.jungle.parent) r (some x))
    (ay : Reach (parentEdge K.jungle.parent) r (some y))
    (fwd : K.jungle.post (some x) < K.jungle.pre (some y)) :
    let c := optCfg vl (fun u v => K.edge u v ∨ (u = x ∧ v = y)) K.jungle x y
    let p0 := optInit K.jungle x y
    let f := visit c (cnt c p0) none p0
    (∀ u v, f.s.pre u = f.s.pre v → u = v) ∧ (∀ u v, f.s.post u = f.s.post v → u = v) ∧
    (∀ u v, f.s.pre u ≠ f.s.post v) ∧ (∀ z, f.s.pre z < f.s.post z) := by
  intro c p0 f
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
  have E := optEnv K vl hvl x y
  have hPr : Pr K.jungle.post p0.par (some y) p0 := ⟨rfl, by simp [p0, optInit], rfl, rfl⟩
  have htot : ∀ v, v ≠ c.root → ∃ w, p0.par v = some w := by
    intro v hv
    cases v with
    | none => exact absurd rfl hv
    | some v' =>
      by_cases e : v' = y
      · exact ⟨some x, by simp [p0, optInit, e]⟩
      · exact ⟨K.jungle.parent v', by simp [p0, optInit, e]⟩
  have hv0 : p0.s.vis = [] := rfl
  have hPV : PV p0.par (some y) c.root p0 := fun z hz _ => absurd hz (by simp [p0, optInit])
  have hAV : AncVis p0.par c.root p0 := by
    intro w h hne
    cases h with
    | refl => exact absurd rfl hne
    | step _ hb =>
      have hr : c.root = none := rfl
      rw [hr] at hb
      simp [p0, optInit] at hb
  have hlog : p0.s.log = [] := rfl
  have hc : cnt c p0 ≤ cnt c p0 := Nat.le_refl _
  have hrne : c.root ≠ some y := by simp [c, optCfg]
  have rn := run_numbering c K.jungle.pre K.jungle.post p0.par (some x) (some y) r C ancx
    (cnt c p0) p0 hanc hrne E hPr hv0 hPV hAV hlog hc htot
  exact ⟨rn.1, rn.2.1, rn.2.2, run_interval c K.jungle.pre K.jungle.post p0.par (some x) (some y) r
    C ancx (cnt c p0) p0 hanc hrne E hPr hv0 hPV hAV hlog hc htot⟩

/-- `parent_strict` for the concrete run: every real vertex has a parent in the final tree whose
    final `pre` is smaller. -/
theorem opt_run_parent_strict (K : Configuration V) (vl : List V) (hvl : ∀ v, v ∈ vl) (x y : V)
    (r : Option V) (ax : Reach (parentEdge K.jungle.parent) r (some x))
    (ay : Reach (parentEdge K.jungle.parent) r (some y))
    (fwd : K.jungle.post (some x) < K.jungle.pre (some y)) :
    let c := optCfg vl (fun u v => K.edge u v ∨ (u = x ∧ v = y)) K.jungle x y
    let p0 := optInit K.jungle x y
    let f := visit c (cnt c p0) none p0
    ∀ v : V, ∃ w : Option V, f.par (some v) = some w ∧ f.s.pre w < f.s.pre (some v) := by
  intro c p0 f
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
  have E := optEnv K vl hvl x y
  have hPr : Pr K.jungle.post p0.par (some y) p0 := ⟨rfl, by simp [p0, optInit], rfl, rfl⟩
  have htot : ∀ v, v ≠ c.root → ∃ w, p0.par v = some w := by
    intro v hv
    cases v with
    | none => exact absurd rfl hv
    | some v' =>
      by_cases e : v' = y
      · exact ⟨some x, by simp [p0, optInit, e]⟩
      · exact ⟨K.jungle.parent v', by simp [p0, optInit, e]⟩
  have hv0 : p0.s.vis = [] := rfl
  have hPV : PV p0.par (some y) c.root p0 := fun z hz _ => absurd hz (by simp [p0, optInit])
  have hAV : AncVis p0.par c.root p0 := by
    intro w h hne
    cases h with
    | refl => exact absurd rfl hne
    | step _ hb =>
      have hr : c.root = none := rfl
      rw [hr] at hb
      simp [p0, optInit] at hb
  have hlog : p0.s.log = [] := rfl
  have hc : cnt c p0 ≤ cnt c p0 := Nat.le_refl _
  have hrne : c.root ≠ some y := by simp [c, optCfg]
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
  have hId : ∀ z, p0.s.pre z = K.jungle.pre z := fun z => rfl
  have ps := run_parent_strict c K.jungle.pre K.jungle.post p0.par (some x) (some y) r C ancx
    (cnt c p0) p0 hanc hrne E hPr hv0 hPV hAV hlog hc htot hrp hrootlow hId
  have tot := visit_ptot c (cnt c p0) c.root p0 htot
  intro v
  obtain ⟨w, hw⟩ := tot (some v) (by intro h; have hr : c.root = none := rfl; rw [hr] at h; cases h)
  exact ⟨w, hw, ps (some v) w hw⟩

end LNF.Reducible.DfsIns
