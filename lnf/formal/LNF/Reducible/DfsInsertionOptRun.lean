module

public import LNF.Reducible.DfsInsertionOld
import LNF.Reducible.DfsInsertionRunSib
public import LNF.JungleStructured

public section

/-! The concrete insertion run yields a structured interval tree (all `StructuredTree` fields),
    hence a `Jungle`: this closes the numbering/nesting obligations of the recursive model. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

open ReducibleFlow.Formal LNF
open Classical

universe u
variable {V : Type u}

theorem opt_run_structured (K : Configuration V) (vl : List V) (hvl : ∀ v, v ∈ vl) (x y : V)
    (r : Option V) (ax : Reach (parentEdge K.jungle.parent) r (some x))
    (ay : Reach (parentEdge K.jungle.parent) r (some y))
    (fwd : K.jungle.post (some x) < K.jungle.pre (some y)) :
    let c := optCfg vl (fun u v => K.edge u v ∨ (u = x ∧ v = y)) K.jungle x y
    let p0 := optInit K.jungle x y
    let f := visit c (cnt c p0) none p0
    ∃ T : StructuredTree V, T.pre = f.s.pre ∧ T.post = f.s.post ∧
      ∀ v, f.par (some v) = some (T.parent v) := by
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
  have hrootb : ∀ v, v ≠ c.root → K.jungle.post v < K.jungle.post c.root := by
    intro v hv
    cases v with
    | none => exact absurd rfl hv
    | some v' =>
      have sp := (K.jungle.ancestry_intervals none (some v')).mp (K.jungle.spans v')
      exact Nat.lt_of_le_of_ne sp.2 (fun e => by
        have := K.jungle.post_injective _ _ e
        cases this)
  have hrb : K.jungle.post r ≤ K.jungle.post c.root := by
    cases r with
    | none => exact Nat.le_refl _
    | some r' =>
      exact ((K.jungle.ancestry_intervals none (some r')).mp (K.jungle.spans r')).2
  have hId : ∀ z, p0.s.pre z = K.jungle.pre z := fun z => rfl
  have hnum : (∀ u v, f.s.pre u = f.s.pre v → u = v) ∧ (∀ u v, f.s.post u = f.s.post v → u = v) ∧
      (∀ u v, f.s.pre u ≠ f.s.post v) ∧ (∀ z, f.s.pre z < f.s.post z) :=
    opt_run_numbering K vl hvl x y r ax ay fwd
  have hps : ∀ v : V, ∃ w : Option V, f.par (some v) = some w ∧ f.s.pre w < f.s.pre (some v) :=
    opt_run_parent_strict K vl hvl x y r ax ay fwd
  have hpost := run_post_inside c K.jungle.pre K.jungle.post p0.par (some x) (some y) r C ancx
    (cnt c p0) p0 hanc hrne E hPr hv0 hPV hAV hlog hc htot hrp hrootlow hId hrootb hrb
  have hsib := run_sibling c K.jungle.pre K.jungle.post p0.par (some x) (some y) r C ancx
    (cnt c p0) p0 hanc hrne E hPr hv0 hPV hAV hlog hc htot hrp hId
  have hpar : ∀ v : V, f.par (some v) = some ((f.par (some v)).getD none) := by
    intro v
    obtain ⟨w, hw, _⟩ := hps v
    rw [hw]; rfl
  refine ⟨{ parent := fun v => (f.par (some v)).getD none
            pre := f.s.pre
            post := f.s.post
            interval_valid := hnum.2.2.2
            pre_injective := hnum.1
            post_injective := hnum.2.1
            events_distinct := hnum.2.2.1
            parent_strict := ?_
            parent_inside := ?_
            root_inside := ?_
            sibling_disjoint := ?_ }, rfl, rfl, hpar⟩
  · intro v
    obtain ⟨w, hw, hlt⟩ := hps v
    show f.s.pre ((f.par (some v)).getD none) < f.s.pre (some v)
    rw [hw]; exact hlt
  · intro v
    obtain ⟨w, hw, hlt⟩ := hps v
    show f.s.pre ((f.par (some v)).getD none) ≤ f.s.pre (some v) ∧
      f.s.post (some v) ≤ f.s.post ((f.par (some v)).getD none)
    rw [hw]
    exact ⟨Nat.le_of_lt hlt, hpost.1 (some v) w hw⟩
  · intro v
    have := hpost.2 (some v) (by intro h; cases h)
    exact this
  · intro v w hne hp
    have hpv := hpar v
    have hpw := hpar w
    rw [← hp] at hpw
    exact hsib (some v) (some w) _ (fun h => hne (Option.some.inj h)) hpv hpw

end LNF.Reducible.DfsIns
