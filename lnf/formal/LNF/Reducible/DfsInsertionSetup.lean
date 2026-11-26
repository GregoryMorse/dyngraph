module

public import LNF.Reducible.DfsInsertionSemantics
public import Graph
public import LNF.Jungle

public section

/-! Caller setup for `do_inc_add_edge_dfs`: vertices are `Option V` with `none` the virtual
    root, the initial state is read off the old jungle, `y` is re-hung under `x`, and the
    window is `[post x, post y]`.  Proves the preconditions of the visit theorems
    (`Good`, `TE`, root overlap, `c0 <= pre t`); it does not assume the output. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

open ReducibleFlow.Formal LNF
open Classical

universe u
variable {V : Type u}

/-- graph (new graph `E'`) as successor lists over `Option V`; the virtual root reaches all. -/
@[expose] noncomputable def optCfg (vl : List V) (E' : V → V → Prop) (J : Jungle V) (x y : V) :
    Cfg (Option V) where
  vs := none :: vl.map some
  gsucc := fun a => match a with
    | none => none :: vl.map some
    | some w => (vl.filter (fun v => decide (E' w v))).map some
  t := some y
  c0 := J.post (some x)
  root := none

/-- initial state: old stamps, `y` re-hung under `x`, `ts = c0`, `chi = post y`. -/
@[expose] noncomputable def optInit (J : Jungle V) (x y : V) : PState (Option V) where
  s := { pre := J.pre, post := J.post, vis := [], chi := J.post (some y),
         ts := J.post (some x), log := [], gs := [some y] }
  par := fun w => match w with
    | none => none
    | some v => if v = y then some (some x) else some (J.parent v)

theorem optInit_good (J : Jungle V) (x y : V) :
    Good (J.post (some x)) (optInit J x y) :=
  ⟨insInv_empty _ _ _ _ [some y], fun _ m => by simp [optInit] at m⟩

theorem optInit_te (vl : List V) (hvl : ∀ v, v ∈ vl) (E' : V → V → Prop) (J : Jungle V) (x y : V)
    (old : ∀ a b, J.realTreeEdge a b → E' a b) (new : E' x y) :
    TE (optCfg vl E' J x y) (optInit J x y) := by
  intro w a m
  cases w with
  | none => simp [optInit] at m
  | some v =>
    simp only [optInit] at m
    by_cases e : v = y
    · simp only [e, ite_true, Option.some.injEq] at m
      subst m; subst e
      simp [optCfg, new, hvl]
    · simp only [e, ite_false, Option.some.injEq] at m
      cases a with
      | none => simp [optCfg, hvl]
      | some a' =>
        have : J.parent v = some a' := m
        have h := old a' v this
        simp [optCfg, h, hvl]

/-- the root `r` (an old ancestor of both `x` and `y`) overlaps the window `[post x, post y]`. -/
theorem optInit_chk (J : Jungle V) (x y : V) (r : Option V)
    (ax : Reach (parentEdge J.parent) r (some x)) (ay : Reach (parentEdge J.parent) r (some y))
    (E : V → V → Prop) (vl : List V) :
    Chk (optCfg vl E J x y) (optInit J x y) r := by
  have hx := (J.ancestry_intervals _ _).mp ax
  have hy := (J.ancestry_intervals _ _).mp ay
  have vx := J.interval_valid (some x)
  have vy := J.interval_valid (some y)
  have vr := J.interval_valid r
  show J.pre r ≤ J.post (some y) ∧ J.post (some x) ≤ J.post r
  omega

/-- the early-return test of the caller makes `c0 <= pre t` (`post x < pre y`). -/
theorem optInit_t0 (J : Jungle V) (x y : V) (E : V → V → Prop) (vl : List V)
    (fwd : J.post (some x) < J.pre (some y)) :
    (optCfg vl E J x y).c0 ≤ (optInit J x y).s.pre (optCfg vl E J x y).t := by
  show J.post (some x) ≤ J.pre (some y)
  omega

theorem optCfg_hroot (vl : List V) (hvl : ∀ v, v ∈ vl) (E' : V → V → Prop) (J : Jungle V) (x y : V) :
    ∀ v, v ∈ (optCfg vl E' J x y).gsucc (optCfg vl E' J x y).root := by
  intro v
  cases v with
  | none => simp [optCfg]
  | some w => simp [optCfg, hvl]

end LNF.Reducible.DfsIns
