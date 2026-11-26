module

public import LNF.Irreducible.NJungle

public section

/-! The bridge from the shared, paper-neutral `Configuration` (`LNF.Jungle`,
used by the reducible development via `configurationOfInput`) to the
irreducible side's `NConf`. `Jungle` forces the virtual root's interval to
*contain* every real interval (`spans` + `ancestry_intervals` at `none`),
which forces `V` finite (`jungle_nat_empty`); `NJungle` instead only
requires the root's interval to lie *before* every real interval
(`root_left`), decoupling the root from real-vertex finiteness. The two
root conventions are incompatible on the real intervals' own numbers, so
the bridge cannot reuse `Jungle`'s `pre`/`post` for the root unchanged: it
keeps every real vertex's interval exactly as `Jungle` gives it (shifted
by `+2` so `0`/`1` are free), and assigns the root the fresh, disjoint,
strictly-earlier interval `[0, 1)`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u}

private def shiftedPre (J : LNF.Jungle V) : Option V → Nat
  | none => 0
  | some v => J.pre (some v) + 2

private def shiftedPost (J : LNF.Jungle V) : Option V → Nat
  | none => 1
  | some v => J.post (some v) + 2

private theorem shiftedPre_none (J : LNF.Jungle V) : shiftedPre J none = 0 := rfl
private theorem shiftedPre_some (J : LNF.Jungle V) (v : V) :
    shiftedPre J (some v) = J.pre (some v) + 2 := rfl
private theorem shiftedPost_none (J : LNF.Jungle V) : shiftedPost J none = 1 := rfl
private theorem shiftedPost_some (J : LNF.Jungle V) (v : V) :
    shiftedPost J (some v) = J.post (some v) + 2 := rfl

/-- Real vertices keep their `Jungle` interval unchanged (shifted by `+2`);
the root is given the fresh interval `[0, 1)`, strictly before every real
`pre`. -/
@[no_expose] def toNJungle (J : LNF.Jungle V) : NJungle V where
  parent := J.parent
  pre := shiftedPre J
  post := shiftedPost J
  interval_valid := by
    intro a
    cases a with
    | none => rw [shiftedPre_none, shiftedPost_none]; omega
    | some v =>
      rw [shiftedPre_some, shiftedPost_some]
      have := J.interval_valid (some v)
      omega
  pre_injective := by
    intro a b same
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some v => rw [shiftedPre_none, shiftedPre_some] at same; omega
    | some u =>
      cases b with
      | none => rw [shiftedPre_none, shiftedPre_some] at same; omega
      | some v =>
        rw [shiftedPre_some, shiftedPre_some] at same
        have eq : J.pre (some u) = J.pre (some v) := by omega
        have same' : (some u : Option V) = some v := J.pre_injective _ _ eq
        exact congrArg some (Option.some.inj same')
  post_injective := by
    intro a b same
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some v => rw [shiftedPost_none, shiftedPost_some] at same; omega
    | some u =>
      cases b with
      | none => rw [shiftedPost_none, shiftedPost_some] at same; omega
      | some v =>
        rw [shiftedPost_some, shiftedPost_some] at same
        have eq : J.post (some u) = J.post (some v) := by omega
        have same' : (some u : Option V) = some v := J.post_injective _ _ eq
        exact congrArg some (Option.some.inj same')
  interval_laminar := by
    intro a b
    cases a with
    | none =>
      cases b with
      | none => exact Or.inl ⟨by omega, by omega⟩
      | some v =>
        refine Or.inr (Or.inr (Or.inl ?_))
        rw [shiftedPost_none, shiftedPre_some]
        omega
    | some u =>
      cases b with
      | none =>
        refine Or.inr (Or.inr (Or.inr ?_))
        rw [shiftedPost_none, shiftedPre_some]
        omega
      | some v =>
        have laminar := J.interval_laminar (some u) (some v)
        rw [shiftedPre_some, shiftedPre_some, shiftedPost_some, shiftedPost_some]
        rcases laminar with h | h | h | h
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr (by omega)))
  events_distinct := by
    intro a b
    cases a with
    | none =>
      cases b with
      | none => rw [shiftedPre_none, shiftedPost_none]; omega
      | some v => rw [shiftedPre_none, shiftedPost_some]; omega
    | some u =>
      cases b with
      | none => rw [shiftedPre_some, shiftedPost_none]; omega
      | some v =>
        have distinct := J.events_distinct (some u) (some v)
        rw [shiftedPre_some, shiftedPost_some]
        omega
  parent_strict := by
    intro v
    show shiftedPre J (J.parent v) < shiftedPre J (some v)
    cases hp : J.parent v with
    | none =>
      rw [shiftedPre_none, shiftedPre_some]
      omega
    | some u =>
      have strict := J.parent_strict v
      rw [hp] at strict
      rw [shiftedPre_some, shiftedPre_some]
      omega
  root_left := by
    intro v
    show shiftedPost J none < shiftedPre J (some v)
    rw [shiftedPost_none, shiftedPre_some]
    omega
  ancestry_real := by
    intro a b
    have original := J.ancestry_intervals (some a) (some b)
    show Reach (parentEdge J.parent) (some a) (some b) ↔
      shiftedPre J (some a) ≤ shiftedPre J (some b) ∧ shiftedPost J (some b) ≤ shiftedPost J (some a)
    rw [shiftedPre_some, shiftedPre_some, shiftedPost_some, shiftedPost_some]
    rw [original]
    omega

theorem toNJungle_anc (J : LNF.Jungle V) (a b : V) :
    (toNJungle J).Anc a b ↔ J.Anc a b := Iff.rfl

/-- A `Configuration` (the shared `def:config` object) induces an `NConf`
with the same real edges and the same real ancestry, by `toNJungle`. -/
def toNConf (C : LNF.Configuration V) : NConf V where
  edge := C.edge
  jungle := toNJungle C.jungle
  real_tree_edges := by
    intro a b
    exact C.real_tree_edges a b
  dfs_valid := by
    intro a b reach
    rcases reach with ⟨x, y, rfl, rfl, edge⟩ | ⟨rfl, y, rfl, parent⟩
    · have original := C.dfs_valid (some x) (some y) (Or.inl ⟨x, y, rfl, rfl, edge⟩)
      rcases original with left | right | below
      · exact Or.inl left
      · exact Or.inr (Or.inl right)
      · refine Or.inr (Or.inr ?_)
        show shiftedPost C.jungle (some y) < shiftedPre C.jungle (some x)
        rw [shiftedPost_some, shiftedPre_some]
        omega
    · exact Or.inl (Reach.tail Reach.refl ⟨y, rfl, parent⟩)

/-- Real ancestry is literally preserved across the bridge. -/
theorem toNConf_anc (C : LNF.Configuration V) (a b : V) :
    (toNConf C).jungle.Anc a b ↔ C.jungle.Anc a b :=
  toNJungle_anc C.jungle a b

/-- `Jungle`'s spanning requirement is a derived fact of the bridged
`NJungle`, not a structural assumption of `NJungle` itself: every real
vertex stays reachable from the virtual root, since `parent` is
unchanged. -/
theorem toNJungle_spans (J : LNF.Jungle V) (v : V) :
    Reach (parentEdge (toNJungle J).parent) none (some v) :=
  J.spans v

end LNF.Irreducible
