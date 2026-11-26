module

import LNF.Reducible.DfsInsertionSemantics

public section

/-! Correctness layer for the pure insertion model: facts about the OLD jungle stamps
    (`a = pre`, `b = post`) that the closure/coverage arguments use, and the window geometry
    lemma deciding where a vertex overlapping the window `[c0, chi]` can sit.
    No output property is assumed. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u}

/-- BEFORE facts: old stamps `a`/`b` (laminar, injective), old parent nesting, the insertion
    window `c0 = b x < a y`, and the search root `r` strictly containing `x` and `y`. -/
structure OldFacts (a b : W → Nat) (par0 : W → Option W) (c0 : Nat) (x y r : W) : Prop where
  ab : ∀ w, a w < b w
  ainj : ∀ u v, a u = a v → u = v
  binj : ∀ u v, b u = b v → u = v
  abne : ∀ u v, a u ≠ b v
  lam : ∀ u v, (a u ≤ a v ∧ b v ≤ b u) ∨ (a v ≤ a u ∧ b u ≤ b v) ∨ b u < a v ∨ b v < a u
  nest : ∀ v w, par0 v = some w → v ≠ y → a w < a v ∧ b v < b w
  sib : ∀ v w s, par0 v = some s → par0 w = some s → v ≠ w → b v < a w ∨ b w < a v
  c0eq : c0 = b x
  fwd : b x < a y
  rx : a r < a x ∧ b x < b r
  ry : a r < a y ∧ b y < b r

/-- window geometry: an unvisited vertex overlapping `[c0, chi]` that is not a super-interval of
    the window lies strictly inside `r`, after `c0`. `hav`: visited-ness of chain vertices
    (those of `T(r)` containing `c0`). -/
theorem window_geom {a b : W → Nat} {par0 : W → Option W} {c0 : Nat} {x y r : W}
    (O : OldFacts a b par0 c0 x y r) (chi : Nat) (hchi : chi < b r)
    (v : W) (hav : a r ≤ a v → a v < c0 → c0 < b v → False) (hvx : v ≠ x)
    (ov1 : a v ≤ chi) (ov2 : c0 ≤ b v) (nsub : ¬ (a v ≤ c0 ∧ chi ≤ b v)) :
    c0 < a v ∧ a r < a v ∧ b v < b r := by
  have hc0 : c0 = b x := O.c0eq
  have hbvx : b v ≠ c0 := fun h => hvx (O.binj _ _ (h.trans hc0))
  have hax : a v ≠ c0 := fun h => O.abne _ _ (h.trans hc0)
  have rb := O.ab r
  have xb := O.ab x
  obtain ⟨rx1, rx2⟩ := O.rx
  have vb := O.ab v
  have hcv : c0 < b v := by omega
  have hlt : c0 < a v := by
    refine Classical.byContradiction fun nlt => ?_
    have hav' : a v < c0 := by omega
    by_cases rv : a r ≤ a v
    · exact hav rv hav' hcv
    · have hrv : a v < a r := by omega
      rcases O.lam v r with h | h | h | h
      · omega
      · omega
      · omega
      · omega
  have har : a r < a v := by omega
  refine ⟨hlt, har, ?_⟩
  rcases O.lam v r with h | h | h | h
  · omega
  · have : b v ≠ b r := by
      intro e
      have := O.binj _ _ e
      subst this
      exact hav (Nat.le_refl _) (by omega) hcv
    omega
  · omega
  · omega


/-- a graph successor `v` of a window vertex `u` (`b u <= chi`, no old forward-cross edge) that
    fails the pull test lies wholly before the window or properly contains `r`. -/
theorem skip_geom {a b : W → Nat} {par0 : W → Option W} {c0 : Nat} {x y r : W}
    (O : OldFacts a b par0 c0 x y r) (chi : Nat) (hc0chi : c0 < chi) (hchi : chi < b r)
    (u v : W) (hav : a r ≤ a v → a v < c0 → c0 < b v → False)
    (hbu : b u ≤ chi) (nofwd : ¬ b u < a v)
    (hskip : ¬ (a v ≤ chi ∧ c0 ≤ b v) ∨ (a v ≤ c0 ∧ chi ≤ b v)) :
    b v < c0 ∨ (a v < a r ∧ b r < b v) := by
  have hc0 : c0 = b x := O.c0eq
  have hav1 : a v ≤ chi := by omega
  obtain ⟨rx1, rx2⟩ := O.rx
  have rb := O.ab r
  have xb := O.ab x
  have vb := O.ab v
  rcases hskip with h | ⟨h1, h2⟩
  · left; omega
  · have hbvx : b v ≠ c0 := by omega
    have hax : a v ≠ c0 := fun h => O.abne _ _ (h.trans hc0)
    have hcv : c0 < b v := by omega
    have hav' : a v < c0 := by omega
    by_cases rv : a r ≤ a v
    · exact absurd (hav rv hav' hcv) id
    · right
      have hrv : a v < a r := by omega
      refine ⟨hrv, ?_⟩
      rcases O.lam v r with h | h | h | h
      · have : b v ≠ b r := fun e => by
          have := O.binj _ _ e
          subst this; omega
        omega
      · omega
      · omega
      · omega

end LNF.Reducible.DfsIns
