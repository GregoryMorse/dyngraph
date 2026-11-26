module

public import LNF.Irreducible.MixedClimb

public section

/-! Closure stability (`irred:lem:kappa`, relational parts (i), (ii) and (iv)).

`StopAt anc head M u` is the stop predicate `S(u)`: the header is `NONE` or an ancestor-or-self of
`head`.  `findLoopHead` returns a vertex satisfying it, and is unchanged by any update of the
header map that only touches vertices satisfying `S` before and after (the claim `H[v] ← head`
preserves `S`, as `isAncestor` is reflexive). -/

set_option autoImplicit false

namespace LNF.Irreducible

/-- `S(u)`: `u` is a stop point of the climb against `head`. -/
@[expose] def StopAt (anc : Nat → Nat → Bool) (head : Nat) (M : Nat → Option Nat) (u : Nat) : Prop :=
  ∀ p, M u = some p → anc p head = true

/-- A climb with enough fuel ends at a stop point (the header strictly decreases preorder). -/
theorem flh_stops (anc : Nat → Nat → Bool) (head : Nat) (M : Nat → Option Nat) (pre : Nat → Nat)
    (dec : ∀ u p, M u = some p → anc p head = false → pre p < pre u) :
    ∀ n x, pre x < n → StopAt anc head M (flh anc M head n x) := by
  intro n
  induction n with
  | zero => intro x hx; omega
  | succ n ih =>
    intro x hx
    cases hM : M x with
    | none => simp only [flh, hM]; intro p hp; rw [hM] at hp; cases hp
    | some p =>
      by_cases a : anc p head = true
      · simp only [flh, hM, a, ite_true]
        intro q hq
        rw [hM] at hq; cases hq; exact a
      · have a' : anc p head = false := by simpa using a
        simp only [flh, hM, a', Bool.false_eq_true, ite_false]
        exact ih p (by have := dec x p hM a'; omega)

/-- Lift stability: updates confined to stop points leave the climb unchanged. -/
theorem flh_congr (anc : Nat → Nat → Bool) (head : Nat) (M M' : Nat → Option Nat)
    (conf : ∀ u, M u ≠ M' u → StopAt anc head M u ∧ StopAt anc head M' u) :
    ∀ n x, flh anc M head n x = flh anc M' head n x := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    by_cases same : M x = M' x
    · simp only [flh, same]
      cases M' x with
      | none => rfl
      | some p =>
        by_cases a : anc p head = true
        · simp [a]
        · simp only [a, ite_false]
          exact ih p
    · obtain ⟨s1, s2⟩ := conf x same
      have stop : ∀ N : Nat → Option Nat, StopAt anc head N x → flh anc N head (n + 1) x = x := by
        intro N s
        simp only [flh]
        cases hN : N x with
        | none => rfl
        | some p => simp [s p hN]
      rw [stop M s1, stop M' s2]

/-- Pointwise map update. -/
def upd (M : Nat → Option Nat) (v : Nat) (val : Option Nat) : Nat → Option Nat :=
  fun u => if u = v then val else M u

/-- The claim `H[v] ← head` keeps every stop point a stop point. -/
theorem claim_conf (anc : Nat → Nat → Bool) (head : Nat) (refl : anc head head = true)
    (M : Nat → Option Nat) (v : Nat) (sv : StopAt anc head M v) :
    ∀ u, M u ≠ (upd M v (some head)) u →
      StopAt anc head M u ∧ StopAt anc head (upd M v (some head)) u := by
  intro u hu
  by_cases e : u = v
  · subst e
    refine ⟨sv, ?_⟩
    intro p hp
    simp [upd] at hp
    rw [← hp]; exact refl
  · simp [upd, e] at hu

end LNF.Irreducible
