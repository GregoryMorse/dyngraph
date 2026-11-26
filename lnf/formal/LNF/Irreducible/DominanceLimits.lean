module

/-! The acyclic idom-change witness of the dominator section (`irred:inline:dominance_limits`).

On `r → a → v`, `r → b`, inserting `(b, v)` moves `idom(v)` from `a` to `r` although no
cycle (hence no loop) exists before or after. -/


public section
set_option autoImplicit false

namespace LNF.Irreducible

/-- Vertices `r = 0`, `a = 1`, `v = 2`, `b = 3`. -/
@[expose] def domE₀ (x y : Nat) : Prop := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 0 ∧ y = 3)

/-- After inserting `(b, v)`. -/
@[expose] def domE₁ (x y : Nat) : Prop := domE₀ x y ∨ (x = 3 ∧ y = 2)

/-- `y` is reachable from the root `0` without passing through `d`. -/
inductive AvoidReach (E : Nat → Nat → Prop) (d : Nat) : Nat → Prop
  | root : d ≠ 0 → AvoidReach E d 0
  | step {x y : Nat} : AvoidReach E d x → E x y → y ≠ d → AvoidReach E d y

/-- `d` dominates `y`: every path from the root to `y` passes through `d`. -/
@[expose] def Dominates (E : Nat → Nat → Prop) (d y : Nat) : Prop := ¬ AvoidReach E d y

/-- Edges climb the rank, so there is no cycle. -/
@[expose] def domRank : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 3 => 1
  | _ => 2

theorem domE₁_rank {x y : Nat} (h : domE₁ x y) : domRank x < domRank y := by
  rcases h with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) <;> decide

inductive DomPath (E : Nat → Nat → Prop) : Nat → Nat → Prop
  | one {x y : Nat} : E x y → DomPath E x y
  | cons {x y z : Nat} : E x y → DomPath E y z → DomPath E x z

theorem domPath_rank {x y : Nat} (p : DomPath domE₁ x y) : domRank x < domRank y := by
  induction p with
  | one e => exact domE₁_rank e
  | cons e _ ih => exact Nat.lt_trans (domE₁_rank e) ih

/-- Neither graph has a cycle (the post-state contains the pre-state). -/
theorem dom_acyclic (x : Nat) : ¬ DomPath domE₁ x x := fun p => by
  have := domPath_rank p; omega

theorem avoid_ne {E : Nat → Nat → Prop} {d y : Nat} (h : AvoidReach E d y) : y ≠ d := by
  cases h with
  | root h => exact fun e => h e.symm
  | step _ _ ne => exact ne

/-- Before the insertion `a` dominates `v`. -/
theorem dom_before : Dominates domE₀ 1 2 := by
  intro h
  generalize e : 2 = y at h
  cases h with
  | root _ => omega
  | step hx ex _ =>
    subst e
    rcases ex with ⟨rfl, h2⟩ | ⟨rfl, _⟩ | ⟨rfl, h2⟩
    · omega
    · exact avoid_ne hx rfl
    · omega

/-- After the insertion `a` no longer dominates `v`: the path `r, b, v` avoids it. -/
theorem dom_after_not : ¬ Dominates domE₁ 1 2 := by
  have e03 : domE₁ 0 3 := Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have e32 : domE₁ 3 2 := Or.inr ⟨rfl, rfl⟩
  intro h
  exact h (AvoidReach.step (AvoidReach.step (AvoidReach.root (by decide)) e03 (by decide)) e32
    (by decide))

/-- The root dominates every vertex, so `idom(v) = r` after the insertion; before it was `a`. -/
theorem dom_root (E : Nat → Nat → Prop) (y : Nat) : Dominates E 0 y := by
  intro h
  induction h with
  | root h => exact h rfl
  | step _ _ ne ih => exact ih

end LNF.Irreducible
