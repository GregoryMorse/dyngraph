module

public import LNF.Reducible.DfsDeletionOld

public section

/-! Density of the old numbering: every value between the root's stamps is the `pre` or the `post`
    of some vertex.  Consequence: the values of the deleted block `[a y, b y]` are exactly the
    events of the descendants of `y`. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

@[expose] def Dense (c : Cfg W) (a b : W → Nat) : Prop :=
  ∀ n, a c.root ≤ n → n ≤ b c.root → ∃ v, a v = n ∨ b v = n

theorem block_events (c : Cfg W) (T : TreeS W) (a b : W → Nat) (O : OldD c T a b)
    (y : W) (n : Nat) (h1 : a y ≤ n) (h2 : n ≤ b y) (hd : Dense c a b) :
    ∃ v, Desc a b y v ∧ (a v = n ∨ b v = n) := by
  have hr := O.rootAll y
  have hr2 := O.rootAll y
  obtain ⟨v, hv⟩ := hd n (by omega) (by omega)
  refine ⟨v, ?_, hv⟩
  have hab := O.ab v
  have hab' := O.ab y
  rcases O.lam y v with h | h | h | h
  · exact h
  · -- v contains y: then n must be an end point of y
    rcases hv with hv | hv
    · have : a v = a y := by omega
      have := O.ainj v y this
      subst this
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · have : b v = b y := by omega
      have := O.binj v y this
      subst this
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · rcases hv with hv | hv <;> omega
  · rcases hv with hv | hv <;> omega

end LNF.Reducible.DfsDel
