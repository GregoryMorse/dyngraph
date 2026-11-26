module

public import LNF.Reducible.DfsDeletionRevFrame
import LNF.Reducible.DfsDeletionStack

public section

/-! One induction scheme for every step-wise invariant: a predicate `P` preserved by the four atomic
    steps (`dEnter`, `dExit` of a visited vertex, `childPre`, `dCheck`) is preserved by `dloopF` and
    `dvisit`, together with the bookkeeping `B0` and growth `Rel`.  New invariants only need their
    step lemmas; the traversal induction is done here once. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

theorem dloopF_gen (c : Cfg W) (k0 : Nat) (P : DS W → Prop)
    (hP : ∀ (g : Bool) (a v : W) (s : DS W), B0 k0 s → P s → P (childPre c g a v s))
    (hC : ∀ (v : W) (s : DS W), B0 k0 s → P s → P (dCheck c v s))
    (rec : W → DS W → DS W)
    (hrec : ∀ v s, B0 k0 s → P s → B0 k0 (rec v s) ∧ P (rec v s) ∧ Rel s (rec v s))
    (a : W) (g : Bool) :
    ∀ (k i : Nat) (s : DS W), B0 k0 s → P s →
      B0 k0 (dloopF c rec a g k i s) ∧ P (dloopF c rec a g k i s) ∧ Rel s (dloopF c rec a g k i s) := by
  intro k
  induction k with
  | zero => intro i s hB hS; exact ⟨hB, hS, Rel.refl s⟩
  | succ k ih =>
    intro i s hB hS
    unfold dloopF
    cases hg : (frameKids c g a s)[i]? with
    | none => exact ⟨hB, hS, Rel.refl s⟩
    | some v =>
      by_cases hc : childOK s g v = true
      · simp only [hc, ite_true]
        obtain ⟨h1, r1⟩ := same_br k0 hB (childPre_same c g a v s)
        obtain ⟨h2, s2, r2⟩ := hrec v _ h1 (hP g a v s hB hS)
        obtain ⟨h3, r3⟩ := same_br k0 h2 (dCheck_same c v (rec v (childPre c g a v s)))
        obtain ⟨h4, s4, r4⟩ := ih (i + 1) _ h3 (hC v _ h2 s2)
        exact ⟨h4, s4, Rel.trans r1 (Rel.trans r2 (Rel.trans r3 r4))⟩
      · simp only [hc]
        exact ih (i + 1) _ hB hS

theorem dvisit_gen (c : Cfg W) (k0 : Nat) (P : DS W → Prop)
    (hE : ∀ (a : W) (s : DS W), B0 k0 s → P s → P (dEnter c a s).2)
    (hX : ∀ (a : W) (s : DS W), B0 k0 s → a ∈ s.vis → P s → P (dExit a s))
    (hP : ∀ (g : Bool) (a v : W) (s : DS W), B0 k0 s → P s → P (childPre c g a v s))
    (hC : ∀ (v : W) (s : DS W), B0 k0 s → P s → P (dCheck c v s)) :
    ∀ (n : Nat) (a : W) (s : DS W), B0 k0 s → P s →
      B0 k0 (dvisit c n a s) ∧ P (dvisit c n a s) ∧ Rel s (dvisit c n a s) := by
  intro n
  induction n with
  | zero => intro a s hB hS; exact ⟨hB, hS, Rel.refl s⟩
  | succ n ih =>
    intro a s hB hS
    unfold dvisit
    obtain ⟨h1, r1, hu⟩ := dEnter_br c k0 a s hB
    obtain ⟨h2, s2, r2⟩ := dloopF_gen c k0 P hP hC (dvisit c n) ih a (dEnter c a s).1 c.bud 0 _ h1
      (hE a s hB hS)
    have hu2 := r2.vis a hu
    obtain ⟨h3, r3⟩ := dExit_br c k0 a _ h2 hu2
    exact ⟨h3, hX a _ h2 hu2 s2, Rel.trans r1 (Rel.trans r2 r3)⟩

end LNF.Reducible.DfsDel
