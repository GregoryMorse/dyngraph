module

import LNF.Reducible.DfsDeletionVP
public import LNF.Reducible.DfsDeletionSX

public section

/-! The multi-pass driver `delRun`: the tree invariant and the bookkeeping invariant (with the
    growth relation) are preserved across all passes. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

theorem delRun_inv (c : Cfg W) (N : Nat) :
    ∀ (k : Nat) (s : DS W), TInv c s → TInv c (delRun c N k s) := by
  intro k
  induction k with
  | zero => intro s h; exact h
  | succ k ih =>
    intro s h
    unfold delRun
    by_cases hv : s.vc = []
    · simp [hv]; exact h
    · simp only [hv, if_false]
      exact ih _ (dvisit_inv c N _ s h)

theorem delRun_br (c : Cfg W) (N k0 : Nat) :
    ∀ (k : Nat) (s : DS W), B0 k0 s → B0 k0 (delRun c N k s) ∧ Rel s (delRun c N k s) := by
  intro k
  induction k with
  | zero => intro s h; exact ⟨h, Rel.refl s⟩
  | succ k ih =>
    intro s h
    unfold delRun
    by_cases hv : s.vc = []
    · simp only [hv, if_true]; exact ⟨h, Rel.refl s⟩
    · simp only [hv, if_false]
      obtain ⟨h1, r1⟩ := dvisit_br c k0 N _ s h
      obtain ⟨h2, r2⟩ := ih _ h1
      exact ⟨h2, Rel.trans r1 r2⟩

theorem delRun_sx (c : Cfg W) (N k0 : Nat) :
    ∀ (k : Nat) (s : DS W), B0 k0 s → SX s →
      B0 k0 (delRun c N k s) ∧ SX (delRun c N k s) ∧ Rel s (delRun c N k s) := by
  intro k
  induction k with
  | zero => intro s h hs; exact ⟨h, hs, Rel.refl s⟩
  | succ k ih =>
    intro s h hs
    unfold delRun
    by_cases hv : s.vc = []
    · simp only [hv, if_true]; exact ⟨h, hs, Rel.refl s⟩
    · simp only [hv, if_false]
      obtain ⟨h1, s1, r1⟩ := dvisit_sx c k0 N _ s h hs
      obtain ⟨h2, s2, r2⟩ := ih _ h1 s1
      exact ⟨h2, s2, Rel.trans r1 r2⟩

end LNF.Reducible.DfsDel
