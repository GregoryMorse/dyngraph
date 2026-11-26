module

public import LNF.Irreducible.InsSetting

public section

/-! Non-vacuity witness for the insertion setting: on the star jungle over `Nat` (every vertex a
root) with vertices `{0, 1}`, inserting the cross edge `1 → 0` is a non-adopting insertion
(`InsSet`) whose source is not an ancestor of its target.  The hypotheses of the insertion theorems
are therefore satisfiable. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The star configuration with the single edge `1 → 0`. -/
def starPost' : NConf Nat where
  edge := fun a b => a = 1 ∧ b = 0
  jungle := njungle_star
  real_tree_edges := fun a b h => by cases h
  dfs_valid := fun a b h => by
    rcases h with ⟨x, y, rfl, rfl, ⟨rfl, rfl⟩⟩ | ⟨rfl, y, rfl, p⟩
    · exact Or.inr (Or.inr (by simp [njungle_star, starPost, starPre]))
    · exact Or.inl (Reach.tail Reach.refl ⟨y, rfl, p⟩)

theorem insSet_star : InsSet nconf_star starPost' [0, 1] [1, 0] 1 0 where
  jungle := rfl
  edge' := fun a b => by
    show (a = 1 ∧ b = 0) ↔ (False ∨ (a = 1 ∧ b = 0))
    simp
  edgeIn := fun a b h => by cases h
  xv := by simp
  yv := by simp
  parentIn := fun y p _ h => by simp [nconf_star, njungle_star] at h
  memO := fun v => by simp [or_comm]
  sort := by
    simp [njungle_star, nconf_star, starPre]
  notAnc := fun h => by
    have := (ancestor_iff_interval' nconf_star.jungle 1 0).mp h
    simp [nconf_star, njungle_star, starPre, starPost] at this

end LNF.Irreducible
