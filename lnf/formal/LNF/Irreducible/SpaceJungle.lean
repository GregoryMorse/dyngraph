module

public import LNF.Irreducible.SpaceFamily
import LNF.Irreducible.NJungle

public section

/-! The DFS jungle of the tightness family (`irred:inline:space_family`), as an `NConf Nat`.

Tree: root `0`; chain `h_1 → ... → h_d → v_1 → ... → v_k` below `0`, then the chain
`s_1 → ... → s_k` (a later branch of `0`), and every other natural is an isolated extra root.
Timeline of preorder/postorder events (the virtual root occupies `0,1`):
enter `0, h_*, v_*` at `u + 2`; leave `v_k..v_1, h_d..h_1` at `2d+2k+3-u`; enter `s_*` at
`d+k+2+u`; leave `s_k..s_1` at `3d+5k+3-u`; leave `0` at `2d+4k+3`; extras follow. -/

set_option autoImplicit false

/-- Split every conditional, then close each case by linear arithmetic. -/
macro "splom" : tactic =>
  `(tactic| ((repeat' split) <;> first | omega | (simp at *; done)))

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

@[expose] def fpre (d k : Nat) : Option Nat → Nat
  | none => 0
  | some u =>
    if u ≤ d + k then u + 2
    else if u ≤ d + 2 * k then d + k + 2 + u
    else 2 * d + 4 * k + 4 + 2 * (u - d - 2 * k - 1)

@[expose] def fpost (d k : Nat) : Option Nat → Nat
  | none => 1
  | some u =>
    if u = 0 then 2 * d + 4 * k + 3
    else if u ≤ d + k then 2 * d + 2 * k + 3 - u
    else if u ≤ d + 2 * k then 3 * d + 5 * k + 3 - u
    else 2 * d + 4 * k + 4 + 2 * (u - d - 2 * k - 1) + 1

@[expose] def fpar (d k : Nat) (u : Nat) : Option Nat :=
  if u = 0 then none
  else if u = 1 then some 0
  else if u ≤ d then some (u - 1)
  else if u = d + 1 then some d
  else if u ≤ d + k then some (u - 1)
  else if u = d + k + 1 then some 0
  else if u ≤ d + 2 * k then some (u - 1)
  else none

section
variable (d k : Nat) (hd : 1 ≤ d) (hk : 1 ≤ k)

include hd hk in
theorem fam_valid (v : Option Nat) : fpre d k v < fpost d k v := by
  cases v with
  | none => simp [fpre, fpost]
  | some u => simp only [fpre, fpost]; splom

include hd hk in
theorem fam_pre_inj (a b : Option Nat) (h : fpre d k a = fpre d k b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exfalso; revert h; simp only [fpre]; splom
  | some a =>
    cases b with
    | none => exfalso; revert h; simp only [fpre]; splom
    | some b =>
      have : a = b := by revert h; simp only [fpre]; splom
      rw [this]

include hd hk in
theorem fam_post_inj (a b : Option Nat) (h : fpost d k a = fpost d k b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exfalso; revert h; simp only [fpost]; splom
  | some a =>
    cases b with
    | none => exfalso; revert h; simp only [fpost]; splom
    | some b =>
      have : a = b := by revert h; simp only [fpost]; splom
      rw [this]

include hd hk in
theorem fam_laminar (a b : Option Nat) :
    (fpre d k a ≤ fpre d k b ∧ fpost d k b ≤ fpost d k a) ∨
    (fpre d k b ≤ fpre d k a ∧ fpost d k a ≤ fpost d k b) ∨
    fpost d k a < fpre d k b ∨ fpost d k b < fpre d k a := by
  cases a with
  | none =>
    cases b with
    | none => simp [fpre, fpost]
    | some b => simp only [fpre, fpost]; splom
  | some a =>
    cases b with
    | none => simp only [fpre, fpost]; splom
    | some b => simp only [fpre, fpost]; splom

include hd hk in
theorem fam_events (a b : Option Nat) : fpre d k a ≠ fpost d k b := by
  cases a with
  | none =>
    cases b with
    | none => simp [fpre, fpost]
    | some b => simp only [fpre, fpost]; splom
  | some a =>
    cases b with
    | none => simp only [fpre, fpost]; splom
    | some b => simp only [fpre, fpost]; splom

include hd hk in
theorem fam_parent_strict (v : Nat) : fpre d k (fpar d k v) < fpre d k (some v) := by
  simp only [fpar]
  (repeat' split) <;> (simp only [fpre]; splom)

include hd hk in
theorem fam_root_left (v : Nat) : fpost d k none < fpre d k (some v) := by
  simp only [fpre, fpost]; splom

include hd hk in
/-- A parent's interval contains its child's. -/
theorem fam_step (b p : Nat) (h : fpar d k b = some p) :
    fpre d k (some p) ≤ fpre d k (some b) ∧ fpost d k (some b) ≤ fpost d k (some p) := by
  revert h
  simp only [fpar]
  (repeat' split) <;>
    first
    | (intro h; cases h; simp only [fpre, fpost]; splom)
    | (intro h; cases h)

include hd hk in
/-- A strict ancestor interval of a child lies in its parent's. -/
theorem fam_up (a b p : Nat) (h : fpar d k b = some p) (ne : a ≠ b)
    (I : fpre d k (some a) ≤ fpre d k (some b) ∧ fpost d k (some b) ≤ fpost d k (some a)) :
    fpre d k (some a) ≤ fpre d k (some p) ∧ fpost d k (some p) ≤ fpost d k (some a) := by
  revert h I
  simp only [fpar]
  (repeat' split) <;>
    first
    | (intro h I; cases h; simp only [fpre, fpost] at I ⊢; revert I; splom)
    | (intro h I; cases h)

include hd hk in
/-- A root has no proper ancestor interval. -/
theorem fam_root (a b : Nat) (h : fpar d k b = none)
    (I : fpre d k (some a) ≤ fpre d k (some b) ∧ fpost d k (some b) ≤ fpost d k (some a)) :
    a = b := by
  revert h I
  simp only [fpar]
  (repeat' split) <;>
    first
    | (intro h I; cases h; simp only [fpre, fpost] at I ⊢; revert I; splom)
    | (intro h; cases h)

/-- Interval containment among real vertices. -/
@[expose] def FI (d k a b : Nat) : Prop :=
  fpre d k (some a) ≤ fpre d k (some b) ∧ fpost d k (some b) ≤ fpost d k (some a)

include hd hk in
theorem fam_anc (a b : Nat) :
    Reach (parentEdge (fpar d k)) (some a) (some b) ↔ FI d k a b := by
  constructor
  · intro r
    have key : ∀ {c : Option Nat}, Reach (parentEdge (fpar d k)) (some a) c →
        ∃ q, c = some q ∧ FI d k a q := by
      intro c w
      induction w with
      | refl => exact ⟨a, rfl, Nat.le_refl _, Nat.le_refl _⟩
      | @tail p q _ e ih =>
        obtain ⟨p', rfl, I⟩ := ih
        obtain ⟨v, rfl, h⟩ := e
        have st := fam_step d k hd hk v p' h
        exact ⟨v, rfl, Nat.le_trans I.1 st.1, Nat.le_trans st.2 I.2⟩
    obtain ⟨q, hq, I⟩ := key r
    have : q = b := (Option.some.inj hq).symm
    subst this
    exact I
  · intro I
    have main : ∀ n b, fpre d k (some b) = n → ∀ a, FI d k a b →
        Reach (parentEdge (fpar d k)) (some a) (some b) := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ih =>
        intro b hn a I
        by_cases ab : a = b
        · subst ab; exact Reach.refl
        · cases hp : fpar d k b with
          | none => exact absurd (fam_root d k hd hk a b hp I) ab
          | some p =>
            have up := fam_up d k hd hk a b p hp ab I
            have lt : fpre d k (some p) < fpre d k (some b) := by
              have := fam_parent_strict d k hd hk b
              rw [hp] at this
              exact this
            have rp := ih (fpre d k (some p)) (by omega) p rfl a up
            exact Reach.tail rp ⟨b, rfl, hp⟩
    exact main _ b rfl a I

/-- The family jungle. -/
@[expose] def famJungle (d k : Nat) (hd : 1 ≤ d) (hk : 1 ≤ k) : NJungle Nat where
  parent := fpar d k
  pre := fpre d k
  post := fpost d k
  interval_valid := fam_valid d k hd hk
  pre_injective := fam_pre_inj d k hd hk
  post_injective := fam_post_inj d k hd hk
  interval_laminar := fam_laminar d k hd hk
  events_distinct := fam_events d k hd hk
  parent_strict := fam_parent_strict d k hd hk
  root_left := fam_root_left d k hd hk
  ancestry_real := fam_anc d k hd hk

include hd hk in
theorem fam_tree_edge (a b : Nat) (h : fpar d k b = some a) : fE d k a b := by
  revert h
  simp only [fpar]
  (repeat' split) <;>
    first
    | (intro h; cases h; unfold fE; omega)
    | (intro h; cases h)

include hd hk in
theorem fam_edge_ok (x y : Nat) (e : fE d k x y) :
    FI d k x y ∨ FI d k y x ∨ fpost d k (some y) < fpre d k (some x) := by
  unfold FI
  unfold fE at e
  simp only [fpre, fpost]
  revert e
  splom

/-- The family configuration. -/
@[expose] def famConf (d k : Nat) (hd : 1 ≤ d) (hk : 1 ≤ k) : NConf Nat where
  edge := fE d k
  jungle := famJungle d k hd hk
  real_tree_edges := fun a b h => fam_tree_edge d k hd hk a b h
  dfs_valid := fun a b h => by
    rcases h with ⟨x, y, rfl, rfl, e⟩ | ⟨rfl, y, rfl, p⟩
    · rcases fam_edge_ok d k hd hk x y e with i | i | c
      · exact Or.inl ((fam_anc d k hd hk x y).mpr i)
      · exact Or.inr (Or.inl ((fam_anc d k hd hk y x).mpr i))
      · exact Or.inr (Or.inr c)
    · exact Or.inl (Reach.tail Reach.refl ⟨y, rfl, p⟩)

end

end LNF.Irreducible
