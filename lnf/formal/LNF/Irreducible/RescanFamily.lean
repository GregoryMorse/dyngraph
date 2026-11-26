module

public import LNF.Irreducible.SpaceJungle

public section

/-! The rescan family of `irred:prop:rescan`: a tree path `h → v → a → x` with the back edge
`x → v`, `q` vertices `t_i` hanging below `h` with edges `t_i → a`, and `p` outside roots `u_j` with
edges `u_j → v`; the single insertion is the back edge `x → h`.

Numbering: `h = 0`, `v = 1`, `a = 2`, `x = 3`, `t_i = 4 + i` (`i < q`), `u_j = 4 + q + j`
(`j < p`), larger numbers are isolated extra roots. -/

set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

@[expose] def rpre (P Q : Nat) : Option Nat → Nat
  | none => 0
  | some w =>
    if w = 0 then 2 else if w ≤ 3 then w + 2 else if w ≤ 3 + Q then 9 + 2 * (w - 4)
    else 10 + 2 * Q + 2 * (w - 4 - Q)

@[expose] def rpost (P Q : Nat) : Option Nat → Nat
  | none => 1
  | some w =>
    if w = 0 then 9 + 2 * Q else if w = 1 then 8 else if w = 2 then 7 else if w = 3 then 6
    else if w ≤ 3 + Q then 10 + 2 * (w - 4) else 11 + 2 * Q + 2 * (w - 4 - Q)

@[expose] def rpar (P Q : Nat) (w : Nat) : Option Nat :=
  if w = 0 then none else if w = 1 then some 0 else if w = 2 then some 1
  else if w = 3 then some 2 else if w ≤ 3 + Q then some 0 else none

/-- Edges of the family; the flag adds the inserted back edge `x → h`. -/
@[expose] def rE (P Q : Nat) (ins : Bool) (a b : Nat) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨
  (a = 0 ∧ 4 ≤ b ∧ b ≤ 3 + Q) ∨ (4 ≤ a ∧ a ≤ 3 + Q ∧ b = 2) ∨
  (4 + Q ≤ a ∧ a ≤ 3 + Q + P ∧ b = 1) ∨ (ins = true ∧ a = 3 ∧ b = 0)

section
variable (P Q : Nat) (hP : 1 ≤ P) (hQ : 1 ≤ Q)

include hP hQ in
theorem rf_valid (v : Option Nat) : rpre P Q v < rpost P Q v := by
  cases v with
  | none => simp [rpre, rpost]
  | some u => simp only [rpre, rpost]; splom

include hP hQ in
theorem rf_pre_inj (a b : Option Nat) (h : rpre P Q a = rpre P Q b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exfalso; revert h; simp only [rpre]; splom
  | some a =>
    cases b with
    | none => exfalso; revert h; simp only [rpre]; splom
    | some b =>
      have : a = b := by revert h; simp only [rpre]; splom
      rw [this]

include hP hQ in
theorem rf_post_inj (a b : Option Nat) (h : rpost P Q a = rpost P Q b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => exfalso; revert h; simp only [rpost]; splom
  | some a =>
    cases b with
    | none => exfalso; revert h; simp only [rpost]; splom
    | some b =>
      have : a = b := by revert h; simp only [rpost]; splom
      rw [this]

include hP hQ in
theorem rf_laminar (a b : Option Nat) :
    (rpre P Q a ≤ rpre P Q b ∧ rpost P Q b ≤ rpost P Q a) ∨
    (rpre P Q b ≤ rpre P Q a ∧ rpost P Q a ≤ rpost P Q b) ∨
    rpost P Q a < rpre P Q b ∨ rpost P Q b < rpre P Q a := by
  cases a with
  | none =>
    cases b with
    | none => simp [rpre, rpost]
    | some b => simp only [rpre, rpost]; splom
  | some a =>
    cases b with
    | none => simp only [rpre, rpost]; splom
    | some b => simp only [rpre, rpost]; splom

include hP hQ in
theorem rf_events (a b : Option Nat) : rpre P Q a ≠ rpost P Q b := by
  cases a with
  | none =>
    cases b with
    | none => simp [rpre, rpost]
    | some b => simp only [rpre, rpost]; splom
  | some a =>
    cases b with
    | none => simp only [rpre, rpost]; splom
    | some b => simp only [rpre, rpost]; splom

include hP hQ in
theorem rf_parent_strict (v : Nat) : rpre P Q (rpar P Q v) < rpre P Q (some v) := by
  simp only [rpar]
  (repeat' split) <;> (simp only [rpre]; splom)

include hP hQ in
theorem rf_root_left (v : Nat) : rpost P Q none < rpre P Q (some v) := by
  simp only [rpre, rpost]; splom

include hP hQ in
/-- A parent's interval contains its child's. -/
theorem rf_step (b p : Nat) (h : rpar P Q b = some p) :
    rpre P Q (some p) ≤ rpre P Q (some b) ∧ rpost P Q (some b) ≤ rpost P Q (some p) := by
  revert h
  simp only [rpar]
  (repeat' split) <;>
    first
    | (intro h; cases h; simp only [rpre, rpost]; splom)
    | (intro h; cases h)

include hP hQ in
/-- A strict ancestor interval of a child lies in its parent's. -/
theorem rf_up (a b p : Nat) (h : rpar P Q b = some p) (ne : a ≠ b)
    (I : rpre P Q (some a) ≤ rpre P Q (some b) ∧ rpost P Q (some b) ≤ rpost P Q (some a)) :
    rpre P Q (some a) ≤ rpre P Q (some p) ∧ rpost P Q (some p) ≤ rpost P Q (some a) := by
  revert h I
  simp only [rpar]
  (repeat' split) <;>
    first
    | (intro h I; cases h; simp only [rpre, rpost] at I ⊢; revert I; splom)
    | (intro h I; cases h)

include hP hQ in
/-- A root has no proper ancestor interval. -/
theorem rf_root (a b : Nat) (h : rpar P Q b = none)
    (I : rpre P Q (some a) ≤ rpre P Q (some b) ∧ rpost P Q (some b) ≤ rpost P Q (some a)) :
    a = b := by
  revert h I
  simp only [rpar]
  (repeat' split) <;>
    first
    | (intro h I; cases h; simp only [rpre, rpost] at I ⊢; revert I; splom)
    | (intro h; cases h)

/-- Interval containment among real vertices. -/
@[expose] def RFI (P Q a b : Nat) : Prop :=
  rpre P Q (some a) ≤ rpre P Q (some b) ∧ rpost P Q (some b) ≤ rpost P Q (some a)

include hP hQ in
theorem rf_anc (a b : Nat) :
    Reach (parentEdge (rpar P Q)) (some a) (some b) ↔ RFI P Q a b := by
  constructor
  · intro r
    have key : ∀ {c : Option Nat}, Reach (parentEdge (rpar P Q)) (some a) c →
        ∃ q, c = some q ∧ RFI P Q a q := by
      intro c w
      induction w with
      | refl => exact ⟨a, rfl, Nat.le_refl _, Nat.le_refl _⟩
      | @tail p q _ e ih =>
        obtain ⟨p', rfl, I⟩ := ih
        obtain ⟨v, rfl, h⟩ := e
        have st := rf_step P Q hP hQ v p' h
        exact ⟨v, rfl, Nat.le_trans I.1 st.1, Nat.le_trans st.2 I.2⟩
    obtain ⟨q, hQ, I⟩ := key r
    have : q = b := (Option.some.inj hQ).symm
    subst this
    exact I
  · intro I
    have main : ∀ n b, rpre P Q (some b) = n → ∀ a, RFI P Q a b →
        Reach (parentEdge (rpar P Q)) (some a) (some b) := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ih =>
        intro b hn a I
        by_cases ab : a = b
        · subst ab; exact Reach.refl
        · cases hpp : rpar P Q b with
          | none => exact absurd (rf_root P Q hP hQ a b hpp I) ab
          | some p =>
            have up := rf_up P Q hP hQ a b p hpp ab I
            have lt : rpre P Q (some p) < rpre P Q (some b) := by
              have := rf_parent_strict P Q hP hQ b
              rw [hpp] at this
              exact this
            have rp := ih (rpre P Q (some p)) (by omega) p rfl a up
            exact Reach.tail rp ⟨b, rfl, hpp⟩
    exact main _ b rfl a I

/-- The family jungle. -/
@[expose] def rJungle (P Q : Nat) (hP : 1 ≤ P) (hQ : 1 ≤ Q) : NJungle Nat where
  parent := rpar P Q
  pre := rpre P Q
  post := rpost P Q
  interval_valid := rf_valid P Q hP hQ
  pre_injective := rf_pre_inj P Q hP hQ
  post_injective := rf_post_inj P Q hP hQ
  interval_laminar := rf_laminar P Q hP hQ
  events_distinct := rf_events P Q hP hQ
  parent_strict := rf_parent_strict P Q hP hQ
  root_left := rf_root_left P Q hP hQ
  ancestry_real := rf_anc P Q hP hQ

include hP hQ in
theorem rf_tree_edge (ins : Bool) (a b : Nat) (h : rpar P Q b = some a) : rE P Q ins a b := by
  revert h
  simp only [rpar]
  (repeat' split) <;>
    first
    | (intro h; cases h; unfold rE; omega)
    | (intro h; cases h)

include hP hQ in
theorem rf_edge_ok (ins : Bool) (x y : Nat) (e : rE P Q ins x y) :
    RFI P Q x y ∨ RFI P Q y x ∨ rpost P Q (some y) < rpre P Q (some x) := by
  unfold RFI
  unfold rE at e
  simp only [rpre, rpost]
  revert e
  splom

/-- The family configuration (with or without the inserted back edge). -/
@[expose] def rConf (P Q : Nat) (hP : 1 ≤ P) (hQ : 1 ≤ Q) (ins : Bool) : NConf Nat where
  edge := rE P Q ins
  jungle := rJungle P Q hP hQ
  real_tree_edges := fun a b h => rf_tree_edge P Q hP hQ ins a b h
  dfs_valid := fun a b h => by
    rcases h with ⟨x, y, rfl, rfl, e⟩ | ⟨rfl, y, rfl, pp⟩
    · rcases rf_edge_ok P Q hP hQ ins x y e with i | i | c
      · exact Or.inl ((rf_anc P Q hP hQ x y).mpr i)
      · exact Or.inr (Or.inl ((rf_anc P Q hP hQ y x).mpr i))
      · exact Or.inr (Or.inr c)
    · exact Or.inl (Reach.tail Reach.refl ⟨y, rfl, pp⟩)

end

end LNF.Irreducible
