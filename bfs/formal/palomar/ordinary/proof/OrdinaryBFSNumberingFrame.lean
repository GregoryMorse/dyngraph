module
public import OrdinaryBFSNumberingSweep

@[expose] public section

set_option autoImplicit false

/-! BFS:37. Both repairs share the numbered prefix. At each transition
the cursor advances or stays in place and earlier inverse slots survive. -/
namespace DynamicLexBFS.OrdinaryBFSNumberingFrame
open OrdinaryBFSNumberingSweep
variable {α : Type}

structure ReadFrame (before after : Numbering α) : Prop where
  next : before.next ≤ after.next
  read : ∀ i < before.next, after.read i = before.read i

theorem ReadFrame.refl (s : Numbering α) : ReadFrame s s := ⟨Nat.le_refl _,fun _ _ => rfl⟩

theorem ReadFrame.trans {a b c : Numbering α} (left : ReadFrame a b) (right : ReadFrame b c) : ReadFrame a c :=
  ⟨Nat.le_trans left.next right.next,fun i prior =>
    (right.read i (Nat.lt_of_lt_of_le prior left.next)).trans (left.read i prior)⟩

theorem place_frame [DecidableEq α] (s : Numbering α) (v : α) : ReadFrame s (place s v) := by
  refine ⟨by simp [place],?_⟩
  intro i prior
  simp [place,Nat.ne_of_lt prior]

theorem advance_frame (s : Numbering α) (count : Nat) : ReadFrame s (advance s count) :=
  ⟨by simp [advance],fun _ _ => rfl⟩

end DynamicLexBFS.OrdinaryBFSNumberingFrame
