module

/-! The unreachable two-cycle witness of the views section (`irred:inline:views_scope`).

Vertices `r = 1` (isolated) and an unreachable component `2 ↔ 3` rooted at `2` by a virtual edge.
Real edges are `2 → 3` and `3 → 2`; the virtual root's edge `⊥ → 2` is not a real edge.  The jungle
parent of `3` is `2`, and `2` has no real parent (it hangs from the virtual root). -/


public section
set_option autoImplicit false

namespace LNF.Irreducible

/-- The real edges. -/
def vsE (x y : Nat) : Prop := (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)

/-- Jungle parent: `3` hangs from `2`; `2` hangs from the virtual root; `1` is isolated. -/
def vsParent : Nat → Option Nat
  | 3 => some 2
  | _ => none

/-- The strongly connected component of `2` among the real edges. -/
def vsScc (v : Nat) : Prop := v = 2 ∨ v = 3

/-- Externally preceded: some real predecessor outside the component. -/
def ExtPreceded (E : Nat → Nat → Prop) (S : Nat → Prop) (v : Nat) : Prop :=
  S v ∧ ∃ w, E w v ∧ ¬ S w

/-- Steensgaard's entry set of the component is empty: virtual edges are not real edges. -/
theorem vs_entry_empty (v : Nat) : ¬ ExtPreceded vsE vsScc v := by
  rintro ⟨_, w, e, nw⟩
  rcases e with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact nw (by simp [vsScc])

/-- The component is strongly connected, so it is a genuine nontrivial SCC. -/
theorem vs_scc_cycle : vsE 2 3 ∧ vsE 3 2 := ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- The jungle-relative core is nonetheless well defined: the real edge `3 → 2` is a back edge
to the jungle ancestor `2` of `3`, so `2` heads a loop whose body is `{3}`. -/
theorem vs_back_edge : vsParent 3 = some 2 ∧ vsE 3 2 := ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩

/-- Nothing but `2` and `3` has a real incident edge: the isolated entry `1` neither reaches nor
is reached, so no real edge supplies the component an entry. -/
theorem vs_isolated (x y : Nat) (e : vsE x y) : x ≠ 1 ∧ y ≠ 1 := by
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Hence `2` is the only vertex of the component without a real jungle parent, and the entry
set of the whole component, were the virtual edge counted as real, would be `{2}`. -/
theorem vs_virtual_only : vsParent 2 = none ∧ ∀ v, vsScc v → vsParent v = none → v = 2 := by
  refine ⟨rfl, ?_⟩
  rintro v (rfl | rfl) h
  · rfl
  · simp [vsParent] at h

end LNF.Irreducible
