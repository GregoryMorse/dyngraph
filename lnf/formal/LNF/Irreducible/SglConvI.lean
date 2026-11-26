module

public import LNF.Irreducible.SglConvH

public section

/-! The Steensgaard-to-SGL converter (round M04, part 6): the invariant of the sweep.

After the sweep has processed the list `p` of vertices (a prefix of the level-sorted order), the state `c`
satisfies `ConvInv p c`, in terms of the closed forms:

* `Ad p z`: a processed touched vertex is the specification parent of `z` (**P2e**: the parent is unique, so
  `z` is reparented once);
* `ParT`: the parent of `z` is that vertex if `Ad p z`; else `none` if `z` was flattened (processed with an
  anchor); else the Steensgaard parent;
* `TypT`: the specification type if `Ad p z`; else `IRREDUCIBLE` if flattened; else the Steensgaard type;
* the cluster list of `P` contains the processed flattened vertices anchored at `P` that were not reparented
  (**P2d**), and `key P` holds iff some processed vertex is anchored at `P`.

The step lemma `conv_step_inv` extends the invariant by one vertex.  It uses `conv_body_iff` (P2a) for the
body, `walk_of_climb` for the removal walk, the closed-form lemmas of `SglConvB`-`SglConvD` for the anchors
and `stTyp_base`, `bp_cases`, `bp_of_specCl` for the type rule. -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

namespace SglCtx
variable (g : SglCtx) (par0 : Nat → Option Nat) (styp : Nat → Nat)

/-- A processed touched vertex is the specification parent of `z`. -/
@[expose] def Ad (p : List Nat) (z : Nat) : Prop := ∃ x, x ∈ p ∧ g.Touched par0 x ∧ g.SpecPar x z

/-- `z` has a flattening anchor. -/
@[expose] def Fl (z : Nat) : Prop := ∃ r, g.FlAnc par0 z r

/-- The specification type. -/
@[expose] noncomputable def ttyp (z : Nat) : Nat := if g.IrrMem 0 z then 3 else g.BaseT z

/-- The parent that the sweep over `p` has written for `z`. -/
@[expose] def ParT (p : List Nat) (z : Nat) (o : Option Nat) : Prop :=
  (∃ x, x ∈ p ∧ g.Touched par0 x ∧ g.SpecPar x z ∧ o = some x) ∨
  (¬ g.Ad par0 p z ∧ ((z ∈ p ∧ g.Fl par0 z) ∧ o = none ∨ ¬ (z ∈ p ∧ g.Fl par0 z) ∧ o = par0 z))

/-- The type that the sweep over `p` has written for `z`. -/
@[expose] def TypT (p : List Nat) (z t : Nat) : Prop :=
  (g.Ad par0 p z ∧ t = g.ttyp z) ∨
  (¬ g.Ad par0 p z ∧ ((z ∈ p ∧ g.Fl par0 z) ∧ t = 3 ∨ ¬ (z ∈ p ∧ g.Fl par0 z) ∧ t = styp z))

/-- The invariant of the sweep after the vertices `p`. -/
structure ConvInv (p : List Nat) (c : CS) : Prop where
  par : ∀ z ∈ g.verts, g.ParT par0 p z (c.par z)
  typ : ∀ z ∈ g.verts, g.TypT par0 styp p z (c.typ z)
  cl : ∀ P w, c.cl P w ↔ (w ∈ p ∧ g.FlAnc par0 w P ∧ ¬ g.Ad par0 p w)
  key : ∀ P, c.key P ↔ ∃ w, w ∈ p ∧ g.FlAnc par0 w P

variable {g par0 styp}

theorem convInv_init : g.ConvInv par0 styp [] (cInit par0 styp) := by
  have nad : ∀ z, ¬ g.Ad par0 [] z := fun z h => by
    obtain ⟨x, xm, _⟩ := h
    cases xm
  have nfl : ∀ z, ¬ (z ∈ ([] : List Nat) ∧ g.Fl par0 z) := fun z h => by
    cases h.1
  exact ⟨fun z _ => Or.inr ⟨nad z, Or.inr ⟨nfl z, rfl⟩⟩, fun z _ => Or.inr ⟨nad z, Or.inr ⟨nfl z, rfl⟩⟩,
    fun P w => ⟨fun h => h.elim, fun h => by cases h.1⟩,
    fun P => ⟨fun h => h.elim, fun h => by obtain ⟨w, m, _⟩ := h; cases m⟩⟩

end SglCtx

end LNF.Irreducible
