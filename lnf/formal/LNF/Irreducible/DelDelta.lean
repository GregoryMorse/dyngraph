module

public import LNF.Irreducible.RecDelta
import LNF.Irreducible.ForestInvariants
import LNF.Irreducible.LocalizationStatements

public section

/-! Configuration-level deltas of a non-tree deletion (thm:o5o6).

Deleting the non-tree edge `(x, y)` from `C` to `C'` is the insertion of `(x, y)` into `C'`
read backwards, so the insertion deltas apply with the roles of the two states exchanged: bodies
only shrink, records only lose pairs, types only move down. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- A non-tree deletion `C → C'` of `(x, y)`: the reverse insertion setting. -/
abbrev DelSet (C C' : NConf Nat) (verts O : List Nat) (x y : Nat) :=
  InsSet C' C verts O x y

section
variable {C C' : NConf Nat} {verts O : List Nat} {x y : Nat}

/-- Bodies only shrink under deletion. -/
theorem del_body_shrink (D : DelSet C C' verts O x y) {q u : Nat} (qO : q ∈ O) (uO : u ∈ O)
    (c : Chain (KK C' verts O) u q) : Chain (KK C verts O) u q :=
  body_grow D qO uO c

/-- Stages not containing `x`, and stages not containing `y`'s remaining body, keep their
bodies. -/
theorem del_body_unaff (D : DelSet C C' verts O x y) {q u : Nat} (qO : q ∈ O) (uO : u ∈ O)
    (nq : ¬ Aff C' x y q) (uq : u ≠ q) :
    Chain (KK C verts O) u q ↔ Chain (KK C' verts O) u q :=
  body_unaff D qO uO nq uq

/-- A leaver of an affected stage reaches `x` by a surviving path inside the stage. -/
theorem del_leaver (D : DelSet C C' verts O x y) {q u : Nat} (qO : q ∈ O) (uO : u ∈ O)
    (ag : Aff C' x y q) (c : Chain (KK C verts O) u q) (nc : ¬ Chain (KK C' verts O) u q) :
    Reach (fun a b => C'.edge a b ∧ C'.jungle.Anc q a ∧ C'.jungle.Anc q b ∧ a ≠ q ∧ b ≠ q) u x :=
  body_new D qO uO ag c nc

/-- Records only lose pairs. -/
theorem del_rec_mono (D : DelSet C C' verts O x y) {g : Nat} (gO : g ∈ O) {w u : Nat}
    (m : (w, u) ∈ (KK C' verts O).ent g) : (w, u) ∈ (KK C verts O).ent g :=
  rec_mono D gO m

/-- Stages of `y`'s chain not containing `x` lose exactly the record `(x, y)` and keep their
bodies; an emptied record set demotes the stage. -/
theorem del_o5_prefix (D : DelSet C C' verts O x y) {g : Nat} (gO : g ∈ O) (yg : y ≠ g)
    (ly : LocalBody C'.edge (C'.jungle.Anc g) g y) (ox : ¬ C'.jungle.Anc g x) :
    (∀ u, LocalBody C.edge (C.jungle.Anc g) g u ↔ LocalBody C'.edge (C'.jungle.Anc g) g u) ∧
    (∀ w u, (w, u) ∈ (KK C verts O).ent g ↔
      ((w, u) ∈ (KK C' verts O).ent g ∨ (w = x ∧ u = y))) ∧
    (KK C verts O).typ g = .irreducible :=
  o3_prefix D gO yg ly ox

/-- Types move down under deletion: a stage irreducible afterwards was irreducible before. -/
theorem del_typ_mono (D : DelSet C C' verts O x y) {g : Nat} (gO : g ∈ O)
    (t : (KK C' verts O).typ g = .irreducible) : (KK C verts O).typ g = .irreducible :=
  typ_irr_mono D gO t

/-- The type-order clause of thm:o5o6 in full: types move only downward along
`IRREDUCIBLE` -> `REDUCIBLE` -> `NONHEADER`/`SELF`, never upward (the same no-regression fact as
insertion's `typ_order_no_regress`, applied to the reversed `InsSet`). -/
theorem del_typ_order_no_regress (D : DelSet C C' verts O x y) {g : Nat} (gO : g ∈ O) :
    ¬ ((KK C' verts O).typ g = .irreducible ∧
        ((KK C verts O).typ g = .reducible ∨ (KK C verts O).typ g = .self ∨
          (KK C verts O).typ g = .nonheader)) ∧
      ¬ ((KK C' verts O).typ g = .reducible ∧
        ((KK C verts O).typ g = .self ∨ (KK C verts O).typ g = .nonheader)) :=
  typ_order_no_regress D gO


/-- O6: when no member other than `y` survives, the loop dissolves: `y` was a loop before (the
deleted back edge made `x` a member), afterwards it is `SELF` or `NONHEADER` according to a
remaining self edge with no outside entry, and its record set is empty. -/
theorem del_o6_dissolve (D : DelSet C C' verts O x y) (yO : y ∈ O)
    (ax : C.jungle.Anc y x) (xy : x ≠ y) (ex : C.edge x y)
    (none_ : ∀ u, u ≠ y → ¬ LocalBody C'.edge (C'.jungle.Anc y) y u) :
    ((KK C verts O).typ y = .reducible ∨ (KK C verts O).typ y = .irreducible) ∧
    ((KK C' verts O).typ y = .nonheader ∨ (KK C' verts O).typ y = .self) ∧
    ((KK C' verts O).typ y = .self ↔
      (∀ v, C'.edge v y → v ≠ y → ¬ C'.jungle.Anc y v) ∧ C'.edge y y) ∧
    (KK C' verts O).ent y = [] := by
  have tc := types_counts_exact C verts D.edgeIn' D.parentIn' D.memO D.sort' yO
  have tc' := types_counts_exact C' verts D.edgeIn D.parentIn D.memO D.sort yO
  have pre : (KK C verts O).typ y = .reducible ∨ (KK C verts O).typ y = .irreducible :=
    tc.2.1.mpr ⟨x, xy, ax, Reach.tail Reach.refl ⟨ax, ancestor_refl' _ _, ex⟩⟩
  have nl : ¬ ((KK C' verts O).typ y = .reducible ∨ (KK C' verts O).typ y = .irreducible) := by
    intro h
    obtain ⟨u, uy, lb⟩ := tc'.2.1.mp h
    exact none_ u uy lb
  have ni : (KK C' verts O).typ y ≠ .irreducible := fun h => nl (Or.inr h)
  refine ⟨pre, ?_, tc'.2.2.1, ?_⟩
  · cases h : (KK C' verts O).typ y
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd (Or.inl h) nl
    · exact absurd (Or.inr h) nl
  · apply Classical.byContradiction
    intro ne
    exact ni (tc'.1.mpr ne)


/-- Re-attachment: after the deletion every vertex's header is the innermost stage whose
surviving body contains it, or `none`. -/
theorem del_reattach (D : DelSet C C' verts O x y) {w : Nat} (wO : w ∈ O) :
    ((KK C' verts O).hdr w = none ↔
      ∀ h ∈ O, ¬ (w ≠ h ∧ LocalBody C'.edge (C'.jungle.Anc h) h w)) ∧
    (∀ p, (KK C' verts O).hdr w = some p → w ≠ p ∧
      LocalBody C'.edge (C'.jungle.Anc p) p w ∧
      ∀ h ∈ O, w ≠ h → LocalBody C'.edge (C'.jungle.Anc h) h w → C'.jungle.Anc h p) :=
  hdr_innermost C' verts D.edgeIn D.parentIn D.memO D.sort wO

end

end LNF.Irreducible
