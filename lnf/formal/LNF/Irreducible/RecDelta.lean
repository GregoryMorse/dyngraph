module

public import LNF.Irreducible.BodyDelta
import LNF.Irreducible.ForestInvariants

public section

/-! Record and type deltas of a non-adopting insertion (thm:o2o3, records and types).

The exact record sets of the pre- and post-state (`records_exact`) differ, for each stage `g`,
by the outside in-edges of its new members and by the new edge itself, the latter only at stages
that do not contain `x` but contain `y`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable {C C' : NConf Nat} {verts O : List Nat} {x y : Nat}

theorem InsSet.rec_pre (S : InsSet C C' verts O x y) {g : Nat} (gO : g ∈ O) (w u : Nat) :
    (w, u) ∈ (KK C verts O).ent g ↔
      (u ≠ g ∧ LocalBody C.edge (C.jungle.Anc g) g u ∧ C.edge w u ∧ ¬ C.jungle.Anc g w) :=
  (records_exact C verts S.edgeIn S.parentIn S.memO S.sort gO).1 w u

theorem InsSet.rec_post (S : InsSet C C' verts O x y) {g : Nat} (gO : g ∈ O) (w u : Nat) :
    (w, u) ∈ (KK C' verts O).ent g ↔
      (u ≠ g ∧ LocalBody C'.edge (C'.jungle.Anc g) g u ∧ C'.edge w u ∧ ¬ C'.jungle.Anc g w) :=
  (records_exact C' verts S.edgeIn' S.parentIn' S.memO S.sort' gO).1 w u

theorem InsSet.lb_mono' (S : InsSet C C' verts O x y) {h u : Nat}
    (l : LocalBody C.edge (C.jungle.Anc h) h u) : LocalBody C'.edge (C.jungle.Anc h) h u := by
  have := S.lb_mono l; rwa [S.anc'] at this

/-- The exact record delta at any stage. -/
theorem rec_delta (S : InsSet C C' verts O x y) {g : Nat} (gO : g ∈ O) (w u : Nat) :
    (w, u) ∈ (KK C' verts O).ent g ↔
      (w, u) ∈ (KK C verts O).ent g ∨
      (u ≠ g ∧ LocalBody C'.edge (C'.jungle.Anc g) g u ∧ ¬ LocalBody C.edge (C.jungle.Anc g) g u ∧
        C'.edge w u ∧ ¬ C.jungle.Anc g w) ∨
      (w = x ∧ u = y ∧ y ≠ g ∧ LocalBody C.edge (C.jungle.Anc g) g y ∧ ¬ C.jungle.Anc g x) := by
  rw [S.rec_post gO, S.rec_pre gO, S.anc']
  constructor
  · rintro ⟨ug, lb', e', o⟩
    by_cases lb : LocalBody C.edge (C.jungle.Anc g) g u
    · rcases (S.edge' w u).mp e' with e | ⟨rfl, rfl⟩
      · exact Or.inl ⟨ug, lb, e, o⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl, ug, lb, o⟩)
    · exact Or.inr (Or.inl ⟨ug, lb', lb, e', o⟩)
  · rintro (⟨ug, lb, e, o⟩ | ⟨ug, lb', _, e', o⟩ | ⟨rfl, rfl, ug, lb, o⟩)
    · exact ⟨ug, S.lb_mono' lb, (S.edge' w u).mpr (Or.inl e), o⟩
    · exact ⟨ug, lb', e', o⟩
    · exact ⟨ug, S.lb_mono' lb, (S.edge' w u).mpr (Or.inr ⟨rfl, rfl⟩), o⟩

/-- An affected stage never records the new edge: its records gain exactly the outside in-edges
of its new members. -/
theorem rec_aff (S : InsSet C C' verts O x y) {g : Nat} (gO : g ∈ O) (ag : Aff C x y g)
    (w u : Nat) :
    (w, u) ∈ (KK C' verts O).ent g ↔
      (w, u) ∈ (KK C verts O).ent g ∨
      (u ≠ g ∧ LocalBody C'.edge (C'.jungle.Anc g) g u ∧ ¬ LocalBody C.edge (C.jungle.Anc g) g u ∧
        C'.edge w u ∧ ¬ C.jungle.Anc g w) := by
  rw [rec_delta S gO]
  constructor
  · rintro (h | h | ⟨_, _, _, _, o⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd ag.1 o
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- An unaffected stage gains at most the new edge as a record, exactly when it contains `y`
but not `x`; its other records do not change. -/
theorem rec_unaff (S : InsSet C C' verts O x y) {g : Nat} (gO : g ∈ O) (nq : ¬ Aff C x y g)
    (w u : Nat) :
    (w, u) ∈ (KK C' verts O).ent g ↔
      (w, u) ∈ (KK C verts O).ent g ∨
      (w = x ∧ u = y ∧ y ≠ g ∧ LocalBody C.edge (C.jungle.Anc g) g y ∧ ¬ C.jungle.Anc g x) := by
  rw [rec_delta S gO]
  constructor
  · rintro (h | ⟨_, lb', lb, _⟩ | h)
    · exact Or.inl h
    · exact absurd ((S.unaff_body nq u).mp lb') lb
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- Records only grow. -/
theorem rec_mono (S : InsSet C C' verts O x y) {g : Nat} (gO : g ∈ O) {w u : Nat}
    (m : (w, u) ∈ (KK C verts O).ent g) : (w, u) ∈ (KK C' verts O).ent g :=
  (rec_delta S gO w u).mpr (Or.inl m)

/-- The irreducible type is preserved. -/
theorem typ_irr_mono (S : InsSet C C' verts O x y) {g : Nat} (gO : g ∈ O)
    (t : (KK C verts O).typ g = .irreducible) : (KK C' verts O).typ g = .irreducible := by
  have a := (types_counts_exact C verts S.edgeIn S.parentIn S.memO S.sort gO).1.mp t
  have b := (types_counts_exact C' verts S.edgeIn' S.parentIn' S.memO S.sort' gO).1.mpr
  apply b
  obtain ⟨⟨w, u⟩, m⟩ := List.exists_mem_of_ne_nil _ a
  exact List.ne_nil_of_mem (rec_mono S gO m)

/-- Reducible-or-irreducible (a nonempty body) is preserved. -/
theorem typ_loop_mono (S : InsSet C C' verts O x y) {g : Nat} (gO : g ∈ O)
    (t : (KK C verts O).typ g = .reducible ∨ (KK C verts O).typ g = .irreducible) :
    (KK C' verts O).typ g = .reducible ∨ (KK C' verts O).typ g = .irreducible := by
  have a := (types_counts_exact C verts S.edgeIn S.parentIn S.memO S.sort gO).2.1.mp t
  have b := (types_counts_exact C' verts S.edgeIn' S.parentIn' S.memO S.sort' gO).2.1.mpr
  obtain ⟨u, ug, lb⟩ := a
  exact b ⟨u, ug, S.lb_mono lb⟩

/-- The type-order clause of thm:o2o3/thm:o5o6 in full: types move only forward along
`NONHEADER`/`SELF` -> `REDUCIBLE` -> `IRREDUCIBLE`, never backward. Phrased as the two possible
regressions being impossible: `IRREDUCIBLE` can never fall to anything else, and `REDUCIBLE` can
never fall to `NONHEADER`/`SELF`. Together with `typ_irr_mono`/`typ_loop_mono` (the forward-closure
half) this is the complete order clause; no other transition is constrained. -/
theorem typ_order_no_regress (S : InsSet C C' verts O x y) {g : Nat} (gO : g ∈ O) :
    ¬ ((KK C verts O).typ g = .irreducible ∧
        ((KK C' verts O).typ g = .reducible ∨ (KK C' verts O).typ g = .self ∨
          (KK C' verts O).typ g = .nonheader)) ∧
      ¬ ((KK C verts O).typ g = .reducible ∧
        ((KK C' verts O).typ g = .self ∨ (KK C' verts O).typ g = .nonheader)) := by
  constructor
  · rintro ⟨before, after⟩
    have forward := typ_irr_mono S gO before
    rcases after with h | h | h <;> rw [forward] at h <;> simp_all
  · rintro ⟨before, after⟩
    have forward := typ_loop_mono S gO (Or.inl before)
    rcases after with h | h <;> rcases forward with f | f <;> rw [h] at f <;> simp_all

/-- O3 prefix: a stage on `y`'s chain that does not contain `x` keeps its body, gains exactly the
record `(x, y)`, and is irreducible afterwards. -/
theorem o3_prefix (S : InsSet C C' verts O x y) {g : Nat} (gO : g ∈ O) (yg : y ≠ g)
    (ly : LocalBody C.edge (C.jungle.Anc g) g y) (ox : ¬ C.jungle.Anc g x) :
    (∀ u, LocalBody C'.edge (C'.jungle.Anc g) g u ↔ LocalBody C.edge (C.jungle.Anc g) g u) ∧
    (∀ w u, (w, u) ∈ (KK C' verts O).ent g ↔
      ((w, u) ∈ (KK C verts O).ent g ∨ (w = x ∧ u = y))) ∧
    (KK C' verts O).typ g = .irreducible := by
  have nq : ¬ Aff C x y g := fun a => ox a.1
  refine ⟨fun u => S.unaff_body nq u, fun w u => ?_, ?_⟩
  · rw [rec_unaff S gO nq]
    constructor
    · rintro (h | ⟨a, b, _⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, b⟩
    · rintro (h | ⟨a, b⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, b, yg, ly, ox⟩
  · have m : (x, y) ∈ (KK C' verts O).ent g :=
      (rec_unaff S gO nq x y).mpr (Or.inr ⟨rfl, rfl, yg, ly, ox⟩)
    exact ((types_counts_exact C' verts S.edgeIn' S.parentIn' S.memO S.sort' gO).1.mpr
      (List.ne_nil_of_mem m))

end

end LNF.Irreducible
