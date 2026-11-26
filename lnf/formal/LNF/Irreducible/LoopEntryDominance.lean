module

public import LNF.Irreducible.DominanceLimits

public section

/-! What the re-entry records contribute to dominator recomputation (`irred:inline:dominance_limits`).

The paper's exploratory section says the records are "exactly the additional predecessors that
immediate-dominator recomputation must consult when a loop region is entered from outside its
subtree".  This module states and proves the mathematical content of that sentence, on the Nat-based
graphs of `DominanceLimits.lean`, for a loop region `R` with header `h`:

* `loop_entry_dominance`: a vertex `d` outside the region dominates the header iff it dominates the
  source of every edge entering the region from outside (the header's own external predecessors
  *and* the re-entry predecessors of the other region vertices);
* `loop_entry_dominance_split` writes that as the two families: header predecessors and re-entry
  records;
* `reentry_needed`: on a six-vertex witness the header's predecessors alone (`pred(h)`) give the
  wrong answer, and the re-entry record repairs it.

The hypotheses are exactly what the collapse gives a region (bodies lie in the header's subtree, every
body vertex reaches the header inside the region, the root is outside).  The region and the entry edges
are taken as the semantic objects of the paper's definition (`E_h(u)` = the predecessors of region
vertex `u` outside `T(h)`); that the executable record store equals them is invariant I3 (`inv:entries`)
and is not re-proved here. -/

set_option autoImplicit false

namespace LNF.Irreducible

/-- A path from `x` to `y` all of whose vertices lie in the region `R`. -/
inductive RegionPath (E : Nat → Nat → Prop) (R : Nat → Prop) : Nat → Nat → Prop
  | refl {x : Nat} : R x → RegionPath E R x x
  | step {x y z : Nat} : R x → E x y → RegionPath E R y z → RegionPath E R x z

theorem regionPath_start {E : Nat → Nat → Prop} {R : Nat → Prop} {x y : Nat}
    (p : RegionPath E R x y) : R x := by
  cases p with
  | refl h => exact h
  | step h _ _ => exact h

/-- `(f, e)` enters the region from outside: an edge into `R` whose source is not in `R`.  For
`e = h` it is a predecessor of the header; for `e ≠ h` it is a re-entry record `f ∈ E_h(e)`. -/
@[expose] def EntersRegion (E : Nat → Nat → Prop) (R : Nat → Prop) (f e : Nat) : Prop :=
  E f e ∧ R e ∧ ¬ R f

/-- Walking inside the region from a vertex reached while avoiding `d ∉ R` keeps avoiding `d`. -/
theorem avoid_region_path {E : Nat → Nat → Prop} {R : Nat → Prop} {d : Nat} (hd : ¬ R d)
    {x y : Nat} (hx : AvoidReach E d x) (p : RegionPath E R x y) : AvoidReach E d y := by
  induction p with
  | refl _ => exact hx
  | @step x' y' z' _ e p' ih =>
    refine ih (AvoidReach.step hx e ?_)
    intro h
    exact hd (h ▸ regionPath_start p')

/-- A path that avoids `d` and reaches the region from a root outside it has a first entry edge, whose
source is itself reached avoiding `d`. -/
theorem avoid_region_entry {E : Nat → Nat → Prop} {R : Nat → Prop} {d : Nat} (hroot : ¬ R 0)
    {y : Nat} (hy : R y) (h : AvoidReach E d y) :
    ∃ f e, EntersRegion E R f e ∧ AvoidReach E d f := by
  induction h with
  | root _ => exact absurd hy hroot
  | @step x y' hx ex _ ih =>
    by_cases hxR : R x
    · exact ih hxR
    · exact ⟨x, y', ⟨ex, hy, hxR⟩, hx⟩

/-- **Loop-entry dominance.**  Let `R` be a loop region with header `h` (root outside `R`, every region
vertex reaches `h` inside `R`).  A vertex `d ∉ R` dominates `h` iff it dominates the source of every edge
entering the region from outside. -/
theorem loop_entry_dominance {E : Nat → Nat → Prop} {R : Nat → Prop} {h d : Nat}
    (hroot : ¬ R 0) (hd : ¬ R d) (hh : R h) (hreach : ∀ b, R b → RegionPath E R b h) :
    Dominates E d h ↔ ∀ f e, EntersRegion E R f e → Dominates E d f := by
  constructor
  · intro dom f e ⟨ef, he, _⟩ hf
    refine dom (avoid_region_path hd (AvoidReach.step hf ef ?_) (hreach e he))
    intro eq
    exact hd (eq ▸ he)
  · intro all hav
    obtain ⟨f, e, ent, hf⟩ := avoid_region_entry hroot hh hav
    exact all f e ent hf

/-- The same statement as two families of predecessors: the header's external predecessors, and the
re-entry records at the other region vertices. -/
theorem loop_entry_dominance_split {E : Nat → Nat → Prop} {R : Nat → Prop} {h d : Nat}
    (hroot : ¬ R 0) (hd : ¬ R d) (hh : R h) (hreach : ∀ b, R b → RegionPath E R b h) :
    Dominates E d h ↔
      (∀ f, ¬ R f → E f h → Dominates E d f) ∧
      (∀ f e, e ≠ h → R e → ¬ R f → E f e → Dominates E d f) := by
  rw [loop_entry_dominance hroot hd hh hreach]
  constructor
  · intro all
    exact ⟨fun f hf ef => all f h ⟨ef, hh, hf⟩,
      fun f e _ he hf ef => all f e ⟨ef, he, hf⟩⟩
  · rintro ⟨hdr, rec⟩ f e ⟨ef, he, hf⟩
    by_cases eh : e = h
    · subst eh; exact hdr f hf ef
    · exact rec f e eh he hf ef

/-! ### Witness: the header's predecessors alone are not enough

Vertices `r = 0`, `p = 1`, `q = 2`, `a = 3`, `b = 4`; edges `r→p`, `r→q`, `p→a`, `q→b`, `a→b`, `b→a`.
The region is `{a, b}` with header `a`: `p` is the header's only external predecessor and `q ∈ E_a(b)` is
the re-entry record. -/

def recE (x y : Nat) : Prop :=
  (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 4) ∨ (x = 3 ∧ y = 4) ∨
    (x = 4 ∧ y = 3)

def recR (x : Nat) : Prop := x = 3 ∨ x = 4

theorem recR_reach : ∀ b, recR b → RegionPath recE recR b 3 := by
  intro b hb
  rcases hb with rfl | rfl
  · exact RegionPath.refl (Or.inl rfl)
  · exact RegionPath.step (Or.inr rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
      (RegionPath.refl (Or.inl rfl))

/-- `p` passes the header-predecessor test (its only external predecessor is `p` itself, and `p`
dominates `p`), yet `p` does not dominate the header: `r, q, b, a` avoids it.  The failing record is
`q`, which `p` does not dominate. -/
theorem reentry_needed :
    (∀ f, ¬ recR f → recE f 3 → Dominates recE 1 f) ∧
    ¬ Dominates recE 1 3 ∧ ¬ Dominates recE 1 2 := by
  have e02 : recE 0 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have e24 : recE 2 4 := Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have e43 : recE 4 3 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  have a2 : AvoidReach recE 1 2 :=
    AvoidReach.step (AvoidReach.root (by decide)) e02 (by decide)
  have a4 : AvoidReach recE 1 4 := AvoidReach.step a2 e24 (by decide)
  refine ⟨?_, fun h => h (AvoidReach.step a4 e43 (by decide)), fun h => h a2⟩
  intro f hf ef
  rcases ef with ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨hx, _⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨hx, _⟩
  · exact absurd hy (by omega)
  · exact absurd hy (by omega)
  · subst hx; exact fun h => avoid_ne h rfl
  · exact absurd hy (by omega)
  · exact absurd hy (by omega)
  · exact absurd (Or.inr hx) hf

/-- The witness satisfies the hypotheses of `loop_entry_dominance`, whose right side fails at the record
`(q, b)`, in agreement with `¬ Dominates recE 1 3`. -/
theorem reentry_instance : ¬ Dominates recE 1 3 ↔
    ¬ ∀ f e, EntersRegion recE recR f e → Dominates recE 1 f :=
  not_congr (loop_entry_dominance (by rintro (h | h) <;> omega) (by rintro (h | h) <;> omega)
    (Or.inl rfl) recR_reach)

end LNF.Irreducible
