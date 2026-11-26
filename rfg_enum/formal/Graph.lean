module

@[expose] public section
/-!
Finite-flow-graph foundations for the enumeration manuscript.

This file is deliberately polymorphic in the vertex type.  Finiteness is
needed for counting, but not for the reachability and entry arguments below.
Every theorem below is proved by Lean's kernel.
-/

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- A directed walk, including the empty walk. -/
inductive Reach (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c

theorem reach_trans {E : V → V → Prop} {a b c : V}
    (hab : Reach E a b) (hbc : Reach E b c) : Reach E a c := by
  induction hbc with
  | refl => exact hab
  | tail h edge ih => exact Reach.tail ih edge

theorem reach_edge {E : V → V → Prop} {a b : V} (e : E a b) :
    Reach E a b := Reach.tail Reach.refl e

theorem reach_mono {E F : V → V → Prop} {a b : V}
    (incl : ∀ u v, E u v → F u v) (h : Reach E a b) : Reach F a b := by
  induction h with
  | refl => exact Reach.refl
  | @tail p q hp edge ih => exact Reach.tail ih (incl p q edge)

/-- Reversing every edge reverses directed reachability. -/
theorem reach_reverse {E : V → V → Prop} {a b : V}
    (h : Reach E a b) : Reach (fun x y => E y x) b a := by
  induction h with
  | refl => exact Reach.refl
  | tail h edge ih =>
      exact reach_trans (reach_edge edge) ih

def Strong (E : V → V → Prop) : Prop := ∀ a b, Reach E a b

theorem strong_reverse {E : V → V → Prop} :
    Strong E ↔ Strong (fun a b => E b a) := by
  constructor
  · intro h a b
    exact reach_reverse (h b a)
  · intro h a b
    exact reach_reverse (E := fun x y => E y x) (h b a)

/-- Delete self-loops without changing any other arc. -/
def withoutLoops (E : V → V → Prop) (a b : V) : Prop :=
  a ≠ b ∧ E a b

theorem reach_withoutLoops {E : V → V → Prop} {a b : V} :
    Reach (withoutLoops E) a b ↔ Reach E a b := by
  constructor
  · intro h
    exact reach_mono (fun _ _ edge => edge.2) h
  · intro h
    induction h with
    | refl => exact Reach.refl
    | @tail p q hp edge ih =>
        by_cases heq : p = q
        · subst q
          exact ih
        · exact Reach.tail ih ⟨heq, edge⟩

theorem strong_withoutLoops {E : V → V → Prop} :
    Strong (withoutLoops E) ↔ Strong E := by
  constructor
  · intro h a b
    exact reach_withoutLoops.mp (h a b)
  · intro h a b
    exact reach_withoutLoops.mpr (h a b)

/-- Vertices belong to the same (maximal) strongly connected class. -/
def SameSCC (E : V → V → Prop) (a b : V) : Prop :=
  Reach E a b ∧ Reach E b a

theorem sameSCC_refl (E : V → V → Prop) (a : V) : SameSCC E a a :=
  ⟨Reach.refl, Reach.refl⟩

theorem sameSCC_symm {E : V → V → Prop} {a b : V}
    (h : SameSCC E a b) : SameSCC E b a := ⟨h.2, h.1⟩

theorem sameSCC_trans {E : V → V → Prop} {a b c : V}
    (hab : SameSCC E a b) (hbc : SameSCC E b c) : SameSCC E a c :=
  ⟨reach_trans hab.1 hbc.1, reach_trans hbc.2 hab.2⟩

/-- Delete a vertex and every incident arc. -/
def deleteVertex (E : V → V → Prop) (x : V) (a b : V) : Prop :=
  a ≠ x ∧ b ≠ x ∧ E a b

/-- Induce the directed relation on a set of vertices. -/
def inside (E : V → V → Prop) (S : V → Prop) (a b : V) : Prop :=
  S a ∧ S b ∧ E a b

/-- The first edge crossing into `S` exists on every walk from outside. -/
theorem first_entry {E : V → V → Prop} {S : V → Prop} {a b : V}
    (h : Reach E a b) (ha : ¬ S a) :
    S b → ∃ u v, ¬ S u ∧ S v ∧ E u v ∧ Reach E a u := by
  induction h with
  | refl =>
      intro hb
      exact False.elim (ha hb)
  | @tail p q hp edge ih =>
      intro hq
      by_cases hps : S p
      · exact ih hps
      · exact ⟨p, q, hps, hq, edge, hp⟩

/-- If every edge entering `S` hits `x`, deletion of `x` prevents entry. -/
theorem outside_stays_outside {E : V → V → Prop} {S : V → Prop}
    {x a b : V}
    (entry : ∀ u v, ¬ S u → S v → E u v → v = x)
    (h : Reach (deleteVertex E x) a b) (ha : ¬ S a) : ¬ S b := by
  induction h with
  | refl => exact ha
  | @tail p q hp edge ih =>
      intro hq
      have eq := entry p q ih hq edge.2.2
      exact edge.2.1 eq

/-- More strongly, a walk avoiding the common entry cannot leave and
    re-enter `S`: any two endpoints in `S` are joined within `S`. -/
theorem path_confined {E : V → V → Prop} {S : V → Prop}
    {x a b : V}
    (entry : ∀ u v, ¬ S u → S v → E u v → v = x)
    (h : Reach (deleteVertex E x) a b) (hb : S b) :
    Reach (inside (deleteVertex E x) S) a b := by
  induction h with
  | refl => exact Reach.refl
  | @tail p q hp edge ih =>
      by_cases hps : S p
      · exact Reach.tail (ih hps) ⟨hps, hb, edge⟩
      · have eq := entry p q hps hb edge.2.2
        exact False.elim (edge.2.1 eq)

/-- This is the SCC-containment step needed by the sufficiency direction
    of the manuscript's SEM theorem: SCC connectivity in `D-x` cannot use
    an excursion outside a region with unique entry `x`. -/
theorem scc_confined {E : V → V → Prop} {S : V → Prop}
    {x a b : V}
    (entry : ∀ u v, ¬ S u → S v → E u v → v = x)
    (ha : S a) (hb : S b)
    (h : SameSCC (deleteVertex E x) a b) :
    SameSCC (inside (deleteVertex E x) S) a b :=
  ⟨path_confined entry h.1 hb, path_confined entry h.2 ha⟩

/-- The exact SCC-class identity behind the recursive step of SEM.
    Once a region has only one possible entry target `x`, deleting `x`
    cannot enlarge any SCC that remains inside the region. -/
theorem scc_class_exact {E : V → V → Prop} {S : V → Prop}
    {x a b : V}
    (entry : ∀ u v, ¬ S u → S v → E u v → v = x)
    (ha : S a) :
    SameSCC (deleteVertex E x) a b ↔
      S b ∧ SameSCC (inside (deleteVertex E x) S) a b := by
  constructor
  · intro h
    have hb : S b := by
      by_cases hs : S b
      · exact hs
      · exact False.elim ((outside_stays_outside entry h.2 hs) ha)
    exact ⟨hb, scc_confined entry ha hb h⟩
  · intro ⟨_, h⟩
    exact ⟨reach_mono (fun _ _ edge => edge.2.2) h.1,
      reach_mono (fun _ _ edge => edge.2.2) h.2⟩

/-- An edge entering an SCC of `D-h` cannot come from a vertex that the
    SCC can reach in `D-h`; otherwise its source is in that same SCC.
    This is the maximality argument in the manuscript's unique-entry lemma. -/
theorem scc_entry_source_unreachable {E : V → V → Prop}
    {h t u v : V}
    (outside : ¬ SameSCC (deleteVertex E h) t u)
    (insideSCC : SameSCC (deleteVertex E h) t v)
    (hu : u ≠ h) (hv : v ≠ h) (edge : E u v) :
    ¬ Reach (deleteVertex E h) t u := by
  intro path
  have u_to_v : Reach (deleteVertex E h) u v :=
    reach_edge ⟨hu, hv, edge⟩
  have u_to_t := reach_trans u_to_v insideSCC.2
  exact outside ⟨path, u_to_t⟩

/-- The path-based dominator predicate expressed by deletion. The root and
    target dominate themselves; otherwise domination means that deleting
    `x` removes all root-to-target walks. -/
def Dominates (E : V → V → Prop) (root x target : V) : Prop :=
  x = root ∨ x = target ∨ ¬ Reach (deleteVertex E x) root target

/-- A common entry vertex dominates the entire region from every root
    outside that region.  This is the forward path argument used by the
    unique-entry lemma in the paper. -/
theorem common_entry_dominates {E : V → V → Prop} {S : V → Prop}
    {root x target : V}
    (entry : ∀ u v, ¬ S u → S v → E u v → v = x)
    (hr : ¬ S root) (ht : S target) :
    Dominates E root x target := by
  right
  right
  intro h
  obtain ⟨u, v, hu, hv, edge, _⟩ := first_entry h hr ht
  have eq := entry u v hu hv edge.2.2
  exact edge.2.1 eq

end ReducibleFlow.Formal

