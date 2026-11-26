module

public import SccReach.Basic.Digraph

/-! Paths: `Reaches G x y` holds if there is a path of length at least one from `x` to `y` (R12). -/

namespace SccReach

public section

namespace Digraph

variable {n : Nat}

/-- Paths of length `>= 1`: the transitive closure of the edge relation. -/
inductive Reaches (G : Digraph n) : Fin n → Fin n → Prop
  | edge {x y : Fin n} : G.Edge x y → Reaches G x y
  | tail {x y z : Fin n} : Reaches G x y → G.Edge y z → Reaches G x z

/-- Paths of length `>= 0`. -/
@[expose] def ReachesRefl (G : Digraph n) (x y : Fin n) : Prop := x = y ∨ G.Reaches x y

theorem Reaches.trans {G : Digraph n} {x y z : Fin n} (h1 : G.Reaches x y) (h2 : G.Reaches y z) :
    G.Reaches x z := by
  induction h2 with
  | edge e => exact h1.tail e
  | tail _ e ih => exact ih.tail e

theorem Reaches.trans_refl {G : Digraph n} {x y z : Fin n} (h1 : G.Reaches x y)
    (h2 : G.ReachesRefl y z) : G.Reaches x z := by
  rcases h2 with rfl | h2
  · exact h1
  · exact h1.trans h2

theorem ReachesRefl.trans_reaches {G : Digraph n} {x y z : Fin n} (h1 : G.ReachesRefl x y)
    (h2 : G.Reaches y z) : G.Reaches x z := by
  rcases h1 with rfl | h1
  · exact h2
  · exact h1.trans h2

theorem Reaches.head {G : Digraph n} {x y z : Fin n} (e : G.Edge x y) (h : G.Reaches y z) :
    G.Reaches x z :=
  (Reaches.edge e).trans h

theorem ReachesRefl.refl (G : Digraph n) (x : Fin n) : G.ReachesRefl x x := Or.inl rfl

theorem ReachesRefl.of_reaches {G : Digraph n} {x y : Fin n} (h : G.Reaches x y) : G.ReachesRefl x y :=
  Or.inr h

theorem ReachesRefl.trans {G : Digraph n} {x y z : Fin n} (h1 : G.ReachesRefl x y)
    (h2 : G.ReachesRefl y z) : G.ReachesRefl x z := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (h1.trans h2)

theorem ReachesRefl.tail {G : Digraph n} {x y z : Fin n} (h : G.ReachesRefl x y) (e : G.Edge y z) :
    G.Reaches x z := by
  rcases h with rfl | h
  · exact Reaches.edge e
  · exact h.tail e

theorem ReachesRefl.head {G : Digraph n} {x y z : Fin n} (e : G.Edge x y) (h : G.ReachesRefl y z) :
    G.Reaches x z := by
  rcases h with rfl | h
  · exact Reaches.edge e
  · exact Reaches.head e h

/-- A path of length `>= 1` is an edge followed by a path of length `>= 0`. -/
theorem reaches_iff_head {G : Digraph n} {x z : Fin n} :
    G.Reaches x z ↔ ∃ y, G.Edge x y ∧ G.ReachesRefl y z := by
  constructor
  · intro h
    induction h with
    | edge e => exact ⟨_, e, .refl G _⟩
    | tail _ e ih =>
      obtain ⟨y, hy, hr⟩ := ih
      exact ⟨y, hy, hr.trans (Or.inr (Reaches.edge e))⟩
  · rintro ⟨y, e, h⟩
    exact h.head e

/-- Reachability is monotone in the edge relation. -/
theorem Reaches.mono {G H : Digraph n} (h : ∀ x y, G.Edge x y → H.Edge x y) {x y : Fin n}
    (p : G.Reaches x y) : H.Reaches x y := by
  induction p with
  | edge e => exact Reaches.edge (h _ _ e)
  | tail _ e ih => exact ih.tail (h _ _ e)

theorem ReachesRefl.mono {G H : Digraph n} (h : ∀ x y, G.Edge x y → H.Edge x y) {x y : Fin n}
    (p : G.ReachesRefl x y) : H.ReachesRefl x y :=
  p.imp_right (Reaches.mono h)

/-- Paths in a graph with an inserted edge: either old paths, or a path through the new edge. -/
theorem reaches_insertEdge_iff (G : Digraph n) (a b x y : Fin n) :
    (G.insertEdge a b).Reaches x y ↔
      G.Reaches x y ∨ (G.ReachesRefl x a ∧ G.ReachesRefl b y) := by
  constructor
  · intro p
    induction p with
    | edge e =>
      rw [edge_insertEdge] at e
      rcases e with e | ⟨rfl, rfl⟩
      · exact Or.inl (Reaches.edge e)
      · exact Or.inr ⟨.refl G _, .refl G _⟩
    | @tail v w _ e ih =>
      rw [edge_insertEdge] at e
      rcases e with e | ⟨rfl, rfl⟩
      · rcases ih with h | ⟨h1, h2⟩
        · exact Or.inl (h.tail e)
        · exact Or.inr ⟨h1, h2.trans (Or.inr (Reaches.edge e))⟩
      · rcases ih with h | ⟨h1, h2⟩
        · exact Or.inr ⟨Or.inr h, .refl G _⟩
        · exact Or.inr ⟨h1, .refl G _⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact h.mono fun x y e => (edge_insertEdge G a b x y).2 (Or.inl e)
    · have e : (G.insertEdge a b).Edge a b := (edge_insertEdge G a b a b).2 (Or.inr ⟨rfl, rfl⟩)
      have m : ∀ x y, G.Edge x y → (G.insertEdge a b).Edge x y :=
        fun x y e => (edge_insertEdge G a b x y).2 (Or.inl e)
      exact ((h1.mono m).tail e).trans_refl (h2.mono m)

/-- Deleting an edge only removes paths. -/
theorem reaches_deleteEdge_mono (G : Digraph n) (a b : Fin n) {x y : Fin n}
    (p : (G.deleteEdge a b).Reaches x y) : G.Reaches x y :=
  p.mono fun x y e => ((edge_deleteEdge G a b x y).1 e).1

theorem reachesRefl_deleteEdge_mono (G : Digraph n) (a b : Fin n) {x y : Fin n}
    (p : (G.deleteEdge a b).ReachesRefl x y) : G.ReachesRefl x y :=
  p.imp_right (reaches_deleteEdge_mono G a b)

/-- A path of `G` either survives the deletion of `(a, b)` or is split at the deleted edge into paths of the smaller graph. -/
theorem reaches_deleteEdge_cases (G : Digraph n) (a b : Fin n) {x y : Fin n} (p : G.Reaches x y) :
    (G.deleteEdge a b).Reaches x y ∨
      ((G.deleteEdge a b).ReachesRefl x a ∧ (G.deleteEdge a b).ReachesRefl b y) := by
  induction p with
  | @edge v e =>
    by_cases h : x = a ∧ v = b
    · obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨.refl _ _, .refl _ _⟩
    · exact Or.inl (Reaches.edge ((edge_deleteEdge G a b _ _).2 ⟨e, h⟩))
  | @tail v w _ e ih =>
    by_cases h : v = a ∧ w = b
    · obtain ⟨rfl, rfl⟩ := h
      rcases ih with q | ⟨q1, _⟩
      · exact Or.inr ⟨Or.inr q, .refl _ _⟩
      · exact Or.inr ⟨q1, .refl _ _⟩
    · have e' : (G.deleteEdge a b).Edge v w := (edge_deleteEdge G a b _ _).2 ⟨e, h⟩
      rcases ih with q | ⟨q1, q2⟩
      · exact Or.inl (q.tail e')
      · exact Or.inr ⟨q1, q2.trans (Or.inr (Reaches.edge e'))⟩

/-- Reachability in `G` is reachability in `G` minus `(a, b)`, or a path through `(a, b)`. -/
theorem reaches_iff_deleteEdge (G : Digraph n) (a b x y : Fin n) (h : G.Edge a b) :
    G.Reaches x y ↔ (G.deleteEdge a b).Reaches x y ∨
      ((G.deleteEdge a b).ReachesRefl x a ∧ (G.deleteEdge a b).ReachesRefl b y) := by
  constructor
  · exact reaches_deleteEdge_cases G a b
  · rintro (p | ⟨h1, h2⟩)
    · exact reaches_deleteEdge_mono G a b p
    · exact ((reachesRefl_deleteEdge_mono G a b h1).tail h).trans_refl
        (reachesRefl_deleteEdge_mono G a b h2)

end Digraph

end

end SccReach
