module

public import SccReach.Basic.VSet

/-! Digraphs over `Fin n` as successor sets (R12). Self-loops are allowed; edges are a set (no multi-edges). -/

namespace SccReach

public section

open Classical

/-- A digraph on the vertices `Fin n`: the set of successors of every vertex. -/
@[expose] def Digraph (n : Nat) : Type := Fin n → VSet n

namespace Digraph

variable {n : Nat}

/-- `(x, y)` is an edge. -/
@[expose] def Edge (G : Digraph n) (x y : Fin n) : Prop := y ∈ G x

/-- The graph without edges. -/
@[expose] def empty : Digraph n := fun _ => ∅

/-- Insert the edge `(a, b)`. -/
@[expose] def insertEdge (G : Digraph n) (a b : Fin n) : Digraph n :=
  fun x => if x = a then G x ∪ {b} else G x

/-- Delete the edge `(a, b)`. -/
@[expose] def deleteEdge (G : Digraph n) (a b : Fin n) : Digraph n :=
  fun x => if x = a then G x \ {b} else G x

/-- Successors of `x`. -/
@[expose] def succ (G : Digraph n) (x : Fin n) : VSet n := G x

/-- Predecessors of `y`. -/
@[expose] def pred (G : Digraph n) (y : Fin n) : VSet n := fun x => Edge G x y

/-- The subgraph induced by `S` (vertices outside `S` become isolated, the universe is unchanged). -/
@[expose] def subGraph (G : Digraph n) (S : VSet n) : Digraph n :=
  fun x => if x ∈ S then G x ∩ S else ∅

/-- Number of edges. -/
@[expose] noncomputable def edgeCount (G : Digraph n) : Nat :=
  ((List.finRange n).map fun x => (G x).card).sum

@[simp] theorem edge_empty (x y : Fin n) : Edge (empty : Digraph n) x y ↔ False := Iff.rfl

theorem edge_insertEdge (G : Digraph n) (a b x y : Fin n) :
    Edge (G.insertEdge a b) x y ↔ Edge G x y ∨ (x = a ∧ y = b) := by
  unfold Edge insertEdge
  by_cases h : x = a <;> simp [h]

theorem edge_deleteEdge (G : Digraph n) (a b x y : Fin n) :
    Edge (G.deleteEdge a b) x y ↔ Edge G x y ∧ ¬ (x = a ∧ y = b) := by
  unfold Edge deleteEdge
  by_cases h : x = a <;> simp [h]

theorem edge_subGraph (G : Digraph n) (S : VSet n) (x y : Fin n) :
    Edge (G.subGraph S) x y ↔ Edge G x y ∧ x ∈ S ∧ y ∈ S := by
  unfold Edge subGraph
  by_cases h : x ∈ S <;> simp [h, and_comm]

@[simp] theorem mem_pred (G : Digraph n) (x y : Fin n) : x ∈ G.pred y ↔ Edge G x y := Iff.rfl
@[simp] theorem mem_succ (G : Digraph n) (x y : Fin n) : y ∈ G.succ x ↔ Edge G x y := Iff.rfl

/-- Two digraphs with the same edges are equal. -/
@[ext] theorem ext {G H : Digraph n} (h : ∀ x y, Edge G x y ↔ Edge H x y) : G = H :=
  funext fun x => VSet.ext fun y => h x y

theorem insertEdge_deleteEdge_of_edge {G : Digraph n} {a b : Fin n} (h : Edge G a b) :
    (G.deleteEdge a b).insertEdge a b = G := by
  ext x y
  rw [edge_insertEdge, edge_deleteEdge]
  constructor
  · rintro (⟨h1, _⟩ | ⟨rfl, rfl⟩)
    · exact h1
    · exact h
  · intro hxy
    by_cases hh : x = a ∧ y = b
    · exact Or.inr hh
    · exact Or.inl ⟨hxy, hh⟩

theorem deleteEdge_insertEdge_of_not_edge {G : Digraph n} {a b : Fin n} (h : ¬ Edge G a b) :
    (G.insertEdge a b).deleteEdge a b = G := by
  ext x y
  rw [edge_deleteEdge, edge_insertEdge]
  constructor
  · rintro ⟨h1 | ⟨rfl, rfl⟩, h2⟩
    · exact h1
    · exact absurd ⟨rfl, rfl⟩ h2
  · intro hxy
    refine ⟨Or.inl hxy, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact h hxy

theorem edgeCount_le_sq (G : Digraph n) : G.edgeCount ≤ n * n := by
  unfold edgeCount
  have h : ∀ l : List (Fin n), (l.map fun x => (G x).card).sum ≤ l.length * n := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := VSet.card_le (G a)
      rw [Nat.succ_mul]; omega
  have := h (List.finRange n)
  simpa using this

end Digraph

end

end SccReach
