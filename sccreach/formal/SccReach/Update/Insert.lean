module

public import SccReach.Spec.Offline

/-! Graph theory of edge insertion (R16): everything Algorithm 1 relies on, independent of the algorithm.
Throughout `G' = G.insertEdge a b`. -/

namespace SccReach

public section

namespace Digraph

variable {n : Nat}

/-- The vertices on a path from `b` to `a` (paths of length `>= 0`): the new component after a merging insertion. -/
@[expose] def mergeSet (G : Digraph n) (a b : Fin n) : VSet n :=
  VSet.ofPred fun w => G.ReachesRefl b w ∧ G.ReachesRefl w a

/-- Self-loop insertion: the only new pair is `(a, a)` (ALG-7). -/
theorem reaches_insert_loop (G : Digraph n) (a u v : Fin n) :
    (G.insertEdge a a).Reaches u v ↔ G.Reaches u v ∨ (u = a ∧ v = a) := by
  rw [reaches_insertEdge_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · rcases h1 with rfl | h1
      · rcases h2 with rfl | h2
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl h2
      · exact Or.inl (h1.trans_refl h2)
  · rintro (h | ⟨rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨.refl G _, .refl G _⟩

/-- A self-loop at a vertex that already lies on a cycle changes no reachability. -/
theorem reaches_insert_loop_of_nontrivial (G : Digraph n) {a : Fin n} (h : G.Reaches a a) (u v : Fin n) :
    (G.insertEdge a a).Reaches u v ↔ G.Reaches u v := by
  rw [reaches_insert_loop]
  constructor
  · rintro (p | ⟨rfl, rfl⟩)
    · exact p
    · exact h
  · exact Or.inl

/-- Insertion of an edge between two vertices of one SCC changes no reachability (ALG-6, case (i)). -/
theorem reaches_insert_sameSCC (G : Digraph n) {a b : Fin n} (hab : a ≠ b) (h : G.SameSCC a b) (u v : Fin n) :
    (G.insertEdge a b).Reaches u v ↔ G.Reaches u v := by
  have hr : G.Reaches a b := by
    rcases h with rfl | ⟨h1, _⟩
    · exact absurd rfl hab
    · exact h1
  rw [reaches_insertEdge_iff]
  constructor
  · rintro (p | ⟨h1, h2⟩)
    · exact p
    · exact (h1.trans_reaches hr).trans_refl h2
  · exact Or.inl

/-- Insertion of an edge `(a, b)` such that `b` does not reach `a` (and `a ≠ b`) leaves the SCC partition unchanged
(ALG-6, case (ii)). -/
theorem sameSCC_insert_of_not_reaches (G : Digraph n) {a b : Fin n} (hab : a ≠ b) (hba : ¬ G.Reaches b a)
    (u v : Fin n) : (G.insertEdge a b).SameSCC u v ↔ G.SameSCC u v := by
  have no : ¬ G.ReachesRefl b a := by
    rintro (e | e)
    · exact hab e.symm
    · exact hba e
  constructor
  · rintro (rfl | ⟨p, q⟩)
    · exact Or.inl rfl
    · rw [reaches_insertEdge_iff] at p q
      right
      rcases p with p | ⟨pa, pb⟩
      · rcases q with q | ⟨qa, qb⟩
        · exact ⟨p, q⟩
        · exact (no ((qb.trans (ReachesRefl.of_reaches p)).trans qa)).elim
      · rcases q with q | ⟨qa, qb⟩
        · exact (no ((pb.trans (ReachesRefl.of_reaches q)).trans pa)).elim
        · exact (no (pb.trans qa)).elim
  · intro h
    exact h.imp_right fun ⟨p, q⟩ =>
      ⟨p.mono fun x y e => (edge_insertEdge G a b x y).2 (Or.inl e),
       q.mono fun x y e => (edge_insertEdge G a b x y).2 (Or.inl e)⟩

/-- Merging insertion: when `b` reaches `a`, the SCCs of `G + (a, b)` are the old ones, except that all vertices on a path
from `b` to `a` form one component (ALG-8, ALG-9). -/
theorem sameSCC_insert_merge (G : Digraph n) {a b : Fin n} (hba : G.Reaches b a) (u v : Fin n) :
    (G.insertEdge a b).SameSCC u v ↔ G.SameSCC u v ∨ (u ∈ G.mergeSet a b ∧ v ∈ G.mergeSet a b) := by
  constructor
  · rintro (rfl | ⟨p, q⟩)
    · exact Or.inl (sameSCC_refl G _)
    · rw [reaches_insertEdge_iff] at p q
      rcases p with p | ⟨pa, pb⟩
      · rcases q with q | ⟨qa, qb⟩
        · exact Or.inl (Or.inr ⟨p, q⟩)
        · exact Or.inr ⟨⟨qb, (ReachesRefl.of_reaches p).trans qa⟩, ⟨qb.trans (ReachesRefl.of_reaches p), qa⟩⟩
      · rcases q with q | ⟨qa, qb⟩
        · exact Or.inr ⟨⟨pb.trans (ReachesRefl.of_reaches q), pa⟩, ⟨pb, (ReachesRefl.of_reaches q).trans pa⟩⟩
        · exact Or.inr ⟨⟨qb, pa⟩, ⟨pb, qa⟩⟩
  · rintro (h | ⟨⟨u1, u2⟩, ⟨v1, v2⟩⟩)
    · exact h.imp_right fun ⟨p, q⟩ =>
        ⟨p.mono fun x y e => (edge_insertEdge G a b x y).2 (Or.inl e),
         q.mono fun x y e => (edge_insertEdge G a b x y).2 (Or.inl e)⟩
    · have step : ∀ s t : Fin n, G.ReachesRefl s a → G.ReachesRefl b t → (G.insertEdge a b).Reaches s t := by
        intro s t h1 h2
        rw [reaches_insertEdge_iff]
        exact Or.inr ⟨h1, h2⟩
      exact Or.inr ⟨step u v u2 v1, step v u v2 u1⟩

/-- Case classification of an insertion (ALG-6): loop, inside an SCC, merge, or no merge. -/
theorem insert_cases (G : Digraph n) (a b : Fin n) :
    a = b ∨ (a ≠ b ∧ G.SameSCC a b) ∨ (a ≠ b ∧ ¬ G.SameSCC a b ∧ G.Reaches b a) ∨
      (a ≠ b ∧ ¬ G.Reaches b a) := by
  by_cases h1 : a = b
  · exact Or.inl h1
  · by_cases h2 : G.SameSCC a b
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · by_cases h3 : G.Reaches b a
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h3⟩))

end Digraph

end

end SccReach
