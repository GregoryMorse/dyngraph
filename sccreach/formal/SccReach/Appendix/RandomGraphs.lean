module

public import SccReach.Basic.SCC
public import SccReach.Basic.DAG

/-! Appendix C, random graph generation (R42; APC-2, APC-3, APC-5; E25). A digraph with more than `n (n - 1) / 2` edges has a
non-trivial SCC; rootedness survives the reverse-order deletion of the random edges, which passes only through the prefix graphs. -/

namespace SccReach.Appendix

public section

open Classical SccReach

namespace RandomGraphs

variable {n : Nat}

/-- **APC-2.** More than `n (n - 1) / 2` distinct edges force a vertex on a cycle (a self-loop counts). -/
theorem many_edges_has_nontrivial (G : Digraph n) (h : n * (n - 1) < 2 * G.edgeCount) : ∃ v, G.Reaches v v := by
  apply Classical.byContradiction
  intro hc
  have := Digraph.dag_edgeCount_le G (fun v hv => hc ⟨v, hv⟩)
  omega

/-- **APC-2 / E25.** The count `n^2 / 2` of the random generator exceeds `n (n - 1) / 2` as soon as `n >= 2`. -/
theorem half_square_gt (hn : 2 ≤ n) : n * (n - 1) < 2 * (n * n / 2) := by
  have h1 : n * (n - 1) + n = n * n := by
    cases n with
    | zero => omega
    | succ k => simp [Nat.mul_add, Nat.mul_one]
  omega

/-- **APC-2 / E25.** A graph with at least `n^2 / 2` distinct edges (`n >= 2`) has a non-trivial SCC. -/
theorem random_graph_nontrivial (G : Digraph n) (hn : 2 ≤ n) (h : n * n / 2 ≤ G.edgeCount) : ∃ v, G.Reaches v v :=
  many_edges_has_nontrivial G (by have := half_square_gt hn; omega)

/-- **APC-5.** A graph is connected (rooted) when some node reaches every node. -/
@[expose] def Rooted (G : Digraph n) (r : Fin n) : Prop := ∀ v, G.ReachesRefl r v

@[expose] def Connected (G : Digraph n) : Prop := ∃ r, Rooted G r

theorem connected_iff (G : Digraph n) : Connected G ↔ ∃ r, ∀ v, v ≠ r → G.Reaches r v := by
  constructor
  · rintro ⟨r, h⟩
    refine ⟨r, fun v hv => ?_⟩
    rcases h v with e | p
    · exact absurd e.symm hv
    · exact p
  · rintro ⟨r, h⟩
    refine ⟨r, fun v => ?_⟩
    by_cases e : v = r
    · exact Or.inl e.symm
    · exact Or.inr (h v e)

theorem rooted_mono {G H : Digraph n} (hle : ∀ x y, G.Edge x y → H.Edge x y) {r : Fin n} (h : Rooted G r) :
    Rooted H r := fun v => (h v).mono hle

/-- Build a graph by inserting the edges in order. -/
@[expose] def build (G : Digraph n) (es : List (Fin n × Fin n)) : Digraph n :=
  es.foldl (fun H e => H.insertEdge e.1 e.2) G

theorem build_ge (G : Digraph n) (es : List (Fin n × Fin n)) : ∀ x y, G.Edge x y → (build G es).Edge x y := by
  induction es generalizing G with
  | nil => exact fun _ _ e => e
  | cons e es ih =>
    intro x y h
    exact ih _ x y ((Digraph.edge_insertEdge G e.1 e.2 x y).2 (Or.inl h))

/-- **APC-3.** Every prefix graph of the random edges is rooted as soon as the starting graph is, so the reverse-order deletion
(whose intermediate graphs are exactly the prefix graphs) keeps the graph rooted. -/
theorem reverse_deletion_prefix_rooted (G0 : Digraph n) (es : List (Fin n × Fin n)) {r : Fin n} (h : Rooted G0 r)
    (k : Nat) : Rooted (build G0 (es.take k)) r :=
  rooted_mono (build_ge G0 _) h

/-- **APC-3.** Deleting the last inserted edge from a prefix graph gives the previous prefix graph, provided the edge was new. -/
theorem reverse_deletion_step (G0 : Digraph n) (es : List (Fin n × Fin n)) (k : Nat) (hk : k < es.length)
    (hnew : ¬ (build G0 (es.take k)).Edge (es[k]'hk).1 (es[k]'hk).2) :
    (build G0 (es.take (k + 1))).deleteEdge (es[k]'hk).1 (es[k]'hk).2 = build G0 (es.take k) := by
  have e : es.take (k + 1) = es.take k ++ [es[k]'hk] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk]
    rfl
  rw [e]
  unfold build
  rw [List.foldl_append]
  exact Digraph.deleteEdge_insertEdge_of_not_edge hnew

end RandomGraphs

end

end SccReach.Appendix
