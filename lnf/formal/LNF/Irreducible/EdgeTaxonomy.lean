module

public import LNF.Irreducible.CollapseStages

public section

/-! The interval edge taxonomy of a DFS jungle (`irred:inline:finite_graph`): classified against the
jungle's preorder/postorder intervals, every real edge `(u,v)` is a self edge, a descendant edge
(tree or forward), a back edge, or a cross edge entering a subtree that finished earlier; the
absence of forward-cross edges is the DFS-likeness of the jungle. -/

set_option autoImplicit false

namespace LNF.Irreducible

/-- The classes of an edge `(u,v)` against the intervals. -/
inductive EdgeClass (G : Flow) (u v : Nat) : Prop
  | self : u = v → EdgeClass G u v
  | down : u ≠ v → G.anc u v = true → EdgeClass G u v
  | back : u ≠ v → G.anc v u = true → EdgeClass G u v
  | cross : G.post v < G.pre u → EdgeClass G u v

/-- Every edge of a flow with laminar intervals and no forward-cross edge is classified. -/
theorem edge_taxonomy (G : Flow) (good : G.Good) (valid : G.ValidDfs) {u v : Nat}
    (e : G.edge u v = true) : EdgeClass G u v := by
  obtain ⟨uv, vv⟩ := good.edgeVerts u v e
  by_cases h : u = v
  · exact EdgeClass.self h
  · rcases good.laminar u uv v vv with a | a | a | a
    · exact EdgeClass.down h a
    · exact EdgeClass.back h a
    · exact absurd a (valid.2.1 u uv v vv e)
    · exact EdgeClass.cross a

/-- The classes are exclusive: a descendant edge is never a cross edge. -/
theorem down_not_cross (G : Flow) (good : G.Good) {u v : Nat} (uv : u ∈ G.verts)
    (vv : v ∈ G.verts) (a : G.anc u v = true) : ¬ G.post v < G.pre u := by
  rw [Flow.anc_iff] at a
  have := good.valid v vv
  have := good.valid u uv
  omega

end LNF.Irreducible
