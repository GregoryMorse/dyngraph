module
public import SplitPorts
public import CliqueSubstitution

@[expose] public section

namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {Q : Type v}

def SeseInterface.boundary {E : V → V → Prop} {f : V → Q}
    (ports : SeseInterface E f) (q : Q) (x : V) : Prop :=
  x = ports.entry q ∨ x = ports.exit q

def SeseInterface.support {E : V → V → Prop} {f : V → Q}
    (ports : SeseInterface E f) (x y : V) : Prop :=
  UndirectedSupport E x y ∨
    (x ≠ y ∧ ∃ q, ports.boundary q x ∧ ports.boundary q y)

theorem sese_boundary_fiber {E : V → V → Prop} {f : V → Q}
    (ports : SeseInterface E f) {q : Q} {x : V} (member : ports.boundary q x) : f x = q := by
  rcases member with first | second
  · exact first ▸ ports.entryFiber q
  · exact second ▸ ports.exitFiber q

theorem sese_support_symmetric {E : V → V → Prop} {f : V → Q}
    (ports : SeseInterface E f) : ∀ x y, ports.support x y → ports.support y x := by
  intro x y edge
  rcases edge with old | ⟨different, q, first, second⟩
  · exact Or.inl (support_symmetric old)
  · exact Or.inr ⟨Ne.symm different, q, second, first⟩

theorem sese_support_gate {E : V → V → Prop} {f : V → Q}
    (ports : SeseInterface E f) (q : Q) {x y : V}
    (outside : f x ≠ q) (member : f y = q) (edge : ports.support x y) : ports.boundary q y := by
  rcases edge with ⟨_, old | reversed⟩ | ⟨_, t, first, second⟩
  · have different : f x ≠ f y := fun same => outside (same.trans member)
    exact Or.inl ((ports.enters x y different old).trans (congrArg ports.entry member))
  · have different : f y ≠ f x := fun same => outside (same.symm.trans member)
    exact Or.inr ((ports.exits y x different reversed).trans (congrArg ports.exit member))
  · have same := (sese_boundary_fiber ports first).trans (sese_boundary_fiber ports second).symm
    exact False.elim (outside (same.trans member))

theorem sese_support_clique {E : V → V → Prop} {f : V → Q}
    (ports : SeseInterface E f) (q : Q) {x y : V}
    (first : ports.boundary q x) (second : ports.boundary q y) (different : x ≠ y) :
    ports.support x y := Or.inr ⟨different, q, first, second⟩

theorem sese_support_terminal_edge {E : V → V → Prop} {f : V → Q}
    (ports : SeseInterface E f) {x y : {v // ports.terminal v}}
    (edge : ports.support x.val y.val) :
    quotientRelation (UndirectedSupport (splitPortRelation (quotientRelation E f)))
      ports.portVertex x y := by
  have different : x ≠ y := by
    intro same
    have values := congrArg Subtype.val same
    rcases edge with old | added
    · exact old.1 values
    · exact added.1 values
  have internal : f x.val = f y.val →
      quotientRelation (UndirectedSupport (splitPortRelation (quotientRelation E f)))
        ports.portVertex x y := by
    intro same
    obtain ⟨p, px⟩ := port_vertex_onto ports x
    obtain ⟨q, qy⟩ := port_vertex_onto ports y
    have sameAtom : p.1 = q.1 := (port_vertex_fiber ports p).symm.trans
      ((congrArg f (congrArg Subtype.val px)).trans
        (same.trans ((congrArg f (congrArg Subtype.val qy)).symm.trans (port_vertex_fiber ports q))))
    have pq : p ≠ q := fun equal => different (px.symm.trans ((congrArg ports.portVertex equal).trans qy))
    exact ⟨different, p, q, px, qy, same_atom_port_edge sameAtom pq⟩
  by_cases same : f x.val = f y.val
  · exact internal same
  · rcases edge with ⟨_, old | reversed⟩ | ⟨_, q, first, second⟩
    · have source := ports.exits x.val y.val same old
      have target := ports.enters x.val y.val same old
      refine ⟨different, (f x.val, true), (f y.val, false),
        Subtype.ext source.symm, Subtype.ext target.symm, ?_⟩
      exact ⟨by simp, Or.inl (Or.inr ⟨rfl, rfl, same, x.val, y.val, rfl, rfl, old⟩)⟩
    · have reversedNe := Ne.symm same
      have source := ports.exits y.val x.val reversedNe reversed
      have target := ports.enters y.val x.val reversedNe reversed
      refine ⟨different, (f x.val, false), (f y.val, true),
        Subtype.ext target.symm, Subtype.ext source.symm, ?_⟩
      exact ⟨by simp, Or.inr (Or.inr ⟨rfl, rfl, reversedNe, y.val, x.val, rfl, rfl, reversed⟩)⟩
    · exact False.elim (same ((sese_boundary_fiber ports first).trans (sese_boundary_fiber ports second).symm))

theorem sese_terminal_spine_no_k4_minor {E : V → V → Prop} {f : V → Q}
    (ports : SeseInterface E f)
    (portFree : NoK4Minor (UndirectedSupport (splitPortRelation (quotientRelation E f)))) :
    NoK4Minor (inside ports.support ports.terminal) := by
  have quotientFree := no_k4_minor_quotient ports.portVertex (port_vertex_onto ports)
    (port_vertex_connected_fibers ports (quotientRelation E f)) portFree
  apply no_k4_minor_inside
  exact no_k4_minor_mono (fun _ _ edge => sese_support_terminal_edge ports edge) quotientFree

/-- SESE substitution into a split-port spine excludes actual K4 minors.
Each cell is the actual fiber, augmented by its entry-exit boundary edge. -/
theorem sese_substitution_no_k4_minor {E : V → V → Prop} {f : V → Q}
    (ports : SeseInterface E f) (cells : List Q) (complete : ∀ q, q ∈ cells)
    (cellFree : ∀ q, NoK4Minor (inside ports.support (fun x => f x = q)))
    (portFree : NoK4Minor (UndirectedSupport (splitPortRelation (quotientRelation E f)))) :
    NoK4Minor (UndirectedSupport E) := by
  have spineFree := sese_terminal_spine_no_k4_minor ports portFree
  have free : NoK4Minor ports.support := by
    apply finite_clique_substitution_no_k4_minor cells (fun q x => f x = q) ports.boundary
      (sese_support_symmetric ports)
    · exact fun q _ _ _ outside member edge => sese_support_gate ports q outside member edge
    · exact fun q _ _ _ first second different => sese_support_clique ports q first second different
    · exact fun q _ => cellFree q
    · apply no_k4_minor_mono (free := spineFree)
      intro x y edge
      exact ⟨(edge.1 (f x) (complete (f x))).elim (fun impossible => False.elim (impossible rfl)) id,
        (edge.2.1 (f y) (complete (f y))).elim (fun impossible => False.elim (impossible rfl)) id,
        edge.2.2⟩
  exact no_k4_minor_mono (fun _ _ edge => Or.inl edge) free

end ReducibleFlow.Formal

