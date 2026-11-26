module
public import K4Restriction

@[expose] public section

namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {Q : Type v}

def splitPortRelation (A : Q → Q → Prop) (p q : FlatPort Q) : Prop :=
  (p.2 = false ∧ q = (p.1, true)) ∨ (p.2 = true ∧ q.2 = false ∧ A p.1 q.1)

theorem flat_split_ports_no_k4_minor {A : Q → Q → Prop} {h : Q}
    (vertices : List Q) (complete : ∀ q, q ∈ vertices)
    (strong : Strong A) (flat : Acyclic (deleteVertex A h))
    (loopless : ∀ q, ¬ A q q) (everywhere : ∀ q, T1T2Collapse A q) :
    NoK4Minor (UndirectedSupport (splitPortRelation A)) := by
  let data := extractFlatGrammar vertices complete strong flat loopless everywhere
  let resolved := resolveTreeFocus data.tree vertices complete data.focus
  have equality := compile_extract_flat_grammar vertices complete strong flat loopless everywhere
  have free := flat_port_graph_no_k4_minor data vertices complete resolved
  have relation : FlatPortGraph data resolved = splitPortRelation A := by
    funext p q
    change ((p.2 = false ∧ q = (p.1, true)) ∨
      (p.2 = true ∧ q.2 = false ∧ compileFlatGrammar data vertices complete p.1 q.1)) = _
    rw [equality]
    rfl
  exact relation ▸ free

/-- Interface vertices are actual members of their quotient fibers.
Every inter-fiber arc uses the source exit and destination entry. -/
structure SeseInterface (E : V → V → Prop) (f : V → Q) where
  entry : Q → V
  exit : Q → V
  entryFiber : ∀ q, f (entry q) = q
  exitFiber : ∀ q, f (exit q) = q
  enters : ∀ x y, f x ≠ f y → E x y → y = entry (f y)
  exits : ∀ x y, f x ≠ f y → E x y → x = exit (f x)

def SeseInterface.terminal {E : V → V → Prop} {f : V → Q}
    (ports : SeseInterface E f) (x : V) : Prop :=
  x = ports.entry (f x) ∨ x = ports.exit (f x)

def SeseInterface.portVertex {E : V → V → Prop} {f : V → Q}
    (ports : SeseInterface E f) (p : FlatPort Q) : {x // ports.terminal x} := by
  cases p with
  | mk q side =>
    cases side with
    | false => exact ⟨ports.entry q, Or.inl (by rw [ports.entryFiber])⟩
    | true => exact ⟨ports.exit q, Or.inr (by rw [ports.exitFiber])⟩

theorem port_vertex_false {E : V → V → Prop} {f : V → Q}
    (ports : SeseInterface E f) (q : Q) :
    (ports.portVertex (q, false)).val = ports.entry q := rfl

theorem port_vertex_true {E : V → V → Prop} {f : V → Q}
    (ports : SeseInterface E f) (q : Q) :
    (ports.portVertex (q, true)).val = ports.exit q := rfl

theorem port_vertex_fiber {E : V → V → Prop} {f : V → Q}
    (ports : SeseInterface E f) (p : FlatPort Q) : f (ports.portVertex p).val = p.1 := by
  rcases p with ⟨q, side⟩
  cases side
  · exact ports.entryFiber q
  · exact ports.exitFiber q

theorem port_vertex_onto {E : V → V → Prop} {f : V → Q}
    (ports : SeseInterface E f) : ∀ x, ∃ p, ports.portVertex p = x := by
  intro x
  rcases x.property with first | second
  · exact ⟨(f x.val, false), Subtype.ext first.symm⟩
  · exact ⟨(f x.val, true), Subtype.ext second.symm⟩

theorem same_atom_port_edge {A : Q → Q → Prop} {p q : FlatPort Q}
    (same : p.1 = q.1) (different : p ≠ q) : UndirectedSupport (splitPortRelation A) p q := by
  rcases p with ⟨a, first⟩
  rcases q with ⟨b, second⟩
  dsimp at same
  subst b
  cases first <;> cases second
  · exact False.elim (different rfl)
  · exact ⟨different, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨different, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact False.elim (different rfl)

theorem port_vertex_connected_fibers {E : V → V → Prop} {f : V → Q}
    (ports : SeseInterface E f) (A : Q → Q → Prop) :
    StrongFibers (UndirectedSupport (splitPortRelation A)) ports.portVertex := by
  intro p q same
  by_cases equal : p = q
  · subst q
    exact .refl
  · have sameAtom : p.1 = q.1 := (port_vertex_fiber ports p).symm.trans
      ((congrArg (fun x => f x.val) same).trans (port_vertex_fiber ports q))
    exact reach_edge ⟨rfl, same.symm, same_atom_port_edge sameAtom equal⟩

end ReducibleFlow.Formal

