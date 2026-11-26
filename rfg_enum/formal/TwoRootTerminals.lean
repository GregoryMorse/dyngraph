module
public import FiniteCounting
public import Reduction
public import ProductCounting
public import FocusRootBit

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def AtLeastTwoPredecessors (E : V → V → Prop) (v : V) : Prop :=
  ∃ p q, E p v ∧ E q v ∧ p ≠ q

def ExactlyOnePredecessor (E : V → V → Prop) (v : V) : Prop :=
  ∃ p, E p v ∧ ∀ q, E q v → q = p

/-- The actual two-protected-root terminal class from the manuscript:
strong, loopless, reducible at both marks, with at least two distinct
incoming neighbours at every unmarked vertex. No fan decomposition,
all-root validity or degree upper bound is built into the definition. -/
structure TwoRootTerminal (E : V → V → Prop) (a b : V) : Prop where
  distinct : a ≠ b
  loopless : Loopless E
  strong : Strong E
  atFirst : T1T2Collapse E a
  atSecond : T1T2Collapse E b
  ordinary : ∀ v, v ≠ a → v ≠ b → AtLeastTwoPredecessors E v

theorem unique_predecessor_exactly_one {E : V → V → Prop} {p v : V}
    (loopless : Loopless E) (unique : UniquePredecessor E p v) : ExactlyOnePredecessor E v := by
  refine ⟨p, unique.1, ?_⟩
  intro q edge
  rcases unique.2.2 q edge with same | loop
  · exact same
  · exact False.elim (loopless v (loop ▸ edge))

theorem exactly_one_not_two_predecessors {E : V → V → Prop} {v : V}
    (one : ExactlyOnePredecessor E v) : ¬ AtLeastTwoPredecessors E v := by
  intro ⟨p, q, pEdge, qEdge, different⟩
  obtain ⟨root, _, only⟩ := one
  exact different ((only p pEdge).trans (only q qEdge).symm)

theorem two_root_terminal_eligible_mark {E : V → V → Prop} {a b p v : V}
    (terminal : TwoRootTerminal E a b) (unique : UniquePredecessor E p v) : v = a ∨ v = b := by
  classical
  by_cases first : v = a
  · exact Or.inl first
  · by_cases second : v = b
    · exact Or.inr second
    · exact False.elim (exactly_one_not_two_predecessors
        (unique_predecessor_exactly_one terminal.loopless unique) (terminal.ordinary v first second))

/-- Literal T1/T2 reducibility supplies an initially eligible vertex.
Terminality forces it to be the other protected mark. -/
theorem two_root_terminal_mark_predecessors (vertices : FiniteListing V)
    {E : V → V → Prop} {a b : V} (terminal : TwoRootTerminal E a b) :
    ExactlyOnePredecessor E a ∧ ExactlyOnePredecessor E b := by
  obtain ⟨p, v, notFirst, unique⟩ := finite_hu_eligible vertices.elements vertices.complete
    (terminal.strong a) (collapse_hu terminal.atFirst) ⟨b, Ne.symm terminal.distinct⟩
  have atB : v = b := (two_root_terminal_eligible_mark terminal unique).resolve_left notFirst
  have second := atB ▸ unique_predecessor_exactly_one terminal.loopless unique
  obtain ⟨q, w, notSecond, otherUnique⟩ := finite_hu_eligible vertices.elements vertices.complete
    (terminal.strong b) (collapse_hu terminal.atSecond) ⟨a, terminal.distinct⟩
  have atA : w = a := (two_root_terminal_eligible_mark terminal otherUnique).resolve_right notSecond
  exact ⟨atA ▸ unique_predecessor_exactly_one terminal.loopless otherUnique, second⟩

noncomputable def incomingVertexListing (vertices : FiniteListing V) (E : V → V → Prop) (v : V) :
    FiniteListing {p : V // E p v} := subtypeListing vertices _

theorem exactly_one_predecessor_count (vertices : FiniteListing V)
    {E : V → V → Prop} {v : V} (one : ExactlyOnePredecessor E v) :
    finiteCardinality ⟨incomingVertexListing vertices E v⟩ = 1 := by
  obtain ⟨p, edge, only⟩ := one
  have count := cardinality_bijection ⟨incomingVertexListing vertices E v⟩ ⟨unitListing⟩
    (fun _ => ()) (fun _ => (⟨p, edge⟩ : {q : V // E q v}))
    (fun q => Subtype.ext (only q.val q.property).symm) (fun value => by cases value; rfl)
  exact count.trans (cardinality_from_listing ⟨unitListing⟩ unitListing)

theorem two_root_terminal_mark_indegrees (vertices : FiniteListing V)
    {E : V → V → Prop} {a b : V} (terminal : TwoRootTerminal E a b) :
    finiteCardinality ⟨incomingVertexListing vertices E a⟩ = 1 ∧
      finiteCardinality ⟨incomingVertexListing vertices E b⟩ = 1 :=
  ⟨exactly_one_predecessor_count vertices (two_root_terminal_mark_predecessors vertices terminal).1,
    exactly_one_predecessor_count vertices (two_root_terminal_mark_predecessors vertices terminal).2⟩

end ReducibleFlow.Formal

