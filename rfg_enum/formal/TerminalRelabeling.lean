module
public import TerminalFanValidity
public import GraphRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

theorem graph_iso_two_root_terminal (target : FiniteListing W) {E : V → V → Prop}
    {F : W → W → Prop} (iso : GraphIso E F) {a b : V} (terminal : TwoRootTerminal E a b) :
    TwoRootTerminal F (iso.forward a) (iso.forward b) := by
  have strong := graph_iso_strong iso terminal.strong
  refine ⟨fun eq => terminal.distinct (iso_injective iso eq), ?_, strong, ?_, ?_, ?_⟩
  · intro v edge
    exact terminal.loopless (iso.backward v) ((iso.symm.edge_iff v v).mp edge)
  · exact (finite_collapse_iff_hu target.elements target.complete (strong (iso.forward a))).mpr
      (iso_hu iso (collapse_hu terminal.atFirst))
  · exact (finite_collapse_iff_hu target.elements target.complete (strong (iso.forward b))).mpr
      (iso_hu iso (collapse_hu terminal.atSecond))
  · intro v notFirst notSecond
    have first : iso.backward v ≠ a := by
      intro eq
      exact notFirst ((iso.right_inverse v).symm.trans (congrArg iso.forward eq))
    have second : iso.backward v ≠ b := by
      intro eq
      exact notSecond ((iso.right_inverse v).symm.trans (congrArg iso.forward eq))
    obtain ⟨p, q, pEdge, qEdge, different⟩ := terminal.ordinary (iso.backward v) first second
    refine ⟨iso.forward p, iso.forward q, ?_, ?_, fun eq => different (iso_injective iso eq)⟩
    · simpa only [iso.right_inverse] using (iso.edge_iff p (iso.backward v)).mp pEdge
    · simpa only [iso.right_inverse] using (iso.edge_iff q (iso.backward v)).mp qEdge

theorem graph_iso_exactly_two_predecessors {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {v : V} (two : ExactlyTwoPredecessors E v) :
    ExactlyTwoPredecessors F (iso.forward v) := by
  obtain ⟨p, q, pEdge, qEdge, different, only⟩ := two
  refine ⟨iso.forward p, iso.forward q, (iso.edge_iff p v).mp pEdge,
    (iso.edge_iff q v).mp qEdge, fun eq => different (iso_injective iso eq), ?_⟩
  intro r incoming
  have old : E (iso.backward r) v := by
    have oldEdge := (iso.symm.edge_iff r (iso.forward v)).mp incoming
    simpa only [GraphIso.symm, iso.left_inverse] using oldEdge
  rcases only (iso.backward r) old with atP | atQ
  · exact Or.inl ((iso.right_inverse r).symm.trans (congrArg iso.forward atP))
  · exact Or.inr ((iso.right_inverse r).symm.trans (congrArg iso.forward atQ))

abbrev RootComplement (a : V) := {v : V // v ≠ a}

noncomputable def splitRootForward (a v : V) : Option (RootComplement a) := by
  classical
  exact if different : v ≠ a then some ⟨v, different⟩ else none

def splitRootBackward (a : V) : Option (RootComplement a) → V
  | none => a
  | some v => v.val

theorem split_root_backward_forward (a v : V) :
    splitRootBackward a (splitRootForward a v) = v := by
  classical
  by_cases different : v ≠ a
  · simp [splitRootForward, different, splitRootBackward]
  · have same : v = a := Classical.byContradiction different
    simp [splitRootForward, splitRootBackward, same]

theorem split_root_forward_backward (a : V) (v : Option (RootComplement a)) :
    splitRootForward a (splitRootBackward a v) = v := by
  classical
  cases v with
  | none => simp [splitRootForward, splitRootBackward]
  | some v => simp [splitRootForward, splitRootBackward, v.property]

noncomputable def splitRootLabels (a : V) : LabelIso V (Option (RootComplement a)) :=
  ⟨splitRootForward a, splitRootBackward a, split_root_backward_forward a, split_root_forward_backward a⟩

theorem split_root_at_mark (a : V) : (splitRootLabels a).forward a = none := by
  classical
  simp [splitRootLabels, splitRootForward]

theorem split_root_away_from_mark {a b : V} (different : b ≠ a) :
    (splitRootLabels a).forward b = some ⟨b, different⟩ := by
  classical
  simp [splitRootLabels, splitRootForward, different]

def rootComplementRelation (E : V → V → Prop) (a : V) (p q : RootComplement a) : Prop :=
  E p.val q.val

def rootComplementHub (E : V → V → Prop) (a : V) :
    Option (RootComplement a) → Option (RootComplement a) → Prop :=
  hubRelation (rootComplementRelation E a) (fun v => E a v.val) (fun v => E v.val a)

theorem split_root_transported_hub {E : V → V → Prop} (loopless : Loopless E) (a : V) :
    transportedRelation (splitRootLabels a) E = rootComplementHub E a := by
  funext p q
  cases p with
  | none =>
      cases q with
      | none => exact propext ⟨loopless a, False.elim⟩
      | some q => rfl
  | some p =>
      cases q <;> rfl

noncomputable def splitRootGraphIso {E : V → V → Prop} (loopless : Loopless E) (a : V) :
    GraphIso E (rootComplementHub E a) where
  forward := (splitRootLabels a).forward
  backward := (splitRootLabels a).backward
  left_inverse := (splitRootLabels a).left_inverse
  right_inverse := (splitRootLabels a).right_inverse
  edge_iff := fun p q => ((transportedRelationIso (splitRootLabels a) E).edge_iff p q).trans
    (Iff.of_eq (congrFun (congrFun (split_root_transported_hub loopless a)
      ((splitRootLabels a).forward p)) ((splitRootLabels a).forward q)))

theorem root_complement_flat_acyclic {E : V → V → Prop} {a : V}
    (flat : Acyclic (deleteVertex E a)) : Acyclic (rootComplementRelation E a) := by
  intro p q edge path
  exact flat p.val q.val ⟨p.property, q.property, edge⟩
    (reach_map Subtype.val (fun p q edge => ⟨p.property, q.property, edge⟩) path)

theorem split_root_flat_terminal (vertices : FiniteListing V) {E : V → V → Prop}
    {a b : V} (terminal : TwoRootTerminal E a b) :
    TwoRootTerminal (rootComplementHub E a) none (some ⟨b, Ne.symm terminal.distinct⟩) := by
  have transported := graph_iso_two_root_terminal
    (optionVertexListing (subtypeListing vertices (fun v => v ≠ a)))
    (splitRootGraphIso terminal.loopless a) terminal
  change TwoRootTerminal (rootComplementHub E a)
    ((splitRootLabels a).forward a) ((splitRootLabels a).forward b) at transported
  simpa only [split_root_at_mark, split_root_away_from_mark (Ne.symm terminal.distinct)] using transported

/-- The flat-fan classification applies to the original graph on its
original label type. Splitting off the first mark is a proved label
bijection, not an additional structural assumption. -/
theorem two_root_terminal_flat_fan (vertices : FiniteListing V) {E : V → V → Prop}
    {a b : V} (terminal : TwoRootTerminal E a b) (flat : Acyclic (deleteVertex E a)) :
    ∃ z xs, Path (rootComplementRelation E a) ⟨b, Ne.symm terminal.distinct⟩ xs z ∧
      (xs ++ [z]).Perm (subtypeListing vertices (fun v => v ≠ a)).elements ∧
      ∀ p q, E p q ↔ fanRelation xs z ((splitRootLabels a).forward p) ((splitRootLabels a).forward q) := by
  obtain ⟨z, xs, path, order, relation⟩ := hub_terminal_fan_relation
    (subtypeListing vertices (fun v => v ≠ a)) (root_complement_flat_acyclic flat)
    (split_root_flat_terminal vertices terminal)
  refine ⟨z, xs, path, order, ?_⟩
  intro p q
  exact (splitRootGraphIso terminal.loopless a).edge_iff p q |>.trans (by
    exact Iff.of_eq (congrFun (congrFun relation ((splitRootLabels a).forward p))
      ((splitRootLabels a).forward q)))

theorem two_root_terminal_flat_every_header (vertices : FiniteListing V) {E : V → V → Prop}
    {a b : V} (terminal : TwoRootTerminal E a b) (flat : Acyclic (deleteVertex E a)) :
    ∀ root, T1T2Collapse E root := by
  have everywhere := hub_terminal_every_header (subtypeListing vertices (fun v => v ≠ a))
    (root_complement_flat_acyclic flat) (split_root_flat_terminal vertices terminal)
  intro root
  exact (finite_collapse_iff_hu vertices.elements vertices.complete (terminal.strong root)).mpr
    ((iso_hu_iff (splitRootGraphIso terminal.loopless a)).mpr (collapse_hu (everywhere _)))

theorem two_root_terminal_flat_ordinary_predecessors (vertices : FiniteListing V)
    {E : V → V → Prop} {a b v : V} (terminal : TwoRootTerminal E a b)
    (flat : Acyclic (deleteVertex E a)) (notFirst : v ≠ a) (notSecond : v ≠ b) :
    ExactlyTwoPredecessors E v := by
  let old : RootComplement a := ⟨v, notFirst⟩
  let other : RootComplement a := ⟨b, Ne.symm terminal.distinct⟩
  have different : old ≠ other := fun eq => notSecond (congrArg Subtype.val eq)
  have two := hub_terminal_ordinary_predecessors (subtypeListing vertices (fun v => v ≠ a))
    (root_complement_flat_acyclic flat) (split_root_flat_terminal vertices terminal) different
  have original := graph_iso_exactly_two_predecessors (splitRootGraphIso terminal.loopless a).symm two
  exact original

theorem two_root_terminal_flat_ordinary_indegree (vertices : FiniteListing V)
    {E : V → V → Prop} {a b v : V} (terminal : TwoRootTerminal E a b)
    (flat : Acyclic (deleteVertex E a)) (notFirst : v ≠ a) (notSecond : v ≠ b) :
    finiteCardinality ⟨incomingVertexListing vertices E v⟩ = 2 :=
  exactly_two_predecessor_count vertices
    (two_root_terminal_flat_ordinary_predecessors vertices terminal flat notFirst notSecond)

end ReducibleFlow.Formal

