module
public import CanonicalInflationLabelFrames

@[expose] public section

/-! Added-label assignments are uniquely recovered from the ACTUAL
canonical equivalence of the graph. Removing the frame does not create
extra multiplicity in the label-frame cardinality sum. -/
namespace ReducibleFlow.Formal

universe u v

noncomputable def canonicalInflationLabeledState
    (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (graph : StrongRootedGraph (Sum core.carrier A) (Sum.inl core.header)) : MarkedStrongState where
  carrier := Sum core.carrier A
  vertices := sumListing core.vertices extras
  relation := graph.val
  header := Sum.inl core.header
  marks := Sum.elim core.marks (fun _ => False)
  strong := graph.property.1
  headerValid := graph.property.2.2

theorem canonical_inflation_label_frame_original_state
    (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (loopless : ∀ q, ¬ core.relation q q) (shape : CoreSelfcoreShape core)
    (tag : A → {q // CanonicalInflatablePosition core q})
    (graph : StrongRootedGraph (Sum core.carrier A) (Sum.inl core.header)) :
    canonicalInflationOriginalState (canonicalInflationLabelFrame core extras loopless shape tag) graph =
      canonicalInflationLabeledState core extras graph := by
  have marksEq : (fun a : Sum core.carrier A =>
      core.marks ((canonicalInflationLabelFrame core extras loopless shape tag).label a)) =
      Sum.elim core.marks (fun _ => False) := by
    funext a
    cases a with
    | inl q => rfl
    | inr a =>
      apply propext
      exact ⟨fun marked => (tag a).property.2.1 marked, False.elim⟩
  unfold canonicalInflationOriginalState canonicalInflationLabeledState
  rw [marksEq]
  rfl

theorem canonical_inflation_label_assignment_unique
    (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (loopless : ∀ q, ¬ core.relation q q) (shape : CoreSelfcoreShape core)
    (first second : A → {q // CanonicalInflatablePosition core q})
    (graph : CanonicalInflationFiber (canonicalInflationLabelFrame core extras loopless shape first))
    (other : CanonicalInflationFiber (canonicalInflationLabelFrame core extras loopless shape second))
    (same : graph.val.val = other.val.val) : first = second := by
  have rootedEq : graph.val = other.val := Subtype.ext same
  have marksIff : ∀ x : Sum core.carrier A,
      core.marks ((canonicalInflationLabelFrame core extras loopless shape first).label x) ↔
        core.marks ((canonicalInflationLabelFrame core extras loopless shape second).label x) := by
    intro x
    cases x with
    | inl q => exact Iff.rfl
    | inr a => exact ⟨fun marked => False.elim ((first a).property.2.1 marked),
        fun marked => False.elim ((second a).property.2.1 marked)⟩
  have entryEq : (canonicalInflationLabelFrame core extras loopless shape first).entry core.header =
      (canonicalInflationLabelFrame core extras loopless shape second).entry core.header := rfl
  funext a
  have member := (graph.property.1 (Sum.inr a) (Sum.inl (first a).val)).mpr rfl
  have otherMember : canonicalCleanSameFiber
      (canonicalInflationOriginalState (canonicalInflationLabelFrame core extras loopless shape second) other.val)
      (Sum.inr a) (Sum.inl (first a).val) := by
    unfold canonicalCleanSameFiber MaximalMarkedCleanHierarchyRegion MarkedCleanHierarchyRegion at member ⊢
    dsimp only [canonicalInflationOriginalState] at member ⊢
    simpa only [rootedEq, entryEq, marksIff] using member
  have recovered := (other.property.1 (Sum.inr a) (Sum.inl (first a).val)).mp otherMember
  exact Subtype.ext recovered.symm

def canonicalInflationLabeledGraph
    (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (loopless : ∀ q, ¬ core.relation q q) (shape : CoreSelfcoreShape core)
    (graph : canonicalInflationLabeledFamily core extras loopless shape) :
    StrongRootedGraph (Sum core.carrier A) (Sum.inl core.header) := graph.snd.val

theorem canonical_inflation_labeled_graph_injective
    (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (loopless : ∀ q, ¬ core.relation q q) (shape : CoreSelfcoreShape core)
    (first second : canonicalInflationLabeledFamily core extras loopless shape)
    (same : canonicalInflationLabeledGraph core extras loopless shape first =
      canonicalInflationLabeledGraph core extras loopless shape second) : first = second := by
  rcases first with ⟨tag, graph⟩
  rcases second with ⟨otherTag, otherGraph⟩
  have sameRelation := congrArg Subtype.val same
  have tags := canonical_inflation_label_assignment_unique core extras loopless shape tag otherTag
    graph otherGraph sameRelation
  subst otherTag
  exact congrArg (Sigma.mk tag) (Subtype.ext same)

/-- The literal graphs having this specified physical-entry core, with
no added assignment or frame counted as extra graph data. -/
def CanonicalInflationUnframedGraphs
    (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (loopless : ∀ q, ¬ core.relation q q) (shape : CoreSelfcoreShape core) :=
  {graph : StrongRootedGraph (Sum core.carrier A) (Sum.inl core.header) //
    ∃ framed : canonicalInflationLabeledFamily core extras loopless shape,
      canonicalInflationLabeledGraph core extras loopless shape framed = graph}

noncomputable def canonicalInflationUnframedLabels
    (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (loopless : ∀ q, ¬ core.relation q q) (shape : CoreSelfcoreShape core) :
    LabelIso (canonicalInflationLabeledFamily core extras loopless shape)
      (CanonicalInflationUnframedGraphs core extras loopless shape) where
  forward graph := ⟨canonicalInflationLabeledGraph core extras loopless shape graph, graph, rfl⟩
  backward graph := Classical.choose graph.property
  left_inverse := by
    intro graph
    apply canonical_inflation_labeled_graph_injective core extras loopless shape
    exact Classical.choose_spec (show ∃ framed : canonicalInflationLabeledFamily core extras loopless shape,
      canonicalInflationLabeledGraph core extras loopless shape framed =
        canonicalInflationLabeledGraph core extras loopless shape graph from ⟨graph, rfl⟩)
  right_inverse := by
    intro graph
    exact Subtype.ext (Classical.choose_spec graph.property)

noncomputable def canonicalInflationUnframedListing
    (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (loopless : ∀ q, ¬ core.relation q q) (shape : CoreSelfcoreShape core) :
    FiniteListing (CanonicalInflationUnframedGraphs core extras loopless shape) :=
  subtypeListing (strongRootedGraphListing (sumListing core.vertices extras) (Sum.inl core.header)) _

theorem canonical_inflation_unframed_count
    (core : MarkedStrongState.{u}) {A : Type v} (extras : FiniteListing A)
    (loopless : ∀ q, ¬ core.relation q q) (shape : CoreSelfcoreShape core) :
    finiteCardinality ⟨canonicalInflationUnframedListing core extras loopless shape⟩ =
      finiteCardinality ⟨canonicalInflationLabeledFamilyListing core extras loopless shape⟩ := by
  let labels := canonicalInflationUnframedLabels core extras loopless shape
  exact (cardinality_bijection ⟨canonicalInflationLabeledFamilyListing core extras loopless shape⟩
    ⟨canonicalInflationUnframedListing core extras loopless shape⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).symm

end ReducibleFlow.Formal

