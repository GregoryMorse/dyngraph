module
public import HeaderSourceLayerCounting
public import GraphRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z
variable {V : Type u} {W : Type w} {C : Type v} {D : Type z}

def relabeledHeaderEdges (tails : LabelIso V W) (heads : LabelIso C D)
    (edges : V → C → Prop) (tail : W) (head : D) : Prop :=
  edges (tails.backward tail) (heads.backward head)

theorem header_owner_backward (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail)) (tail : W) :
    first (tails.backward tail) = heads.backward (second tail) := by
  have same := congrArg heads.backward (owners (tails.backward tail))
  rw [heads.left_inverse, tails.right_inverse] at same
  exact same

theorem relabeled_header_condensation (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail)) (edges : V → C → Prop) :
    headerCondensation second (relabeledHeaderEdges tails heads edges) =
      transportedRelation heads (headerCondensation first edges) := by
  funext head target
  apply propext
  constructor
  · intro ⟨tail, owner, edge⟩
    exact ⟨tails.backward tail, (header_owner_backward tails heads first second owners tail).trans
      (congrArg heads.backward owner), edge⟩
  · intro ⟨tail, owner, edge⟩
    refine ⟨tails.forward tail, ?_, ?_⟩
    · exact (owners tail).symm.trans ((congrArg heads.forward owner).trans (heads.right_inverse head))
    · change edges (tails.backward (tails.forward tail)) (heads.backward target)
      rw [tails.left_inverse]
      exact edge

theorem relabeled_header_proper (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail)) {edges : V → C → Prop}
    (proper : ProperHeaderEdges first edges) : ProperHeaderEdges second (relabeledHeaderEdges tails heads edges) := by
  intro tail head edge same
  exact proper (tails.backward tail) (heads.backward head) edge
    ((header_owner_backward tails heads first second owners tail).trans (congrArg heads.backward same))

theorem relabeled_header_acyclic (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail)) {edges : V → C → Prop}
    (acyclic : Acyclic (headerCondensation first edges)) :
    Acyclic (headerCondensation second (relabeledHeaderEdges tails heads edges)) := by
  rw [relabeled_header_condensation tails heads first second owners]
  exact graph_iso_acyclic (transportedRelationIso heads _) acyclic

theorem relabeled_header_source_iff (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail)) (edges : V → C → Prop) (head : C) :
    Source (headerCondensation second (relabeledHeaderEdges tails heads edges)) (heads.forward head) ↔
      Source (headerCondensation first edges) head := by
  rw [relabeled_header_condensation tails heads first second owners]
  constructor
  · intro source other edge
    apply source (heads.forward other)
    change headerCondensation first edges (heads.backward (heads.forward other))
      (heads.backward (heads.forward head))
    rw [heads.left_inverse, heads.left_inverse]
    exact edge
  · intro source other edge
    apply source (heads.backward other)
    change headerCondensation first edges (heads.backward other) (heads.backward (heads.forward head)) at edge
    rw [heads.left_inverse] at edge
    exact edge

def transportAcyclicHeaderGraph (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (graph : AcyclicHeaderGraph first) : AcyclicHeaderGraph second :=
  ⟨relabeledHeaderEdges tails heads graph.val,
    relabeled_header_proper tails heads first second owners graph.property.1,
    relabeled_header_acyclic tails heads first second owners graph.property.2⟩

theorem transport_acyclic_header_graph_roundtrip (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (graph : AcyclicHeaderGraph first) :
    transportAcyclicHeaderGraph tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm)
      (transportAcyclicHeaderGraph tails heads first second owners graph) = graph := by
  apply Subtype.ext
  funext tail head
  change graph.val (tails.backward (tails.forward tail)) (heads.backward (heads.forward head)) = graph.val tail head
  rw [tails.left_inverse, heads.left_inverse]

def acyclicHeaderGraphLabels (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail)) :
    LabelIso (AcyclicHeaderGraph first) (AcyclicHeaderGraph second) where
  forward := transportAcyclicHeaderGraph tails heads first second owners
  backward := transportAcyclicHeaderGraph tails.symm heads.symm second first
    (fun tail => (header_owner_backward tails heads first second owners tail).symm)
  left_inverse := transport_acyclic_header_graph_roundtrip tails heads first second owners
  right_inverse := fun graph => transport_acyclic_header_graph_roundtrip tails.symm heads.symm second first
    (fun tail => (header_owner_backward tails heads first second owners tail).symm) graph

theorem acyclic_header_graph_count_relabel (sourceTails : FiniteListing V) (targetTails : FiniteListing W)
    (sourceHeads : FiniteListing C) (targetHeads : FiniteListing D)
    (tails : LabelIso V W) (heads : LabelIso C D) (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail)) :
    finiteCardinality ⟨acyclicHeaderGraphListing sourceTails sourceHeads first⟩ =
      finiteCardinality ⟨acyclicHeaderGraphListing targetTails targetHeads second⟩ :=
  cardinality_bijection _ _ (acyclicHeaderGraphLabels tails heads first second owners).forward
    (acyclicHeaderGraphLabels tails heads first second owners).backward
    (acyclicHeaderGraphLabels tails heads first second owners).left_inverse
    (acyclicHeaderGraphLabels tails heads first second owners).right_inverse

end ReducibleFlow.Formal

