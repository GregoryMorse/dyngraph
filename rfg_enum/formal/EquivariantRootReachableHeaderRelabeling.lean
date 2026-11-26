module
public import RootReachableHeaderRelabeling
public import EquivariantAcyclicHeaderRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w c d
variable {V : Type u} {W : Type w} {C : Type c} {D : Type d}

def RootReachableHeaderInvariant (owner : V → C) (root : C)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso C C)
    (graph : RootReachableHeaderGraph owner root) : Prop :=
  ∀ tail head, graph.val.val tail head ↔
    graph.val.val (tailPermutation.forward tail) (headPermutation.forward head)

abbrev EquivariantRootReachableHeaderGraph (owner : V → C) (root : C)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso C C) :=
  {graph : RootReachableHeaderGraph owner root //
    RootReachableHeaderInvariant owner root tailPermutation headPermutation graph}

noncomputable def equivariantRootReachableHeaderListing (tails : FiniteListing V) (heads : FiniteListing C)
    (owner : V → C) (root : C) (tailPermutation : LabelIso V V) (headPermutation : LabelIso C C) :
    FiniteListing (EquivariantRootReachableHeaderGraph owner root tailPermutation headPermutation) :=
  subtypeListing (rootReachableHeaderListing tails heads owner root) _

theorem root_reachable_header_transport_invariant_iff (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    {root : C} {targetRoot : D} (roots : heads.forward root = targetRoot)
    (firstTail : LabelIso V V) (secondTail : LabelIso W W)
    (firstHead : LabelIso C C) (secondHead : LabelIso D D)
    (tailCommutes : ∀ tail, tails.forward (firstTail.forward tail) = secondTail.forward (tails.forward tail))
    (headCommutes : ∀ head, heads.forward (firstHead.forward head) = secondHead.forward (heads.forward head))
    (graph : RootReachableHeaderGraph first root) :
    RootReachableHeaderInvariant second targetRoot secondTail secondHead
      (transportRootReachableHeaderGraph tails heads first second owners roots graph) ↔
        RootReachableHeaderInvariant first root firstTail firstHead graph := by
  constructor
  · intro invariant tail head
    have transported := invariant (tails.forward tail) (heads.forward head)
    change graph.val.val (tails.backward (tails.forward tail)) (heads.backward (heads.forward head)) ↔
      graph.val.val (tails.backward (secondTail.forward (tails.forward tail)))
        (heads.backward (secondHead.forward (heads.forward head))) at transported
    rw [← tailCommutes tail, ← headCommutes head, tails.left_inverse, heads.left_inverse,
      tails.left_inverse, heads.left_inverse] at transported
    exact transported
  · intro invariant
    exact relabeled_header_edges_invariant tails heads firstTail secondTail firstHead secondHead
      tailCommutes headCommutes invariant

def equivariantRootReachableHeaderLabels (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    {root : C} {targetRoot : D} (roots : heads.forward root = targetRoot)
    (firstTail : LabelIso V V) (secondTail : LabelIso W W)
    (firstHead : LabelIso C C) (secondHead : LabelIso D D)
    (tailCommutes : ∀ tail, tails.forward (firstTail.forward tail) = secondTail.forward (tails.forward tail))
    (headCommutes : ∀ head, heads.forward (firstHead.forward head) = secondHead.forward (heads.forward head)) :
    LabelIso (EquivariantRootReachableHeaderGraph first root firstTail firstHead)
      (EquivariantRootReachableHeaderGraph second targetRoot secondTail secondHead) :=
  markedSubtypeLabels (rootReachableHeaderLabels tails heads first second owners roots) _ _
    (root_reachable_header_transport_invariant_iff tails heads first second owners roots
      firstTail secondTail firstHead secondHead tailCommutes headCommutes)

theorem equivariant_root_reachable_header_count_relabel
    (sourceTails : FiniteListing V) (targetTails : FiniteListing W)
    (sourceHeads : FiniteListing C) (targetHeads : FiniteListing D)
    (tails : LabelIso V W) (heads : LabelIso C D) (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    {root : C} {targetRoot : D} (roots : heads.forward root = targetRoot)
    (firstTail : LabelIso V V) (secondTail : LabelIso W W)
    (firstHead : LabelIso C C) (secondHead : LabelIso D D)
    (tailCommutes : ∀ tail, tails.forward (firstTail.forward tail) = secondTail.forward (tails.forward tail))
    (headCommutes : ∀ head, heads.forward (firstHead.forward head) = secondHead.forward (heads.forward head)) :
    finiteCardinality ⟨equivariantRootReachableHeaderListing sourceTails sourceHeads first root firstTail firstHead⟩ =
      finiteCardinality ⟨equivariantRootReachableHeaderListing targetTails targetHeads second targetRoot secondTail secondHead⟩ := by
  let labels := equivariantRootReachableHeaderLabels tails heads first second owners roots
    firstTail secondTail firstHead secondHead tailCommutes headCommutes
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

end ReducibleFlow.Formal

