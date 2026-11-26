module
public import EquivariantRootReachableHeaderRelabeling
public import EquivariantRootFlowPools
public import RootPointedHeaderGraphs
public import EquivariantCoReachPointedPoolGraphs

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w c d p
variable {V : Type u} {W : Type w} {C : Type c} {D : Type d} {P : Type p}

abbrev EquivariantRootPointedHeaderGraph (owner : V → C) (root exit : C)
    (tail : LabelIso V V) (head : LabelIso C C) :=
  {graph : EquivariantRootReachableHeaderGraph owner root tail head //
    ∀ i, Reach (headerCondensation owner graph.val.val.val) i exit}

noncomputable def equivariantRootPointedHeaderGraphListing (tails : FiniteListing V) (heads : FiniteListing C)
    (owner : V → C) (root exit : C) (tail : LabelIso V V) (head : LabelIso C C) :
    FiniteListing (EquivariantRootPointedHeaderGraph owner root exit tail head) :=
  subtypeListing (equivariantRootReachableHeaderListing tails heads owner root tail head) _

def equivariantRootPointedHeaderLabels (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    {root : C} {targetRoot : D} (roots : heads.forward root = targetRoot)
    {exit : C} {targetExit : D} (exits : heads.forward exit = targetExit)
    (firstTail : LabelIso V V) (secondTail : LabelIso W W)
    (firstHead : LabelIso C C) (secondHead : LabelIso D D)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i)) :
    LabelIso (EquivariantRootPointedHeaderGraph first root exit firstTail firstHead)
      (EquivariantRootPointedHeaderGraph second targetRoot targetExit secondTail secondHead) :=
  markedSubtypeLabels
    (equivariantRootReachableHeaderLabels tails heads first second owners roots firstTail secondTail firstHead secondHead
      tailCommutes headCommutes) _ _ (by
    intro graph
    constructor
    · intro coreaches
      let restored := transportRootPointedHeaderGraph tails.symm heads.symm second first
        (fun v => (header_owner_backward tails heads first second owners v).symm)
        (label_iso_backward_root heads roots) (label_iso_backward_root heads exits)
        ⟨transportRootReachableHeaderGraph tails heads first second owners roots graph.val, coreaches⟩
      have same : restored.val = graph.val :=
        transport_root_reachable_header_roundtrip tails heads first second owners roots graph.val
      have property := restored.property
      rw [same] at property
      exact property
    · intro coreaches
      exact (transportRootPointedHeaderGraph tails heads first second owners roots exits ⟨graph.val, coreaches⟩).property)

noncomputable def equivariantRootPointedFlowPoolLabels (owner : V → C) (exit : C)
    (pool : LabelIso P P) (tail : LabelIso V V) (head : LabelIso C C) :
    LabelIso (EquivariantRootPointedHeaderGraph (rootPoolHeaderOwner owner) (.inl ()) (.inr exit)
      (pool.sum tail) (sourceRootPoolPermutation.sum head))
      (EquivariantCoReachPointedPoolHeaderGraph owner tail head pool exit) :=
  markedSubtypeLabels (equivariantRootFlowPoolLabels owner pool tail head) _ _
    (fun graph => (root_flow_co_pointed_pool_iff owner exit graph.val).symm)

theorem equivariant_root_pointed_flow_pool_count (pools : FiniteListing P) (tails : FiniteListing V)
    (heads : FiniteListing C) (owner : V → C) (exit : C)
    (pool : LabelIso P P) (tail : LabelIso V V) (head : LabelIso C C) :
    finiteCardinality ⟨equivariantRootPointedHeaderGraphListing (sumListing pools tails) (sumListing unitListing heads)
      (rootPoolHeaderOwner owner) (.inl ()) (.inr exit) (pool.sum tail) (sourceRootPoolPermutation.sum head)⟩ =
      finiteCardinality ⟨equivariantCoReachPointedPoolHeaderGraphListing pools tails heads owner tail head pool exit⟩ := by
  let labels := equivariantRootPointedFlowPoolLabels owner exit pool tail head
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

end ReducibleFlow.Formal

