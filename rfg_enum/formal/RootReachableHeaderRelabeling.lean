module
public import RootFlowHeaderPools

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w c d
variable {V : Type u} {W : Type w} {C : Type c} {D : Type d}

abbrev RootReachableHeaderGraph (owner : V → C) (root : C) :=
  {graph : AcyclicHeaderGraph owner // Flow (headerCondensation owner graph.val) root}

noncomputable def rootReachableHeaderListing (tails : FiniteListing V) (heads : FiniteListing C)
    (owner : V → C) (root : C) : FiniteListing (RootReachableHeaderGraph owner root) :=
  subtypeListing (acyclicHeaderGraphListing tails heads owner) _

def transportRootReachableHeaderGraph (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    {root : C} {targetRoot : D} (roots : heads.forward root = targetRoot)
    (graph : RootReachableHeaderGraph first root) : RootReachableHeaderGraph second targetRoot :=
  ⟨transportAcyclicHeaderGraph tails heads first second owners graph.val, by
    change Flow (headerCondensation second (relabeledHeaderEdges tails heads graph.val.val)) targetRoot
    rw [relabeled_header_condensation tails heads first second owners, ← roots]
    exact iso_flow (transportedRelationIso heads _) graph.property⟩

theorem transport_root_reachable_header_roundtrip (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    {root : C} {targetRoot : D} (roots : heads.forward root = targetRoot)
    (graph : RootReachableHeaderGraph first root) :
    transportRootReachableHeaderGraph tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm)
      (label_iso_backward_root heads roots)
      (transportRootReachableHeaderGraph tails heads first second owners roots graph) = graph :=
  Subtype.ext (transport_acyclic_header_graph_roundtrip tails heads first second owners graph.val)

def rootReachableHeaderLabels (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    {root : C} {targetRoot : D} (roots : heads.forward root = targetRoot) :
    LabelIso (RootReachableHeaderGraph first root) (RootReachableHeaderGraph second targetRoot) where
  forward := transportRootReachableHeaderGraph tails heads first second owners roots
  backward := transportRootReachableHeaderGraph tails.symm heads.symm second first
    (fun tail => (header_owner_backward tails heads first second owners tail).symm)
    (label_iso_backward_root heads roots)
  left_inverse := transport_root_reachable_header_roundtrip tails heads first second owners roots
  right_inverse := fun graph => transport_root_reachable_header_roundtrip tails.symm heads.symm second first
    (fun tail => (header_owner_backward tails heads first second owners tail).symm)
    (label_iso_backward_root heads roots) graph

theorem root_reachable_header_count_relabel (sourceTails : FiniteListing V) (targetTails : FiniteListing W)
    (sourceHeads : FiniteListing C) (targetHeads : FiniteListing D)
    (tails : LabelIso V W) (heads : LabelIso C D) (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    {root : C} {targetRoot : D} (roots : heads.forward root = targetRoot) :
    finiteCardinality ⟨rootReachableHeaderListing sourceTails sourceHeads first root⟩ =
      finiteCardinality ⟨rootReachableHeaderListing targetTails targetHeads second targetRoot⟩ :=
  cardinality_bijection _ _ (rootReachableHeaderLabels tails heads first second owners roots).forward
    (rootReachableHeaderLabels tails heads first second owners roots).backward
    (rootReachableHeaderLabels tails heads first second owners roots).left_inverse
    (rootReachableHeaderLabels tails heads first second owners roots).right_inverse

end ReducibleFlow.Formal

