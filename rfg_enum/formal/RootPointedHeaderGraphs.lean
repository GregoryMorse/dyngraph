module
public import RootReachableHeaderRelabeling
public import PointedCoReachRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w c d p
variable {V : Type u} {W : Type w} {C : Type c} {D : Type d} {P : Type p}

abbrev RootPointedHeaderGraph (owner : V → C) (root exit : C) :=
  {graph : RootReachableHeaderGraph owner root // ∀ head, Reach (headerCondensation owner graph.val.val) head exit}

noncomputable def rootPointedHeaderGraphListing (tails : FiniteListing V) (heads : FiniteListing C)
    (owner : V → C) (root exit : C) : FiniteListing (RootPointedHeaderGraph owner root exit) :=
  subtypeListing (rootReachableHeaderListing tails heads owner root) _

def transportRootPointedHeaderGraph (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    {root : C} {targetRoot : D} (roots : heads.forward root = targetRoot)
    {exit : C} {targetExit : D} (exits : heads.forward exit = targetExit)
    (graph : RootPointedHeaderGraph first root exit) : RootPointedHeaderGraph second targetRoot targetExit :=
  ⟨transportRootReachableHeaderGraph tails heads first second owners roots graph.val, fun head => by
    change Reach (headerCondensation second (relabeledHeaderEdges tails heads graph.val.val.val)) head targetExit
    rw [relabeled_header_condensation tails heads first second owners, ← exits]
    have path := (iso_reach_iff (transportedRelationIso heads (headerCondensation first graph.val.val.val))).mp
      (graph.property (heads.backward head))
    change Reach (transportedRelation heads (headerCondensation first graph.val.val.val))
      (heads.forward (heads.backward head)) (heads.forward exit) at path
    rw [heads.right_inverse] at path
    exact path⟩

theorem transport_root_pointed_header_roundtrip (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    {root : C} {targetRoot : D} (roots : heads.forward root = targetRoot)
    {exit : C} {targetExit : D} (exits : heads.forward exit = targetExit)
    (graph : RootPointedHeaderGraph first root exit) :
    transportRootPointedHeaderGraph tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm)
      (label_iso_backward_root heads roots) (label_iso_backward_root heads exits)
      (transportRootPointedHeaderGraph tails heads first second owners roots exits graph) = graph :=
  Subtype.ext (transport_root_reachable_header_roundtrip tails heads first second owners roots graph.val)

theorem root_pointed_header_count_relabel (sourceTails : FiniteListing V) (targetTails : FiniteListing W)
    (sourceHeads : FiniteListing C) (targetHeads : FiniteListing D)
    (tails : LabelIso V W) (heads : LabelIso C D) (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    {root : C} {targetRoot : D} (roots : heads.forward root = targetRoot)
    {exit : C} {targetExit : D} (exits : heads.forward exit = targetExit) :
    finiteCardinality ⟨rootPointedHeaderGraphListing sourceTails sourceHeads first root exit⟩ =
      finiteCardinality ⟨rootPointedHeaderGraphListing targetTails targetHeads second targetRoot targetExit⟩ :=
  cardinality_bijection _ _ (transportRootPointedHeaderGraph tails heads first second owners roots exits)
    (transportRootPointedHeaderGraph tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm)
      (label_iso_backward_root heads roots) (label_iso_backward_root heads exits))
    (transport_root_pointed_header_roundtrip tails heads first second owners roots exits)
    (transport_root_pointed_header_roundtrip tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm)
      (label_iso_backward_root heads roots) (label_iso_backward_root heads exits))

theorem root_flow_co_pointed_pool_iff (owner : V → C) (exit : C) (graph : RootFlowHeaderGraph P owner) :
    (∀ head, Reach (headerCondensation (rootPoolHeaderOwner owner) graph.val.val) head (.inr exit)) ↔
      ∀ head, Reach (headerCondensation owner (rootFlowToReachablePool owner graph).val.fst.val) head exit := by
  rw [← root_flow_pool_relation_reconstructed owner graph]
  dsimp only [rootPoolHeaderOwner]
  rw [header_source_layer_condensation]
  constructor
  · intro all head
    obtain ⟨last, same, path⟩ := source_layer_right_reach (all (.inr head))
    exact (Sum.inr.inj same).symm ▸ path
  · intro all head
    cases head with
    | inl tag =>
      cases tag
      exact (source_layer_pool_root_reach_iff _ _ exit).mpr (root_flow_pool_reached owner graph exit)
    | inr head => exact source_layer_core_reach (all head)

noncomputable def rootPointedFlowToCoPool (owner : V → C) (exit : C)
    (graph : RootPointedHeaderGraph (rootPoolHeaderOwner (P := P) owner) (.inl ()) (.inr exit)) :
    CoReachPointedPoolHeaderGraph P owner exit :=
  ⟨rootFlowToReachablePool owner graph.val, (root_flow_co_pointed_pool_iff owner exit graph.val).mp graph.property⟩

def coPoolToRootPointedFlow (owner : V → C) (exit : C) (graph : CoReachPointedPoolHeaderGraph P owner exit) :
    RootPointedHeaderGraph (rootPoolHeaderOwner (P := P) owner) (.inl ()) (.inr exit) :=
  ⟨reachablePoolToRootFlow owner graph.val, (root_flow_co_pointed_pool_iff owner exit (reachablePoolToRootFlow owner graph.val)).mpr (by
    rw [reachable_pool_root_flow_reachable_pool]
    exact graph.property)⟩

theorem root_pointed_flow_co_pool_root_flow (owner : V → C) (exit : C)
    (graph : RootPointedHeaderGraph (rootPoolHeaderOwner (P := P) owner) (.inl ()) (.inr exit)) :
    coPoolToRootPointedFlow owner exit (rootPointedFlowToCoPool owner exit graph) = graph :=
  Subtype.ext (root_flow_reachable_pool_root_flow owner graph.val)

theorem co_pool_root_pointed_flow_co_pool (owner : V → C) (exit : C)
    (graph : CoReachPointedPoolHeaderGraph P owner exit) :
    rootPointedFlowToCoPool owner exit (coPoolToRootPointedFlow owner exit graph) = graph :=
  Subtype.ext (reachable_pool_root_flow_reachable_pool owner graph.val)

theorem root_pointed_flow_pool_count (pools : FiniteListing P) (tails : FiniteListing V)
    (heads : FiniteListing C) (owner : V → C) (exit : C) :
    finiteCardinality ⟨rootPointedHeaderGraphListing (sumListing pools tails) (sumListing unitListing heads)
      (rootPoolHeaderOwner owner) (.inl ()) (.inr exit)⟩ =
      finiteCardinality ⟨coReachPointedPoolHeaderGraphListing pools tails heads owner exit⟩ :=
  cardinality_bijection _ _ (rootPointedFlowToCoPool owner exit) (coPoolToRootPointedFlow owner exit)
    (root_pointed_flow_co_pool_root_flow owner exit) (co_pool_root_pointed_flow_co_pool owner exit)

end ReducibleFlow.Formal

