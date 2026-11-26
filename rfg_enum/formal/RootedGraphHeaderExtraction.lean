module
public import RootedGraphHeaderPartition

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def rootedGraphHeaderEdges {h : V} (vertices : FiniteListing V) (graph : SimpleCoreFamily (RootedReducible h))
    (tail : V) (c : RootedHeader (rootedGraphHeaderPartition vertices graph)) : Prop :=
  graph.val tail c.val ∧ (rootedGraphHeaderPartition vertices graph).owner tail ≠ c.val

theorem rooted_graph_header_condensation_projects {h : V} (vertices : FiniteListing V)
    (graph : SimpleCoreFamily (RootedReducible h)) (first second : RootedHeader (rootedGraphHeaderPartition vertices graph))
    (edge : headerCondensation (rootedHeaderOwner (rootedGraphHeaderPartition vertices graph))
      (rootedGraphHeaderEdges vertices graph) first second) :
    BlockCross graph.val (componentOf graph.val) (componentOf graph.val first.val) (componentOf graph.val second.val) := by
  obtain ⟨tail, owner, cross⟩ := edge
  have same : componentOf graph.val tail = componentOf graph.val first.val :=
    (rooted_graph_header_fiber_iff vertices graph first tail).mp (congrArg Subtype.val owner)
  have different : componentOf graph.val tail ≠ componentOf graph.val second.val := fun eq =>
    cross.2 ((rooted_graph_header_fiber_iff vertices graph second tail).mpr eq)
  exact ⟨fun eq => different (same.trans eq), tail, second.val, same, rfl, cross.1⟩

noncomputable def rootedGraphUnrestrictedHeaderGraph {h : V} (vertices : FiniteListing V)
    (graph : SimpleCoreFamily (RootedReducible h)) : AcyclicHeaderGraph (rootedHeaderOwner (rootedGraphHeaderPartition vertices graph)) :=
  ⟨rootedGraphHeaderEdges vertices graph,
    (fun tail c edge same => edge.2 (congrArg Subtype.val same)), by
      intro first second edge back
      exact condensation_acyclic graph.val _ _ (rooted_graph_header_condensation_projects vertices graph first second edge)
        (reach_map (fun c => componentOf graph.val c.val)
          (rooted_graph_header_condensation_projects vertices graph) back)⟩

theorem rooted_graph_cross_targets_owner {h : V} (vertices : FiniteListing V)
    (graph : SimpleCoreFamily (RootedReducible h)) {a b : V} (edge : graph.val a b)
    (different : (rootedGraphHeaderPartition vertices graph).owner a ≠ (rootedGraphHeaderPartition vertices graph).owner b) :
    b = (rootedGraphHeaderPartition vertices graph).owner b := by
  apply (rooted_graph_canonical_assembly vertices graph).entry a b edge
  intro same
  exact different (congrArg (rootedGraphCanonicalHeader vertices graph) same)

theorem rooted_graph_header_relation_reconstructed {h : V} (vertices : FiniteListing V)
    (graph : SimpleCoreFamily (RootedReducible h)) :
    rootedHeaderAssemblyRelation (rootedGraphHeaderPartition vertices graph) (rootedGraphHeaderRegions vertices graph)
      (rootedGraphUnrestrictedHeaderGraph vertices graph) = graph.val := by
  funext a b
  apply propext
  constructor
  · rintro (⟨c, first, second, left, right, localEdge⟩ | ⟨c, head, cross⟩)
    · simpa only [left, right] using ((rooted_graph_header_region_edge_iff vertices graph c first second).mp localEdge)
    · exact (congrArg (fun target => graph.val a target) head).mpr cross.1
  · intro edge
    let partition := rootedGraphHeaderPartition vertices graph
    by_cases same : partition.owner a = partition.owner b
    · let c := rootedHeaderOwner partition a
      let first : RootedHeaderFiber partition c := ⟨a, rfl⟩
      let second : RootedHeaderFiber partition c := ⟨b, same.symm⟩
      exact Or.inl ⟨c, first, second, rfl, rfl,
        (rooted_graph_header_region_edge_iff vertices graph c first second).mpr edge⟩
    · let c := rootedHeaderOwner partition b
      have head := rooted_graph_cross_targets_owner vertices graph edge same
      exact Or.inr ⟨c, head, (congrArg (fun target => graph.val a target) head).mp edge, same⟩

noncomputable def rootedGraphHeaderGraph {h : V} (vertices : FiniteListing V)
    (graph : SimpleCoreFamily (RootedReducible h)) : RootedHeaderGraph (rootedGraphHeaderPartition vertices graph) :=
  ⟨rootedGraphUnrestrictedHeaderGraph vertices graph, by
    intro c
    have quotient := rooted_header_assembly_quotient (rootedGraphHeaderPartition vertices graph)
      (rootedGraphHeaderRegions vertices graph) (rootedGraphUnrestrictedHeaderGraph vertices graph)
    rw [rooted_graph_header_relation_reconstructed] at quotient
    have path := reach_projects_blocks (label := rootedHeaderOwner (rootedGraphHeaderPartition vertices graph))
      (graph.property.2.1 c.val)
    rw [rooted_header_owner_root, rooted_header_owner_at_header, quotient] at path
    exact path⟩

abbrev RootedHeaderAssemblyData (V : Type u) (h : V) :=
  Sigma (fun partition : RootedHeaderPartition V h => RootedHeaderRegions partition × RootedHeaderGraph partition)

noncomputable def rootedHeaderAssemblyDataListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (RootedHeaderAssemblyData V h) :=
  sigmaListing (rootedHeaderPartitionListing vertices h)
    (fun partition => productListing (rootedHeaderRegionListing vertices partition) (rootedHeaderGraphListing vertices partition))

def rootedHeaderDataToGraph {h : V} (vertices : FiniteListing V) (data : RootedHeaderAssemblyData V h) :
    SimpleCoreFamily (RootedReducible h) := rootedHeaderAssemblyToGraph vertices data.fst data.snd.fst data.snd.snd

noncomputable def rootedGraphToHeaderData {h : V} (vertices : FiniteListing V)
    (graph : SimpleCoreFamily (RootedReducible h)) : RootedHeaderAssemblyData V h :=
  ⟨rootedGraphHeaderPartition vertices graph, rootedGraphHeaderRegions vertices graph, rootedGraphHeaderGraph vertices graph⟩

theorem rooted_graph_header_graph_roundtrip {h : V} (vertices : FiniteListing V)
    (graph : SimpleCoreFamily (RootedReducible h)) :
    rootedHeaderDataToGraph vertices (rootedGraphToHeaderData vertices graph) = graph :=
  Subtype.ext (rooted_graph_header_relation_reconstructed vertices graph)

end ReducibleFlow.Formal

