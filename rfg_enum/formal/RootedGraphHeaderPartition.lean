module
public import RootedHeaderAssemblyValidity

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def rootedGraphCanonicalHeader {h : V} (vertices : FiniteListing V)
    (graph : SimpleCoreFamily (RootedReducible h)) : Component graph.val → V :=
  Classical.choose (canonical_assembly_exists vertices.elements vertices.complete graph.property.2.1 graph.property.2.2)

theorem rooted_graph_canonical_assembly {h : V} (vertices : FiniteListing V)
    (graph : SimpleCoreFamily (RootedReducible h)) :
    RegionAssembly graph.val h (componentOf graph.val) (rootedGraphCanonicalHeader vertices graph) :=
  Classical.choose_spec (canonical_assembly_exists vertices.elements vertices.complete graph.property.2.1 graph.property.2.2)

noncomputable def rootedGraphHeaderPartition {h : V} (vertices : FiniteListing V)
    (graph : SimpleCoreFamily (RootedReducible h)) : RootedHeaderPartition V h where
  owner := fun v => rootedGraphCanonicalHeader vertices graph (componentOf graph.val v)
  root := (rooted_graph_canonical_assembly vertices graph).root_header
  idempotent := fun v => congrArg (rootedGraphCanonicalHeader vertices graph)
    ((rooted_graph_canonical_assembly vertices graph).header_in (componentOf graph.val v))

theorem rooted_graph_header_owner_component {h : V} (vertices : FiniteListing V)
    (graph : SimpleCoreFamily (RootedReducible h)) (v : V) :
    componentOf graph.val ((rootedGraphHeaderPartition vertices graph).owner v) = componentOf graph.val v :=
  (rooted_graph_canonical_assembly vertices graph).header_in (componentOf graph.val v)

theorem rooted_graph_header_partition_scc_iff {h : V} (vertices : FiniteListing V)
    (graph : SimpleCoreFamily (RootedReducible h)) (a b : V) :
    (rootedGraphHeaderPartition vertices graph).owner a = (rootedGraphHeaderPartition vertices graph).owner b ↔
      SameSCC graph.val a b := by
  constructor
  · intro same
    exact component_eq_iff.mp ((rooted_graph_header_owner_component vertices graph a).symm.trans
      ((congrArg (componentOf graph.val) same).trans (rooted_graph_header_owner_component vertices graph b)))
  · intro same
    exact congrArg (rootedGraphCanonicalHeader vertices graph) (component_eq_iff.mpr same)

theorem rooted_graph_header_fiber_iff {h : V} (vertices : FiniteListing V)
    (graph : SimpleCoreFamily (RootedReducible h)) (c : RootedHeader (rootedGraphHeaderPartition vertices graph)) (v : V) :
    (rootedGraphHeaderPartition vertices graph).owner v = c.val ↔
      componentOf graph.val v = componentOf graph.val c.val := by
  have owners : (rootedGraphHeaderPartition vertices graph).owner v = c.val ↔
      (rootedGraphHeaderPartition vertices graph).owner v = (rootedGraphHeaderPartition vertices graph).owner c.val := by
    rw [c.property]
  exact owners.trans ((rooted_graph_header_partition_scc_iff vertices graph v c.val).trans component_eq_iff.symm)

def rootedGraphHeaderFiberLabels {h : V} (vertices : FiniteListing V)
    (graph : SimpleCoreFamily (RootedReducible h)) (c : RootedHeader (rootedGraphHeaderPartition vertices graph)) :
    LabelIso (RootedHeaderFiber (rootedGraphHeaderPartition vertices graph) c)
      {v : V // componentOf graph.val v = componentOf graph.val c.val} where
  forward := fun v => ⟨v.val, (rooted_graph_header_fiber_iff vertices graph c v.val).mp v.property⟩
  backward := fun v => ⟨v.val, (rooted_graph_header_fiber_iff vertices graph c v.val).mpr v.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

noncomputable def rootedGraphSCCRegion {h : V} (vertices : FiniteListing V)
    (graph : SimpleCoreFamily (RootedReducible h)) (c : RootedHeader (rootedGraphHeaderPartition vertices graph)) :
    StrongRootedGraph {v : V // componentOf graph.val v = componentOf graph.val c.val} ⟨c.val, rfl⟩ := by
  let region := rooted_graph_canonical_assembly vertices graph
  have strong : Strong (inducedRelation graph.val (fun v => componentOf graph.val v = componentOf graph.val c.val)) := by
    intro a b
    have path := region.strong a.val b.val (a.property.trans b.property.symm)
    rw [a.property] at path
    exact (reach_induced_iff a b).mpr path
  have roots : (⟨rootedGraphCanonicalHeader vertices graph (componentOf graph.val c.val),
      region.header_in (componentOf graph.val c.val)⟩ : {v : V // componentOf graph.val v = componentOf graph.val c.val}) =
      ⟨c.val, rfl⟩ := Subtype.ext c.property
  exact ⟨inducedRelation graph.val (fun v => componentOf graph.val v = componentOf graph.val c.val),
    strong, fun v => graph.property.1 v.val, roots ▸ region.reducible (componentOf graph.val c.val)⟩

noncomputable def rootedGraphHeaderRegions {h : V} (vertices : FiniteListing V)
    (graph : SimpleCoreFamily (RootedReducible h)) : RootedHeaderRegions (rootedGraphHeaderPartition vertices graph) := fun c =>
  transportStrongRootedGraph (rootedGraphHeaderFiberLabels vertices graph c).symm
    (rootedHeaderFiberListing vertices (rootedGraphHeaderPartition vertices graph) c) (Subtype.ext rfl)
    (rootedGraphSCCRegion vertices graph c)

theorem rooted_graph_header_region_edge_iff {h : V} (vertices : FiniteListing V)
    (graph : SimpleCoreFamily (RootedReducible h)) (c : RootedHeader (rootedGraphHeaderPartition vertices graph))
    (a b : RootedHeaderFiber (rootedGraphHeaderPartition vertices graph) c) :
    (rootedGraphHeaderRegions vertices graph c).val a b ↔ graph.val a.val b.val := Iff.rfl

end ReducibleFlow.Formal

