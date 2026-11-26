module
public import RootedHeaderAssemblies
public import DAGLayers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem rooted_header_assembly_quotient {h : V} (partition : RootedHeaderPartition V h)
    (regions : RootedHeaderRegions partition) (graph : AcyclicHeaderGraph (rootedHeaderOwner partition)) :
    BlockCross (rootedHeaderAssemblyRelation partition regions graph) (rootedHeaderOwner partition) =
      headerCondensation (rootedHeaderOwner partition) graph.val := by
  funext c d
  apply propext
  constructor
  · rintro ⟨different, a, b, first, second, edge⟩
    rcases edge with ⟨e, x, y, left, right, _⟩ | ⟨e, head, cross⟩
    · have same : rootedHeaderOwner partition a = rootedHeaderOwner partition b := Subtype.ext
        ((congrArg partition.owner left).trans
          (x.property.trans (y.property.symm.trans (congrArg partition.owner right).symm)))
      exact False.elim (different (first.symm.trans (same.trans second)))
    · have heads : e = d := (rooted_header_owner_at_header partition e).symm.trans
        ((congrArg (rootedHeaderOwner partition) head).symm.trans second)
      exact ⟨a, first, heads ▸ cross⟩
  · rintro ⟨a, owner, cross⟩
    have different : c ≠ d := fun same => graph.property.1 a d cross (owner.trans same)
    exact ⟨different, a, d.val, owner, rooted_header_owner_at_header partition d, Or.inr ⟨d, rfl, cross⟩⟩

theorem rooted_header_assembly_fibers_strong {h : V} (partition : RootedHeaderPartition V h)
    (regions : RootedHeaderRegions partition) (graph : AcyclicHeaderGraph (rootedHeaderOwner partition))
    (a b : V) (same : rootedHeaderOwner partition a = rootedHeaderOwner partition b) :
    Reach (inside (rootedHeaderAssemblyRelation partition regions graph)
      (fun v => rootedHeaderOwner partition v = rootedHeaderOwner partition a)) a b := by
  let c := rootedHeaderOwner partition a
  let first : RootedHeaderFiber partition c := ⟨a, rfl⟩
  let second : RootedHeaderFiber partition c := ⟨b, (congrArg Subtype.val same).symm⟩
  have label : ∀ v : RootedHeaderFiber partition c, rootedHeaderOwner partition v.val = rootedHeaderOwner partition a :=
    fun v => Subtype.ext v.property
  exact reach_map Subtype.val
    (fun x y edge => ⟨label x, label y, (rooted_header_assembly_local_iff partition regions graph c x y).mpr edge⟩)
    ((regions c).property.1 first second)

def rootedHeaderAssemblyRegionIso {h : V} (partition : RootedHeaderPartition V h)
    (regions : RootedHeaderRegions partition) (graph : AcyclicHeaderGraph (rootedHeaderOwner partition))
    (c : RootedHeader partition) :
    GraphIso (regions c).val
      (inducedRelation (rootedHeaderAssemblyRelation partition regions graph) (fun v => rootedHeaderOwner partition v = c)) where
  forward := fun v => ⟨v.val, Subtype.ext v.property⟩
  backward := fun v => ⟨v.val, congrArg Subtype.val v.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl
  edge_iff := fun a b => (rooted_header_assembly_local_iff partition regions graph c a b).symm

theorem rooted_header_assembly_regions_reducible {h : V} (vertices : FiniteListing V)
    (partition : RootedHeaderPartition V h) (regions : RootedHeaderRegions partition)
    (graph : AcyclicHeaderGraph (rootedHeaderOwner partition)) (c : RootedHeader partition) :
    T1T2Collapse (inducedRelation (rootedHeaderAssemblyRelation partition regions graph)
      (fun v => rootedHeaderOwner partition v = c)) ⟨c.val, rooted_header_owner_at_header partition c⟩ := by
  let iso := rootedHeaderAssemblyRegionIso partition regions graph c
  let localVertices := subtypeListing vertices (fun v => rootedHeaderOwner partition v = c)
  have flow := iso_flow iso ((regions c).property.1 (rootedHeaderFiberRoot partition c))
  have hu := iso_hu iso (collapse_hu (regions c).property.2.2)
  exact (finite_collapse_iff_hu localVertices.elements localVertices.complete flow).mpr hu

theorem rooted_header_assembly_cross_targets_header {h : V} (partition : RootedHeaderPartition V h)
    (regions : RootedHeaderRegions partition) (graph : AcyclicHeaderGraph (rootedHeaderOwner partition))
    (a b : V) (edge : rootedHeaderAssemblyRelation partition regions graph a b)
    (different : rootedHeaderOwner partition a ≠ rootedHeaderOwner partition b) :
    b = (rootedHeaderOwner partition b).val := by
  rcases edge with ⟨c, first, second, left, right, _⟩ | ⟨c, head, _⟩
  · exact False.elim (different (Subtype.ext ((congrArg partition.owner left).trans
      (first.property.trans (second.property.symm.trans (congrArg partition.owner right).symm)))))
  · exact ((congrArg partition.owner head).trans (c.property.trans head.symm)).symm

theorem rooted_header_assembly_valid {h : V} (vertices : FiniteListing V)
    (partition : RootedHeaderPartition V h) (regions : RootedHeaderRegions partition) (graph : RootedHeaderGraph partition) :
    RegionAssembly (rootedHeaderAssemblyRelation partition regions graph.val) h (rootedHeaderOwner partition) Subtype.val where
  header_in := rooted_header_owner_at_header partition
  root_header := partition.root
  strong := rooted_header_assembly_fibers_strong partition regions graph.val
  reducible := rooted_header_assembly_regions_reducible vertices partition regions graph.val
  entry := rooted_header_assembly_cross_targets_header partition regions graph.val
  acyclic := by rw [rooted_header_assembly_quotient]; exact graph.val.property.2
  reachable := by rw [rooted_header_assembly_quotient, rooted_header_owner_root]; exact graph.property

def rootedHeaderAssemblyToGraph {h : V} (vertices : FiniteListing V)
    (partition : RootedHeaderPartition V h) (regions : RootedHeaderRegions partition) (graph : RootedHeaderGraph partition) :
    SimpleCoreFamily (RootedReducible h) :=
  ⟨rootedHeaderAssemblyRelation partition regions graph.val,
    rooted_header_assembly_loopless partition regions graph.val,
    assembly_flow (rooted_header_assembly_valid vertices partition regions graph),
    assembly_reducible vertices.elements vertices.complete (rooted_header_assembly_valid vertices partition regions graph)⟩

theorem rooted_header_assembly_actual_scc_iff {h : V} (vertices : FiniteListing V)
    (partition : RootedHeaderPartition V h) (regions : RootedHeaderRegions partition) (graph : RootedHeaderGraph partition)
    (a b : V) :
    SameSCC (rootedHeaderAssemblyToGraph vertices partition regions graph).val a b ↔ partition.owner a = partition.owner b :=
  (assembly_scc_iff (rooted_header_assembly_valid vertices partition regions graph)).trans
    ⟨fun same => congrArg Subtype.val same, fun same => Subtype.ext same⟩

theorem rooted_header_graph_root_source {h : V} (partition : RootedHeaderPartition V h) (graph : RootedHeaderGraph partition) :
    Source (headerCondensation (rootedHeaderOwner partition) graph.val.val) (rootedHeaderRoot partition) :=
  acyclic_flow_source graph.val.property.2 graph.property

end ReducibleFlow.Formal

