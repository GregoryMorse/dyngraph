module
public import SourcePoolAssemblyValidity

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def sourceCoreCanonicalHeader {h : V} (vertices : FiniteListing V) (core : RootSourceCore V h) :
    Component core.val → V :=
  Classical.choose (canonical_assembly_exists vertices.elements vertices.complete core.property.1 core.property.2.2.2)

theorem source_core_canonical_assembly {h : V} (vertices : FiniteListing V) (core : RootSourceCore V h) :
    RegionAssembly core.val h (componentOf core.val) (sourceCoreCanonicalHeader vertices core) :=
  Classical.choose_spec (canonical_assembly_exists vertices.elements vertices.complete core.property.1 core.property.2.2.2)

noncomputable def sourceCorePartition {h : V} (vertices : FiniteListing V) (core : RootSourceCore V h) :
    PointedPartition V h where
  owner := fun v => sourceCoreCanonicalHeader vertices core (componentOf core.val v)
  root := (source_core_canonical_assembly vertices core).root_header
  noRoot := by
    intro v different same
    have component : componentOf core.val v = componentOf core.val h :=
      ((source_core_canonical_assembly vertices core).header_in (componentOf core.val v)).symm.trans
        (congrArg (componentOf core.val) same)
    exact different (source_reach_only core.property.2.2.1 (component_eq_iff.mp component).1)
  idempotent := by
    intro v
    exact congrArg (sourceCoreCanonicalHeader vertices core)
      ((source_core_canonical_assembly vertices core).header_in (componentOf core.val v))

theorem source_core_partition_owner_component {h : V} (vertices : FiniteListing V) (core : RootSourceCore V h) (v : V) :
    componentOf core.val ((sourceCorePartition vertices core).owner v) = componentOf core.val v :=
  (source_core_canonical_assembly vertices core).header_in (componentOf core.val v)

theorem source_core_partition_scc_iff {h : V} (vertices : FiniteListing V) (core : RootSourceCore V h) (a b : V) :
    (sourceCorePartition vertices core).owner a = (sourceCorePartition vertices core).owner b ↔ SameSCC core.val a b := by
  constructor
  · intro same
    exact component_eq_iff.mp ((source_core_partition_owner_component vertices core a).symm.trans
      ((congrArg (componentOf core.val) same).trans (source_core_partition_owner_component vertices core b)))
  · intro same
    exact congrArg (sourceCoreCanonicalHeader vertices core) (component_eq_iff.mpr same)

theorem source_core_partition_fiber_iff {h : V} (vertices : FiniteListing V) (core : RootSourceCore V h)
    (c : PartitionRoot (sourceCorePartition vertices core)) (v : V) :
    (sourceCorePartition vertices core).owner v = c.val ↔ componentOf core.val v = componentOf core.val c.val := by
  have owners : (sourceCorePartition vertices core).owner v = c.val ↔
      (sourceCorePartition vertices core).owner v = (sourceCorePartition vertices core).owner c.val := by
    rw [c.property.2]
  exact owners.trans ((source_core_partition_scc_iff vertices core v c.val).trans component_eq_iff.symm)

def sourceCoreFiberLabels {h : V} (vertices : FiniteListing V) (core : RootSourceCore V h)
    (c : PartitionRoot (sourceCorePartition vertices core)) :
    LabelIso (PartitionFiber (sourceCorePartition vertices core) c)
      {v : V // componentOf core.val v = componentOf core.val c.val} where
  forward := fun v => ⟨v.val, (source_core_partition_fiber_iff vertices core c v.val).mp v.property⟩
  backward := fun v => ⟨v.val, (source_core_partition_fiber_iff vertices core c v.val).mpr v.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

noncomputable def sourceCoreSCCRegion {h : V} (vertices : FiniteListing V) (core : RootSourceCore V h)
    (c : PartitionRoot (sourceCorePartition vertices core)) :
    StrongRootedGraph {v : V // componentOf core.val v = componentOf core.val c.val} ⟨c.val, rfl⟩ := by
  let region := source_core_canonical_assembly vertices core
  have strong : Strong (inducedRelation core.val (fun v => componentOf core.val v = componentOf core.val c.val)) := by
    intro a b
    have path := region.strong a.val b.val (a.property.trans b.property.symm)
    rw [a.property] at path
    exact (reach_induced_iff a b).mpr path
  have root : sourceCoreCanonicalHeader vertices core (componentOf core.val c.val) = c.val := c.property.2
  have collapse := region.reducible (componentOf core.val c.val)
  have roots : (⟨sourceCoreCanonicalHeader vertices core (componentOf core.val c.val),
      region.header_in (componentOf core.val c.val)⟩ : {v : V // componentOf core.val v = componentOf core.val c.val}) =
      ⟨c.val, rfl⟩ := Subtype.ext root
  exact ⟨inducedRelation core.val (fun v => componentOf core.val v = componentOf core.val c.val),
    strong, fun v => core.property.2.1 v.val, roots ▸ collapse⟩

noncomputable def sourceCoreRegions {h : V} (vertices : FiniteListing V) (core : RootSourceCore V h) :
    PartitionRegions (sourceCorePartition vertices core) := fun c =>
  transportStrongRootedGraph (sourceCoreFiberLabels vertices core c).symm
    (partitionFiberListing vertices (sourceCorePartition vertices core) c) (Subtype.ext rfl)
    (sourceCoreSCCRegion vertices core c)

theorem source_core_region_edge_iff {h : V} (vertices : FiniteListing V) (core : RootSourceCore V h)
    (c : PartitionRoot (sourceCorePartition vertices core)) (a b : PartitionFiber (sourceCorePartition vertices core) c) :
    (sourceCoreRegions vertices core c).val a b ↔ core.val a.val b.val := Iff.rfl

end ReducibleFlow.Formal

