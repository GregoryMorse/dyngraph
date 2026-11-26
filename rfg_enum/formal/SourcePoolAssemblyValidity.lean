module
public import SourcePoolAssemblyQuotient
public import GraphRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem source_pool_assembly_fibers_strong {h : V} (partition : PointedPartition V h)
    (regions : PartitionRegions partition) (graph : PoolHeaderGraph Unit (regionAssemblyHeaderOwner partition))
    (a b : V) (same : sourcePoolAssemblyLabel partition a = sourcePoolAssemblyLabel partition b) :
    Reach (inside (sourcePoolAssemblyRelation partition regions graph)
      (fun v => sourcePoolAssemblyLabel partition v = sourcePoolAssemblyLabel partition a)) a b := by
  classical
  by_cases different : a ≠ h
  · let c := partitionBlock partition a different
    let first : PartitionFiber partition c := ⟨a, rfl⟩
    let second : PartitionFiber partition c :=
      ⟨b, ((source_pool_assembly_labels_equal_iff partition a b).mp same).symm⟩
    have labels : ∀ v : PartitionFiber partition c,
        sourcePoolAssemblyLabel partition v.val = sourcePoolAssemblyLabel partition a := by
      intro v
      exact (source_pool_assembly_labels_equal_iff partition v.val a).mpr v.property
    exact reach_map Subtype.val
      (fun first second edge => ⟨labels first, labels second,
        (source_pool_assembly_local_iff partition regions graph c first second).mpr edge⟩)
      ((regions c).property.1 first second)
  · have root : a = h := Classical.not_not.mp different
    subst a
    rw [source_pool_assembly_label_root] at same
    have second := (source_pool_assembly_label_inr_iff partition b).mp same.symm
    subst b
    exact Reach.refl

def sourcePoolAssemblyRegionIso {h : V} (partition : PointedPartition V h) (regions : PartitionRegions partition)
    (graph : PoolHeaderGraph Unit (regionAssemblyHeaderOwner partition)) (c : PartitionRoot partition) :
    GraphIso (regions c).val
      (inducedRelation (sourcePoolAssemblyRelation partition regions graph)
        (fun v => sourcePoolAssemblyLabel partition v = .inl c)) where
  forward := fun v => ⟨v.val, (source_pool_assembly_label_inl_iff partition v.val c).mpr v.property⟩
  backward := fun v => ⟨v.val, (source_pool_assembly_label_inl_iff partition v.val c).mp v.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl
  edge_iff := fun first second => (source_pool_assembly_local_iff partition regions graph c first second).symm

theorem source_pool_assembly_regions_reducible {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (regions : PartitionRegions partition)
    (graph : PoolHeaderGraph Unit (regionAssemblyHeaderOwner partition))
    (c : Sum (PartitionRoot partition) Unit) :
    T1T2Collapse (inducedRelation (sourcePoolAssemblyRelation partition regions graph)
      (fun v => sourcePoolAssemblyLabel partition v = c))
      ⟨sourcePoolAssemblyHeader partition c, source_pool_assembly_header_in partition c⟩ := by
  cases c with
  | inl c =>
    let iso := sourcePoolAssemblyRegionIso partition regions graph c
    let localVertices := subtypeListing vertices (fun v => sourcePoolAssemblyLabel partition v = .inl c)
    have flow := iso_flow iso ((regions c).property.1 (partitionFiberRoot partition c))
    have hu := iso_hu iso (collapse_hu (regions c).property.2.2)
    exact (finite_collapse_iff_hu localVertices.elements localVertices.complete flow).mpr hu
  | inr tag =>
    cases tag
    apply singleton_collapse
    intro v
    exact Subtype.ext ((source_pool_assembly_label_inr_iff partition v.val).mp v.property)

theorem source_pool_assembly_valid {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (regions : PartitionRegions partition)
    (graph : ReachablePoolHeaderGraph Unit (regionAssemblyHeaderOwner partition)) :
    RegionAssembly (sourcePoolAssemblyRelation partition regions graph.val) h
      (sourcePoolAssemblyLabel partition) (sourcePoolAssemblyHeader partition) where
  header_in := source_pool_assembly_header_in partition
  root_header := by rw [source_pool_assembly_label_root]; rfl
  strong := source_pool_assembly_fibers_strong partition regions graph.val
  reducible := source_pool_assembly_regions_reducible vertices partition regions graph.val
  entry := fun _ _ edge different => source_pool_assembly_cross_targets_header partition regions graph.val edge different
  acyclic := source_pool_assembly_quotient_acyclic partition regions graph.val
  reachable := source_pool_assembly_quotient_reachable partition regions graph

def sourcePoolAssemblyToCore {h : V} (vertices : FiniteListing V) (partition : PointedPartition V h)
    (regions : PartitionRegions partition) (graph : ReachablePoolHeaderGraph Unit (regionAssemblyHeaderOwner partition)) :
    RootSourceCore V h :=
  ⟨sourcePoolAssemblyRelation partition regions graph.val,
    assembly_flow (source_pool_assembly_valid vertices partition regions graph),
    source_pool_assembly_loopless partition regions graph.val,
    source_pool_assembly_source partition regions graph.val,
    assembly_reducible vertices.elements vertices.complete (source_pool_assembly_valid vertices partition regions graph)⟩

theorem source_pool_assembly_actual_scc_iff {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (regions : PartitionRegions partition)
    (graph : ReachablePoolHeaderGraph Unit (regionAssemblyHeaderOwner partition)) (a b : V) :
    SameSCC (sourcePoolAssemblyToCore vertices partition regions graph).val a b ↔ partition.owner a = partition.owner b :=
  (assembly_scc_iff (source_pool_assembly_valid vertices partition regions graph)).trans
    (source_pool_assembly_labels_equal_iff partition a b)

end ReducibleFlow.Formal

