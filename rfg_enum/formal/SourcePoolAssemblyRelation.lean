module
public import PooledRegionAssemblies
public import RegionAssembly
public import RootRegionBijection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem partition_fiber_vertex_nonroot {h : V} (partition : PointedPartition V h)
    (c : PartitionRoot partition) (v : PartitionFiber partition c) : v.val ≠ h := by
  intro same
  have owner := v.property
  rw [same, partition.root] at owner
  exact c.property.1 owner.symm

def sourcePoolAssemblyRelation {h : V} (partition : PointedPartition V h) (regions : PartitionRegions partition)
    (graph : PoolHeaderGraph Unit (regionAssemblyHeaderOwner partition)) (a b : V) : Prop :=
  (a = h ∧ ∃ c : PartitionRoot partition, graph.snd () c ∧ b = c.val) ∨
  (∃ c : PartitionRoot partition, ∃ first second : PartitionFiber partition c,
    a = first.val ∧ b = second.val ∧ (regions c).val first second) ∨
  (∃ tail : {v : V // v ≠ h}, ∃ c : PartitionRoot partition,
    a = tail.val ∧ b = c.val ∧ graph.fst.val tail c)

theorem source_pool_assembly_source {h : V} (partition : PointedPartition V h) (regions : PartitionRegions partition)
    (graph : PoolHeaderGraph Unit (regionAssemblyHeaderOwner partition)) :
    Source (sourcePoolAssemblyRelation partition regions graph) h := by
  intro a edge
  rcases edge with ⟨_, c, _, same⟩ | ⟨c, first, second, _, same, _⟩ | ⟨tail, c, _, same, _⟩
  · exact c.property.1 same.symm
  · exact partition_fiber_vertex_nonroot partition c second same.symm
  · exact c.property.1 same.symm

theorem source_pool_assembly_local_iff {h : V} (partition : PointedPartition V h) (regions : PartitionRegions partition)
    (graph : PoolHeaderGraph Unit (regionAssemblyHeaderOwner partition)) (c : PartitionRoot partition)
    (first second : PartitionFiber partition c) :
    sourcePoolAssemblyRelation partition regions graph first.val second.val ↔ (regions c).val first second := by
  constructor
  · intro edge
    rcases edge with ⟨same, _⟩ | ⟨d, a, b, firstEq, secondEq, localEdge⟩ | ⟨tail, d, firstEq, secondEq, cross⟩
    · exact False.elim (partition_fiber_vertex_nonroot partition c first same)
    · have headers : c = d := Subtype.ext
        (first.property.symm.trans ((congrArg partition.owner firstEq).trans a.property))
      subst d
      have left : first = a := Subtype.ext firstEq
      have right : second = b := Subtype.ext secondEq
      exact left.symm ▸ right.symm ▸ localEdge
    · have own : regionAssemblyHeaderOwner partition tail = d := by
        apply Subtype.ext
        change partition.owner tail.val = d.val
        exact (congrArg partition.owner firstEq).symm.trans
          (first.property.trans (second.property.symm.trans ((congrArg partition.owner secondEq).trans d.property.2)))
      exact False.elim (graph.fst.property.1 tail d cross own)
  · intro edge
    exact Or.inr (Or.inl ⟨c, first, second, rfl, rfl, edge⟩)

theorem source_pool_assembly_loopless {h : V} (partition : PointedPartition V h) (regions : PartitionRegions partition)
    (graph : PoolHeaderGraph Unit (regionAssemblyHeaderOwner partition)) :
    Loopless (sourcePoolAssemblyRelation partition regions graph) := by
  intro v edge
  by_cases different : v ≠ h
  · let c := partitionBlock partition v different
    let vertex : PartitionFiber partition c := ⟨v, rfl⟩
    exact (regions c).property.2.1 vertex
      ((source_pool_assembly_local_iff partition regions graph c vertex vertex).mp edge)
  · have same : v = h := Classical.not_not.mp different
    subst v
    exact source_pool_assembly_source partition regions graph h edge

theorem source_pool_assembly_root_edge_iff {h : V} (partition : PointedPartition V h) (regions : PartitionRegions partition)
    (graph : PoolHeaderGraph Unit (regionAssemblyHeaderOwner partition)) (c : PartitionRoot partition) :
    sourcePoolAssemblyRelation partition regions graph h c.val ↔ graph.snd () c := by
  constructor
  · intro edge
    rcases edge with ⟨_, d, feed, same⟩ | ⟨d, first, second, same, _⟩ | ⟨tail, d, same, _⟩
    · have labels : c = d := Subtype.ext same
      exact labels.symm ▸ feed
    · exact False.elim (partition_fiber_vertex_nonroot partition d first same.symm)
    · exact False.elim (tail.property same.symm)
  · intro feed
    exact Or.inl ⟨rfl, c, feed, rfl⟩

theorem source_pool_assembly_cross_edge_iff {h : V} (partition : PointedPartition V h) (regions : PartitionRegions partition)
    (graph : PoolHeaderGraph Unit (regionAssemblyHeaderOwner partition)) (tail : {v : V // v ≠ h})
    (c : PartitionRoot partition) (different : regionAssemblyHeaderOwner partition tail ≠ c) :
    sourcePoolAssemblyRelation partition regions graph tail.val c.val ↔ graph.fst.val tail c := by
  constructor
  · intro edge
    rcases edge with ⟨same, _⟩ | ⟨d, first, second, tailEq, headEq, _⟩ | ⟨other, d, tailEq, headEq, cross⟩
    · exact False.elim (tail.property same)
    · have same : regionAssemblyHeaderOwner partition tail = c := by
        apply Subtype.ext
        change partition.owner tail.val = c.val
        exact (congrArg partition.owner tailEq).trans
          (first.property.trans (second.property.symm.trans ((congrArg partition.owner headEq).symm.trans c.property.2)))
      exact False.elim (different same)
    · have tails : tail = other := Subtype.ext tailEq
      have heads : c = d := Subtype.ext headEq
      exact tails.symm ▸ heads.symm ▸ cross
  · intro edge
    exact Or.inr (Or.inr ⟨tail, c, rfl, rfl, edge⟩)

end ReducibleFlow.Formal

