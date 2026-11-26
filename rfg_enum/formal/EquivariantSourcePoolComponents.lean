module
public import EquivariantPointedPartitionActions
public import EquivariantPoolReachability

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def PointedPartitionRegionsInvariant {h : V} (partition : PointedPartition V h)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (commutes : ∀ vertex, partition.owner (permutation.forward vertex) = permutation.forward (partition.owner vertex))
    (regions : PartitionRegions partition) : Prop :=
  ∀ (c : PartitionRoot partition) (a b : PartitionFiber partition c),
    (regions c).val a b ↔
      (regions ((pointedPartitionRootPermutation partition permutation fixed commutes).forward c)).val
        ((pointedPartitionFiberStep partition permutation fixed commutes c).forward a)
        ((pointedPartitionFiberStep partition permutation fixed commutes c).forward b)

def sourceRootPoolPermutation : LabelIso Unit Unit :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩

theorem source_pool_assembly_regions_invariant {h : V} (partition : PointedPartition V h)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (commutes : ∀ vertex, partition.owner (permutation.forward vertex) = permutation.forward (partition.owner vertex))
    (regions : PartitionRegions partition) (graph : PoolHeaderGraph Unit (regionAssemblyHeaderOwner partition))
    (invariant : PermutationInvariant permutation (sourcePoolAssemblyRelation partition regions graph)) :
    PointedPartitionRegionsInvariant partition permutation fixed commutes regions := by
  intro c a b
  exact (source_pool_assembly_local_iff partition regions graph c a b).symm.trans
    ((invariant a.val b.val).trans
      (source_pool_assembly_local_iff partition regions graph
        ((pointedPartitionRootPermutation partition permutation fixed commutes).forward c)
        ((pointedPartitionFiberStep partition permutation fixed commutes c).forward a)
        ((pointedPartitionFiberStep partition permutation fixed commutes c).forward b)))

theorem source_pool_assembly_header_edges_invariant {h : V} (partition : PointedPartition V h)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (commutes : ∀ vertex, partition.owner (permutation.forward vertex) = permutation.forward (partition.owner vertex))
    (regions : PartitionRegions partition) (graph : PoolHeaderGraph Unit (regionAssemblyHeaderOwner partition))
    (invariant : PermutationInvariant permutation (sourcePoolAssemblyRelation partition regions graph))
    (tail : RootComplement h) (c : PartitionRoot partition) :
    graph.fst.val tail c ↔
      graph.fst.val ((fixedRootComplementPermutation permutation h fixed).forward tail)
        ((pointedPartitionRootPermutation partition permutation fixed commutes).forward c) := by
  classical
  by_cases same : regionAssemblyHeaderOwner partition tail = c
  · have nextSame := (pointed_partition_header_owner_commutes partition permutation fixed commutes tail).symm.trans
      (congrArg (pointedPartitionRootPermutation partition permutation fixed commutes).forward same)
    exact ⟨fun edge => False.elim (graph.fst.property.1 tail c edge same),
      fun edge => False.elim (graph.fst.property.1 _ _ edge nextSame)⟩
  · have nextDifferent :
        regionAssemblyHeaderOwner partition ((fixedRootComplementPermutation permutation h fixed).forward tail) ≠
          (pointedPartitionRootPermutation partition permutation fixed commutes).forward c := by
      intro nextSame
      exact same (label_iso_injective (pointedPartitionRootPermutation partition permutation fixed commutes)
        ((pointed_partition_header_owner_commutes partition permutation fixed commutes tail).trans nextSame))
    exact (source_pool_assembly_cross_edge_iff partition regions graph tail c same).symm.trans
      ((invariant tail.val c.val).trans (source_pool_assembly_cross_edge_iff partition regions graph
        ((fixedRootComplementPermutation permutation h fixed).forward tail)
        ((pointedPartitionRootPermutation partition permutation fixed commutes).forward c) nextDifferent))

theorem source_pool_assembly_root_feeds_invariant {h : V} (partition : PointedPartition V h)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (commutes : ∀ vertex, partition.owner (permutation.forward vertex) = permutation.forward (partition.owner vertex))
    (regions : PartitionRegions partition) (graph : PoolHeaderGraph Unit (regionAssemblyHeaderOwner partition))
    (invariant : PermutationInvariant permutation (sourcePoolAssemblyRelation partition regions graph))
    (c : PartitionRoot partition) :
    graph.snd () c ↔ graph.snd () ((pointedPartitionRootPermutation partition permutation fixed commutes).forward c) := by
  have rootInvariant := invariant h c.val
  rw [fixed] at rootInvariant
  exact (source_pool_assembly_root_edge_iff partition regions graph c).symm.trans
    (rootInvariant.trans (source_pool_assembly_root_edge_iff partition regions graph
      ((pointedPartitionRootPermutation partition permutation fixed commutes).forward c)))

theorem source_pool_assembly_header_graph_invariant {h : V} (partition : PointedPartition V h)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (commutes : ∀ vertex, partition.owner (permutation.forward vertex) = permutation.forward (partition.owner vertex))
    (regions : PartitionRegions partition) (graph : PoolHeaderGraph Unit (regionAssemblyHeaderOwner partition))
    (invariant : PermutationInvariant permutation (sourcePoolAssemblyRelation partition regions graph)) :
    PoolHeaderPermutationInvariant (regionAssemblyHeaderOwner partition)
      (fixedRootComplementPermutation permutation h fixed)
      (pointedPartitionRootPermutation partition permutation fixed commutes) sourceRootPoolPermutation graph := by
  constructor
  · exact source_pool_assembly_header_edges_invariant partition permutation fixed commutes regions graph invariant
  · intro pool c
    cases pool
    exact source_pool_assembly_root_feeds_invariant partition permutation fixed commutes regions graph invariant c

end ReducibleFlow.Formal

