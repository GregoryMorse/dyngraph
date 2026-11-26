module
public import EquivariantSourcePoolComponents
public import FinitePermutationForwardClosure

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem source_pool_assembly_component_forward {h : V} (partition : PointedPartition V h)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (commutes : ∀ vertex, partition.owner (permutation.forward vertex) = permutation.forward (partition.owner vertex))
    (regions : PartitionRegions partition) (graph : PoolHeaderGraph Unit (regionAssemblyHeaderOwner partition))
    (regionInvariant : PointedPartitionRegionsInvariant partition permutation fixed commutes regions)
    (headerInvariant : PoolHeaderPermutationInvariant (regionAssemblyHeaderOwner partition)
      (fixedRootComplementPermutation permutation h fixed)
      (pointedPartitionRootPermutation partition permutation fixed commutes) sourceRootPoolPermutation graph)
    (a b : V) (edge : sourcePoolAssemblyRelation partition regions graph a b) :
    sourcePoolAssemblyRelation partition regions graph (permutation.forward a) (permutation.forward b) := by
  rcases edge with ⟨atRoot, c, feed, atHeader⟩ | ⟨c, first, second, firstEq, secondEq, localEdge⟩ |
    ⟨tail, c, tailEq, headEq, crossEdge⟩
  · exact Or.inl ⟨(congrArg permutation.forward atRoot).trans fixed,
      (pointedPartitionRootPermutation partition permutation fixed commutes).forward c,
      (headerInvariant.2 () c).mp feed, congrArg permutation.forward atHeader⟩
  · exact Or.inr (Or.inl ⟨(pointedPartitionRootPermutation partition permutation fixed commutes).forward c,
      (pointedPartitionFiberStep partition permutation fixed commutes c).forward first,
      (pointedPartitionFiberStep partition permutation fixed commutes c).forward second,
      congrArg permutation.forward firstEq, congrArg permutation.forward secondEq,
      (regionInvariant c first second).mp localEdge⟩)
  · exact Or.inr (Or.inr ⟨(fixedRootComplementPermutation permutation h fixed).forward tail,
      (pointedPartitionRootPermutation partition permutation fixed commutes).forward c,
      congrArg permutation.forward tailEq, congrArg permutation.forward headEq,
      (headerInvariant.1 tail c).mp crossEdge⟩)

theorem source_pool_assembly_invariant_of_components {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (commutes : ∀ vertex, partition.owner (permutation.forward vertex) = permutation.forward (partition.owner vertex))
    (regions : PartitionRegions partition) (graph : PoolHeaderGraph Unit (regionAssemblyHeaderOwner partition))
    (regionInvariant : PointedPartitionRegionsInvariant partition permutation fixed commutes regions)
    (headerInvariant : PoolHeaderPermutationInvariant (regionAssemblyHeaderOwner partition)
      (fixedRootComplementPermutation permutation h fixed)
      (pointedPartitionRootPermutation partition permutation fixed commutes) sourceRootPoolPermutation graph) :
    PermutationInvariant permutation (sourcePoolAssemblyRelation partition regions graph) :=
  finite_forward_closed_relation_invariant vertices permutation (sourcePoolAssemblyRelation partition regions graph)
    (source_pool_assembly_component_forward partition permutation fixed commutes regions graph regionInvariant headerInvariant)

/-- Invariance of a literal assembled source core is exactly component
compatibility. The header-map commutation is derived in the forward
direction and is not imposed on the actual graph family. -/
theorem source_pool_assembly_equivariant_iff {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (regions : PartitionRegions partition) (graph : ReachablePoolHeaderGraph Unit (regionAssemblyHeaderOwner partition)) :
    PermutationInvariant permutation (sourcePoolAssemblyRelation partition regions graph.val) ↔
      ∃ commutes : ∀ vertex, partition.owner (permutation.forward vertex) = permutation.forward (partition.owner vertex),
        PointedPartitionRegionsInvariant partition permutation fixed commutes regions ∧
          PoolHeaderPermutationInvariant (regionAssemblyHeaderOwner partition)
            (fixedRootComplementPermutation permutation h fixed)
            (pointedPartitionRootPermutation partition permutation fixed commutes) sourceRootPoolPermutation graph.val := by
  constructor
  · intro invariant
    let commutes := source_pool_assembly_partition_owner_commutes vertices permutation fixed partition regions graph invariant
    exact ⟨commutes,
      source_pool_assembly_regions_invariant partition permutation fixed commutes regions graph.val invariant,
      source_pool_assembly_header_graph_invariant partition permutation fixed commutes regions graph.val invariant⟩
  · intro ⟨commutes, regionInvariant, headerInvariant⟩
    exact source_pool_assembly_invariant_of_components vertices partition permutation fixed commutes
      regions graph.val regionInvariant headerInvariant

end ReducibleFlow.Formal

