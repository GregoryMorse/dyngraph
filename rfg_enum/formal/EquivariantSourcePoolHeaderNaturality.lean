module
public import InvariantGraphReachability
public import EquivariantRootSourcePoolBijection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem source_pool_assembly_scc_entry {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (regions : PartitionRegions partition)
    (graph : ReachablePoolHeaderGraph Unit (regionAssemblyHeaderOwner partition))
    (t a b : V)
    (outside : ¬ SameSCC (sourcePoolAssemblyToCore vertices partition regions graph).val t a)
    (inside : SameSCC (sourcePoolAssemblyToCore vertices partition regions graph).val t b)
    (edge : (sourcePoolAssemblyToCore vertices partition regions graph).val a b) :
    b = partition.owner t := by
  have insideOwners := (source_pool_assembly_actual_scc_iff vertices partition regions graph t b).mp inside
  have different : sourcePoolAssemblyLabel partition a ≠ sourcePoolAssemblyLabel partition b := by
    intro same
    have owners := (source_pool_assembly_labels_equal_iff partition a b).mp same
    exact outside ((source_pool_assembly_actual_scc_iff vertices partition regions graph t a).mpr
      (insideOwners.trans owners.symm))
  exact (source_pool_assembly_cross_targets_header partition regions graph.val edge different).trans
    ((source_pool_assembly_header_label partition b).trans insideOwners.symm)

theorem source_pool_assembly_partition_owner_commutes {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : PointedPartition V h) (regions : PartitionRegions partition)
    (graph : ReachablePoolHeaderGraph Unit (regionAssemblyHeaderOwner partition))
    (invariant : PermutationInvariant permutation (sourcePoolAssemblyRelation partition regions graph.val))
    (vertex : V) :
    partition.owner (permutation.forward vertex) = permutation.forward (partition.owner vertex) := by
  classical
  by_cases same : vertex = h
  · subst vertex
    rw [fixed, partition.root, fixed]
  · let E := (sourcePoolAssemblyToCore vertices partition regions graph).val
    have nextProper := (fixedRootComplementPredicate permutation h fixed).property vertex |>.mp same
    have outsideRoot : ¬ SameSCC E (permutation.forward vertex) h := by
      intro together
      have owners := (source_pool_assembly_actual_scc_iff vertices partition regions graph
        (permutation.forward vertex) h).mp together
      exact partition.noRoot _ nextProper (owners.trans partition.root)
    have member : SameSCC E (permutation.forward vertex) (partition.owner (permutation.forward vertex)) :=
      (source_pool_assembly_actual_scc_iff vertices partition regions graph _ _).mpr
        (partition.idempotent _).symm
    have reachable : Reach E h (partition.owner (permutation.forward vertex)) :=
      (sourcePoolAssemblyToCore vertices partition regions graph).property.1 _
    apply common_entry_unique outsideRoot member reachable
    · intro a b outside inside edge
      exact source_pool_assembly_scc_entry vertices partition regions graph _ a b outside inside edge
    · intro a b outside inside edge
      have oldOutside : ¬ SameSCC E vertex (permutation.backward a) := by
        intro together
        have next := (invariant_graph_scc_permutation_iff permutation invariant vertex (permutation.backward a)).mp together
        rw [permutation.right_inverse] at next
        exact outside next
      have oldInside : SameSCC E vertex (permutation.backward b) := by
        apply (invariant_graph_scc_permutation_iff permutation invariant vertex (permutation.backward b)).mpr
        rw [permutation.right_inverse]
        exact inside
      have oldEdge := (inverse_permutation_relation_invariant permutation invariant a b).mp edge
      have oldEntry := source_pool_assembly_scc_entry vertices partition regions graph vertex
        (permutation.backward a) (permutation.backward b) oldOutside oldInside oldEdge
      exact (permutation.right_inverse b).symm.trans (congrArg permutation.forward oldEntry)

theorem equivariant_source_pool_partition_commutes {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (data : EquivariantSourcePoolRegionAssembly permutation h) (vertex : V) :
    data.val.fst.owner (permutation.forward vertex) = permutation.forward (data.val.fst.owner vertex) :=
  source_pool_assembly_partition_owner_commutes vertices permutation fixed
    data.val.fst data.val.snd.fst data.val.snd.snd data.property vertex

end ReducibleFlow.Formal

