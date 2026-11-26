module
public import EquivariantSinkCoReachSupport
public import EquivariantQuotientReturnAssemblies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v p
variable {V : Type u} {I : Type v} {P : Type p}

theorem reachable_sink_pool_coreach_iff (heads : FiniteListing I) (owner : V → I)
    (graph : ReachablePoolHeaderGraph P owner) (marks : V → Prop) :
    (∀ head, SinkPoolCoReached (graph, marks) head) ↔
      (∀ head, Sink (headerCondensation owner graph.val.fst.val) head →
        ∃ tail, owner tail = head ∧ marks tail) := by
  constructor
  · intro reached head atSink
    obtain ⟨target, ⟨tail, owned, marked⟩, path⟩ := reached head
    have same : target = head := reach_from_sink_eq atSink path
    exact ⟨tail, owned.trans same, marked⟩
  · intro covered head
    obtain ⟨sink, atSink, path⟩ := dag_reaches_sink heads graph.val.fst.property.2 head
    obtain ⟨tail, owned, marked⟩ := covered sink atSink
    exact ⟨sink, ⟨tail, owned, marked⟩, path⟩

abbrev EquivariantPartitionCoReachSinkAssembly (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (poolPermutation : LabelIso P P) :=
  EquivariantPartitionRegionFamily vertices partition ×
    EquivariantCoReachSinkPoolHeaderGraph (Quotient.mk partition.val) permutation
      (equivariantPartitionBlockPermutation partition) poolPermutation

noncomputable def equivariantPartitionCoReachSinkAssemblyListing (pools : FiniteListing P)
    (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (poolPermutation : LabelIso P P) :
    FiniteListing (EquivariantPartitionCoReachSinkAssembly vertices partition poolPermutation) :=
  productListing (equivariantPartitionRegionFamilyListing vertices partition)
    (equivariantCoReachSinkPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) poolPermutation)

/-- Sink covering and literal co-reaching are equivalent in the acyclic
quotient graph. Local region data are retained unchanged in both directions. -/
noncomputable def equivariantQuotientCoReachSinkLabels (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    LabelIso (EquivariantQuotientReturnAssembly vertices partition)
      (EquivariantPartitionCoReachSinkAssembly vertices partition sourceRootPoolPermutation) where
  forward data := (data.fst.fst, ⟨(data.fst.snd, data.snd.val),
    (reachable_sink_pool_coreach_iff (quotientListing vertices partition.val) (Quotient.mk partition.val)
      ⟨data.fst.snd.val.val, data.fst.snd.property⟩ data.snd.val.val).mpr data.snd.property⟩)
  backward data := ⟨(data.fst, data.snd.val.fst), ⟨data.snd.val.snd,
    (reachable_sink_pool_coreach_iff (quotientListing vertices partition.val) (Quotient.mk partition.val)
      ⟨data.snd.val.fst.val.val, data.snd.val.fst.property⟩ data.snd.val.snd.val).mp data.snd.property⟩⟩
  left_inverse := by
    rintro ⟨⟨regions, graph⟩, bits⟩
    rfl
  right_inverse := by
    rintro ⟨regions, ⟨⟨graph, bits⟩, coReached⟩⟩
    rfl

theorem equivariant_quotient_coreach_sink_assembly_count (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    finiteCardinality ⟨equivariantQuotientReturnAssemblyListing vertices partition⟩ =
      finiteCardinality ⟨equivariantPartitionCoReachSinkAssemblyListing unitListing vertices partition
        sourceRootPoolPermutation⟩ := by
  let labels := equivariantQuotientCoReachSinkLabels vertices partition
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem equivariant_partition_coreach_sink_assembly_count (pools : FiniteListing P)
    (vertices : FiniteListing V) {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (poolPermutation : LabelIso P P) :
    finiteCardinality ⟨equivariantPartitionCoReachSinkAssemblyListing pools vertices partition poolPermutation⟩ =
      finiteCardinality ⟨equivariantPartitionRegionFamilyListing vertices partition⟩ *
        finiteCardinality ⟨equivariantCoReachSinkPoolHeaderGraphListing pools vertices
          (quotientListing vertices partition.val) (Quotient.mk partition.val) permutation
          (equivariantPartitionBlockPermutation partition) poolPermutation⟩ :=
  cardinality_product _ _ _

theorem equivariant_root_region_coreach_sink_assembly_sum {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h) :
    finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation h⟩ =
      ((equivariantSetPartitionListing (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)).elements.map (fun partition =>
          finiteCardinality ⟨equivariantPartitionCoReachSinkAssemblyListing unitListing
            (subtypeListing vertices (fun v => v ≠ h)) partition sourceRootPoolPermutation⟩)).sum :=
  (equivariant_root_region_quotient_assembly_sum vertices permutation fixed).trans
    (congrArg List.sum (List.map_congr_left (fun partition _ =>
      equivariant_quotient_coreach_sink_assembly_count (subtypeListing vertices (fun v => v ≠ h)) partition)))

end ReducibleFlow.Formal

