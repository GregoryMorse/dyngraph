module
public import EquivariantSourcePoolAssemblyCharacterization

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev EquivariantPointedPartition (permutation : LabelIso V V) (h : V) :=
  {partition : PointedPartition V h //
    ∀ vertex, partition.owner (permutation.forward vertex) = permutation.forward (partition.owner vertex)}

noncomputable def equivariantPointedPartitionListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) : FiniteListing (EquivariantPointedPartition permutation h) :=
  subtypeListing (pointedPartitionListing vertices h) _

abbrev EquivariantPointedPartitionRegions {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantPointedPartition permutation h) :=
  {regions : PartitionRegions partition.val //
    PointedPartitionRegionsInvariant partition.val permutation fixed partition.property regions}

noncomputable def equivariantPointedPartitionRegionsListing {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : EquivariantPointedPartition permutation h) :
    FiniteListing (EquivariantPointedPartitionRegions permutation fixed partition) :=
  subtypeListing (partitionRegionListing vertices partition.val) _

abbrev EquivariantPointedPartitionPoolGraph {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantPointedPartition permutation h) :=
  EquivariantReachablePoolHeaderGraph (regionAssemblyHeaderOwner partition.val)
    (fixedRootComplementPermutation permutation h fixed)
    (pointedPartitionRootPermutation partition.val permutation fixed partition.property) sourceRootPoolPermutation

noncomputable def equivariantPointedPartitionPoolGraphListing {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : EquivariantPointedPartition permutation h) :
    FiniteListing (EquivariantPointedPartitionPoolGraph permutation fixed partition) :=
  equivariantReachablePoolHeaderGraphListing unitListing (subtypeListing vertices (fun v => v ≠ h))
    (partitionRootListing vertices partition.val) (regionAssemblyHeaderOwner partition.val)
    (fixedRootComplementPermutation permutation h fixed)
    (pointedPartitionRootPermutation partition.val permutation fixed partition.property) sourceRootPoolPermutation

abbrev EquivariantSourcePoolComponents (permutation : LabelIso V V) (h : V)
    (fixed : permutation.forward h = h) :=
  Sigma (fun partition : EquivariantPointedPartition permutation h =>
    EquivariantPointedPartitionRegions permutation fixed partition ×
      EquivariantPointedPartitionPoolGraph permutation fixed partition)

noncomputable def equivariantSourcePoolComponentsListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) :
    FiniteListing (EquivariantSourcePoolComponents permutation h fixed) :=
  sigmaListing (equivariantPointedPartitionListing vertices permutation h) (fun partition =>
    productListing (equivariantPointedPartitionRegionsListing vertices permutation fixed partition)
      (equivariantPointedPartitionPoolGraphListing vertices permutation fixed partition))

noncomputable def equivariantSourcePoolComponentLabels (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) :
    LabelIso (EquivariantSourcePoolRegionAssembly permutation h) (EquivariantSourcePoolComponents permutation h fixed) where
  forward data :=
    let partition : EquivariantPointedPartition permutation h :=
      ⟨data.val.fst, equivariant_source_pool_partition_commutes vertices permutation fixed data⟩
    ⟨partition,
      ⟨data.val.snd.fst, source_pool_assembly_regions_invariant partition.val permutation fixed partition.property
        data.val.snd.fst data.val.snd.snd.val data.property⟩,
      ⟨⟨data.val.snd.snd.val, source_pool_assembly_header_graph_invariant partition.val permutation fixed partition.property
        data.val.snd.fst data.val.snd.snd.val data.property⟩, data.val.snd.snd.property⟩⟩
  backward data :=
    ⟨⟨data.fst.val, data.snd.fst.val, ⟨data.snd.snd.val.val, data.snd.snd.property⟩⟩,
      source_pool_assembly_invariant_of_components vertices data.fst.val permutation fixed data.fst.property
        data.snd.fst.val data.snd.snd.val.val data.snd.fst.property data.snd.snd.val.property⟩
  left_inverse data := Subtype.ext rfl
  right_inverse := by
    intro ⟨partition, regions, graph⟩
    rfl

noncomputable def equivariantRootSourceComponentLabels (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) :
    LabelIso (EquivariantRootSourceCore permutation h) (EquivariantSourcePoolComponents permutation h fixed) :=
  (equivariantRootSourcePoolAssemblyLabels vertices permutation h).trans
    (equivariantSourcePoolComponentLabels vertices permutation h fixed)

theorem equivariant_source_pool_component_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) :
    finiteCardinality ⟨equivariantSourcePoolRegionAssemblyListing vertices permutation h⟩ =
      finiteCardinality ⟨equivariantSourcePoolComponentsListing vertices permutation h fixed⟩ := by
  let labels := equivariantSourcePoolComponentLabels vertices permutation h fixed
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem equivariant_root_source_component_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) :
    finiteCardinality ⟨equivariantRootSourceCoreListing vertices permutation h⟩ =
      finiteCardinality ⟨equivariantSourcePoolComponentsListing vertices permutation h fixed⟩ :=
  (equivariant_root_source_pool_assembly_count vertices permutation h).trans
    (equivariant_source_pool_component_count vertices permutation h fixed)

theorem equivariant_root_source_component_weighted_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h)
    (weight : EquivariantRootSourceCore permutation h → Nat) :
    ((equivariantRootSourceCoreListing vertices permutation h).elements.map weight).sum =
      ((equivariantSourcePoolComponentsListing vertices permutation h fixed).elements.map (fun data =>
        weight ((equivariantRootSourceComponentLabels vertices permutation h fixed).backward data))).sum :=
  weighted_sum_relabel _ _ (equivariantRootSourceComponentLabels vertices permutation h fixed) _ _
    (fun core => congrArg weight ((equivariantRootSourceComponentLabels vertices permutation h fixed).left_inverse core).symm)

end ReducibleFlow.Formal

