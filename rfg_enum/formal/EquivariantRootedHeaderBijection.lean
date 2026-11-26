module
public import EquivariantRootedHeaderComponents
public import GraphInvariantInventoryClasses

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev EquivariantRootedRegionAssembly (permutation : LabelIso V V) (h : V) :=
  {data : RootedHeaderAssemblyData V h //
    PermutationInvariant permutation (rootedHeaderAssemblyRelation data.fst data.snd.fst data.snd.snd.val)}

noncomputable def equivariantRootedRegionAssemblyListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) : FiniteListing (EquivariantRootedRegionAssembly permutation h) :=
  subtypeListing (rootedHeaderAssemblyDataListing vertices h) _

noncomputable def equivariantRootedRegionAssemblyLabels (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) :
    LabelIso {graph : SimpleCoreFamily (RootedReducible h) // PermutationInvariant permutation graph.val}
      (EquivariantRootedRegionAssembly permutation h) :=
  markedSubtypeLabels (rootedHeaderAssemblyLabels (h := h) vertices)
    (fun graph => PermutationInvariant permutation graph.val)
    (fun data => PermutationInvariant permutation (rootedHeaderAssemblyRelation data.fst data.snd.fst data.snd.snd.val))
    (by
      intro graph
      have same := congrArg Subtype.val (rooted_graph_header_graph_roundtrip vertices graph)
      change PermutationInvariant permutation
        (rootedHeaderDataToGraph vertices (rootedGraphToHeaderData vertices graph)).val ↔
        PermutationInvariant permutation graph.val
      rw [same])

abbrev EquivariantRootedHeaderPartition (permutation : LabelIso V V) (h : V) :=
  {partition : RootedHeaderPartition V h //
    ∀ v, partition.owner (permutation.forward v) = permutation.forward (partition.owner v)}

noncomputable def equivariantRootedHeaderPartitionListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) : FiniteListing (EquivariantRootedHeaderPartition permutation h) :=
  subtypeListing (rootedHeaderPartitionListing vertices h) _

abbrev EquivariantRootedHeaderRegions (permutation : LabelIso V V) {h : V}
    (partition : EquivariantRootedHeaderPartition permutation h) :=
  {regions : RootedHeaderRegions partition.val //
    RootedHeaderRegionsInvariant partition.val permutation partition.property regions}

abbrev EquivariantRootedHeaderGraph (permutation : LabelIso V V) {h : V}
    (partition : EquivariantRootedHeaderPartition permutation h) :=
  {graph : RootedHeaderGraph partition.val //
    RootedHeaderGraphInvariant partition.val permutation partition.property graph}

noncomputable def equivariantRootedHeaderRegionsListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (partition : EquivariantRootedHeaderPartition permutation h) :
    FiniteListing (EquivariantRootedHeaderRegions permutation partition) :=
  subtypeListing (rootedHeaderRegionListing vertices partition.val) _

noncomputable def equivariantRootedHeaderGraphListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (partition : EquivariantRootedHeaderPartition permutation h) :
    FiniteListing (EquivariantRootedHeaderGraph permutation partition) :=
  subtypeListing (rootedHeaderGraphListing vertices partition.val) _

abbrev EquivariantRootedHeaderComponents (permutation : LabelIso V V) (h : V) :=
  Sigma (fun partition : EquivariantRootedHeaderPartition permutation h =>
    EquivariantRootedHeaderRegions permutation partition × EquivariantRootedHeaderGraph permutation partition)

noncomputable def equivariantRootedHeaderComponentsListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) : FiniteListing (EquivariantRootedHeaderComponents permutation h) :=
  sigmaListing (equivariantRootedHeaderPartitionListing vertices permutation h) (fun partition =>
    productListing (equivariantRootedHeaderRegionsListing vertices permutation partition)
      (equivariantRootedHeaderGraphListing vertices permutation partition))

noncomputable def equivariantRootedHeaderComponentsEncode (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h)
    (data : EquivariantRootedRegionAssembly permutation h) : EquivariantRootedHeaderComponents permutation h := by
  let commutes := rooted_header_assembly_owner_commutes vertices data.val.fst data.val.snd.fst data.val.snd.snd
    permutation fixed data.property
  exact ⟨⟨data.val.fst, commutes⟩,
    ⟨data.val.snd.fst, rooted_header_assembly_regions_invariant data.val.fst data.val.snd.fst data.val.snd.snd
      permutation commutes data.property⟩,
    ⟨data.val.snd.snd, rooted_header_assembly_graph_invariant data.val.fst data.val.snd.fst data.val.snd.snd
      permutation commutes data.property⟩⟩

def equivariantRootedHeaderComponentsDecode (vertices : FiniteListing V) (permutation : LabelIso V V) (h : V)
    (data : EquivariantRootedHeaderComponents permutation h) : EquivariantRootedRegionAssembly permutation h :=
  ⟨⟨data.fst.val, data.snd.fst.val, data.snd.snd.val⟩,
    rooted_header_assembly_invariant_of_components vertices data.fst.val data.snd.fst.val data.snd.snd.val
      permutation data.fst.property data.snd.fst.property data.snd.snd.property⟩

theorem equivariant_rooted_header_components_decode_encode (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h)
    (data : EquivariantRootedRegionAssembly permutation h) :
    equivariantRootedHeaderComponentsDecode vertices permutation h
      (equivariantRootedHeaderComponentsEncode vertices permutation h fixed data) = data := by
  rcases data with ⟨⟨partition, regions, graph⟩, invariant⟩
  rfl

theorem equivariant_rooted_header_components_encode_decode (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h)
    (data : EquivariantRootedHeaderComponents permutation h) :
    equivariantRootedHeaderComponentsEncode vertices permutation h fixed
      (equivariantRootedHeaderComponentsDecode vertices permutation h data) = data := by
  rcases data with ⟨⟨partition, commutes⟩, ⟨regions, localInvariant⟩, ⟨graph, crossInvariant⟩⟩
  rfl

noncomputable def equivariantRootedHeaderComponentsLabels (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) :
    LabelIso (EquivariantRootedRegionAssembly permutation h) (EquivariantRootedHeaderComponents permutation h) where
  forward := equivariantRootedHeaderComponentsEncode vertices permutation h fixed
  backward := equivariantRootedHeaderComponentsDecode vertices permutation h
  left_inverse := equivariant_rooted_header_components_decode_encode vertices permutation h fixed
  right_inverse := equivariant_rooted_header_components_encode_decode vertices permutation h fixed

theorem actual_rooted_fixed_header_components_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) :
    (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedReducible h edges) permutation).elements.length =
      finiteCardinality ⟨equivariantRootedHeaderComponentsListing vertices permutation h⟩ := by
  let labels := (equivariantRootedRegionAssemblyLabels vertices permutation h).trans
    (equivariantRootedHeaderComponentsLabels vertices permutation h fixed)
  exact (bijection_listing_length
    (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedReducible h edges) permutation)
    (equivariantRootedHeaderComponentsListing vertices permutation h)
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (cardinality_from_listing ⟨equivariantRootedHeaderComponentsListing vertices permutation h⟩ _).symm

theorem actual_rooted_fixed_header_partition_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) :
    (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedReducible h edges) permutation).elements.length =
      ((equivariantRootedHeaderPartitionListing vertices permutation h).elements.map (fun partition =>
        finiteCardinality ⟨equivariantRootedHeaderRegionsListing vertices permutation partition⟩ *
          finiteCardinality ⟨equivariantRootedHeaderGraphListing vertices permutation partition⟩)).sum := by
  rw [actual_rooted_fixed_header_components_count vertices permutation h fixed]
  have counted := cardinality_sigma (equivariantRootedHeaderPartitionListing vertices permutation h)
    (fun partition => ⟨productListing (equivariantRootedHeaderRegionsListing vertices permutation partition)
      (equivariantRootedHeaderGraphListing vertices permutation partition)⟩)
    ⟨equivariantRootedHeaderComponentsListing vertices permutation h⟩
  refine counted.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  exact cardinality_product _ _ _

def rootedHeaderRootInvariantPredicate {h : V} (partition : RootedHeaderPartition V h)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (commutes : ∀ v, partition.owner (permutation.forward v) = permutation.forward (partition.owner v)) :
    InvariantPredicate permutation :=
  ⟨fun v => partition.owner v = h, fun v => by
    change partition.owner v = h ↔ partition.owner (permutation.forward v) = h
    rw [commutes v]
    exact ⟨fun member => (congrArg permutation.forward member).trans fixed,
      fun member => label_iso_injective permutation (member.trans fixed.symm)⟩⟩

theorem rooted_header_root_invariant_contains_root {h : V} (partition : RootedHeaderPartition V h)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (commutes : ∀ v, partition.owner (permutation.forward v) = permutation.forward (partition.owner v)) :
    (rootedHeaderRootInvariantPredicate partition permutation fixed commutes).val h := partition.root

end ReducibleFlow.Formal

