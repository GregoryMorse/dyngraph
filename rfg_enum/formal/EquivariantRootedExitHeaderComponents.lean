module
public import EquivariantRootedHeaderBijection
public import RootedPointedReach
public import ActualExitFamilyBurnside

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev EquivariantRootedExitHeaderGraph (permutation : LabelIso V V) {h : V}
    (partition : EquivariantRootedHeaderPartition permutation h) (exit : V) :=
  {graph : EquivariantRootedHeaderGraph permutation partition //
    ∀ head, Reach (headerCondensation (rootedHeaderOwner partition.val) graph.val.val.val)
      head (rootedHeaderOwner partition.val exit)}

noncomputable def equivariantRootedExitHeaderGraphListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (partition : EquivariantRootedHeaderPartition permutation h) (exit : V) :
    FiniteListing (EquivariantRootedExitHeaderGraph permutation partition exit) :=
  subtypeListing (equivariantRootedHeaderGraphListing vertices permutation partition) _

abbrev EquivariantRootedExitHeaderComponents (permutation : LabelIso V V) (h exit : V) :=
  Sigma (fun partition : EquivariantRootedHeaderPartition permutation h =>
    EquivariantRootedHeaderRegions permutation partition × EquivariantRootedExitHeaderGraph permutation partition exit)

noncomputable def equivariantRootedExitHeaderComponentsListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h exit : V) : FiniteListing (EquivariantRootedExitHeaderComponents permutation h exit) :=
  sigmaListing (equivariantRootedHeaderPartitionListing vertices permutation h) (fun partition =>
    productListing (equivariantRootedHeaderRegionsListing vertices permutation partition)
      (equivariantRootedExitHeaderGraphListing vertices permutation partition exit))

def rootedExitFixedGraphFilterLabels (permutation : LabelIso V V) (h exit : V) :
    LabelIso {graph : {edges : V → V → Prop // Loopless edges ∧ RootedExit h exit edges} //
        PermutationInvariant permutation graph.val}
      {graph : {graph : SimpleCoreFamily (RootedReducible h) // PermutationInvariant permutation graph.val} //
        ∀ v, Reach graph.val.val v exit} where
  forward graph := ⟨⟨⟨graph.val.val, graph.val.property.1, graph.val.property.2.1⟩, graph.property⟩,
    graph.val.property.2.2⟩
  backward graph := ⟨⟨graph.val.val.val, graph.val.val.property.1, graph.val.val.property.2, graph.property⟩,
    graph.val.property⟩
  left_inverse _ := Subtype.ext (Subtype.ext rfl)
  right_inverse _ := Subtype.ext (Subtype.ext (Subtype.ext rfl))

def equivariantRootedExitComponentFilterLabels (_vertices : FiniteListing V)
    (permutation : LabelIso V V) (h exit : V) :
    LabelIso {data : EquivariantRootedHeaderComponents permutation h //
        ∀ v, Reach (rootedHeaderAssemblyRelation data.fst.val data.snd.fst.val data.snd.snd.val.val) v exit}
      (EquivariantRootedExitHeaderComponents permutation h exit) where
  forward data := ⟨data.val.fst, data.val.snd.fst, ⟨data.val.snd.snd,
    (rooted_header_assembly_co_reach_iff data.val.fst.val data.val.snd.fst.val data.val.snd.snd.val exit).mp data.property⟩⟩
  backward data := ⟨⟨data.fst, data.snd.fst, data.snd.snd.val⟩,
    (rooted_header_assembly_co_reach_iff data.fst.val data.snd.fst.val data.snd.snd.val.val exit).mpr data.snd.snd.property⟩
  left_inverse data := by
    apply Subtype.ext
    rfl
  right_inverse data := by
    rcases data with ⟨partition, regions, graph, coreaches⟩
    rfl

noncomputable def equivariantRootedExitHeaderComponentsLabels (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) (exit : V) :
    LabelIso {graph : {edges : V → V → Prop // Loopless edges ∧ RootedExit h exit edges} //
        PermutationInvariant permutation graph.val}
      (EquivariantRootedExitHeaderComponents permutation h exit) := by
  let assemblies := equivariantRootedRegionAssemblyLabels vertices permutation h
  let components := equivariantRootedHeaderComponentsLabels vertices permutation h fixed
  let first := markedSubtypeLabels assemblies
    (fun graph => ∀ v, Reach graph.val.val v exit)
    (fun data => ∀ v, Reach (rootedHeaderAssemblyRelation data.val.fst data.val.snd.fst data.val.snd.snd.val) v exit)
    (by
      intro graph
      have same := congrArg Subtype.val (rooted_graph_header_graph_roundtrip vertices graph.val)
      change (∀ v, Reach (rootedHeaderDataToGraph vertices (rootedGraphToHeaderData vertices graph.val)).val v exit) ↔
        (∀ v, Reach graph.val.val v exit)
      rw [same])
  let second := markedSubtypeLabels components
    (fun data => ∀ v, Reach (rootedHeaderAssemblyRelation data.val.fst data.val.snd.fst data.val.snd.snd.val) v exit)
    (fun data => ∀ v, Reach (rootedHeaderAssemblyRelation data.fst.val data.snd.fst.val data.snd.snd.val.val) v exit)
    (fun _ => Iff.rfl)
  exact (rootedExitFixedGraphFilterLabels permutation h exit).trans
    (first.trans (second.trans (equivariantRootedExitComponentFilterLabels vertices permutation h exit)))

theorem actual_rooted_exit_fixed_header_components_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) (exit : V) :
    (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedExit h exit edges) permutation).elements.length =
      finiteCardinality ⟨equivariantRootedExitHeaderComponentsListing vertices permutation h exit⟩ := by
  let labels := equivariantRootedExitHeaderComponentsLabels vertices permutation h fixed exit
  exact (bijection_listing_length
    (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedExit h exit edges) permutation)
    (equivariantRootedExitHeaderComponentsListing vertices permutation h exit)
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (cardinality_from_listing ⟨equivariantRootedExitHeaderComponentsListing vertices permutation h exit⟩
      (equivariantRootedExitHeaderComponentsListing vertices permutation h exit)).symm

theorem actual_rooted_exit_fixed_header_partition_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) (exit : V) :
    (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedExit h exit edges) permutation).elements.length =
      ((equivariantRootedHeaderPartitionListing vertices permutation h).elements.map (fun partition =>
        finiteCardinality ⟨equivariantRootedHeaderRegionsListing vertices permutation partition⟩ *
          finiteCardinality ⟨equivariantRootedExitHeaderGraphListing vertices permutation partition exit⟩)).sum := by
  rw [actual_rooted_exit_fixed_header_components_count vertices permutation h fixed exit]
  have counted := cardinality_sigma (equivariantRootedHeaderPartitionListing vertices permutation h)
    (fun partition => ⟨productListing (equivariantRootedHeaderRegionsListing vertices permutation partition)
      (equivariantRootedExitHeaderGraphListing vertices permutation partition exit)⟩)
    ⟨equivariantRootedExitHeaderComponentsListing vertices permutation h exit⟩
  exact counted.trans (congrArg List.sum (List.map_congr_left (fun partition _ => cardinality_product _ _ _)))

end ReducibleFlow.Formal

