module
public import EquivariantRootedExitHeaderComponents
public import RootedPointedStrongSplit

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem equivariant_rooted_header_assembly_weighted_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h)
    (weight : (V → V → Prop) → Int) :
    ((rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedReducible h edges) permutation).elements.map
      (fun graph => weight graph.val.val)).sum =
      ((equivariantRootedHeaderComponentsListing vertices permutation h).elements.map (fun data =>
        weight (rootedHeaderAssemblyRelation data.fst.val data.snd.fst.val data.snd.snd.val.val))).sum := by
  let labels := (equivariantRootedRegionAssemblyLabels vertices permutation h).trans
    (equivariantRootedHeaderComponentsLabels vertices permutation h fixed)
  apply weighted_sum_relabel_integer _ _ labels
  intro graph
  have same := congrArg Subtype.val (rooted_graph_header_graph_roundtrip vertices graph.val)
  exact congrArg weight same.symm

theorem rooted_exit_fixed_count_weighted_core (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h exit : V) :
    ((rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedExit h exit edges) permutation).elements.length : Int) =
      ((rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedReducible h edges) permutation).elements.map
        (fun graph => if ∀ v, Reach graph.val.val v exit then (1 : Int) else 0)).sum := by
  let population := rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedReducible h edges) permutation
  let filtered := subtypeListing population (fun graph => ∀ v, Reach graph.val.val v exit)
  let labels := rootedExitFixedGraphFilterLabels permutation h exit
  have count := bijection_listing_length
    (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedExit h exit edges) permutation)
    filtered labels.forward labels.backward labels.left_inverse labels.right_inverse
  have cardinal := count.trans (cardinality_from_listing ⟨filtered⟩ filtered).symm
  exact (congrArg (fun n : Nat => (n : Int)) cardinal).trans
    ((finite_listing_ones_integer filtered).symm.trans
      (weighted_subtype_sum_integer population (fun graph => ∀ v, Reach graph.val.val v exit) (fun _ => 1)))

def equivariantRootedStrongFilterLabels (permutation : LabelIso V V) (h : V) :
    LabelIso {graph : {graph : SimpleCoreFamily (RootedReducible h) // PermutationInvariant permutation graph.val} //
        Strong graph.val.val}
      (EquivariantStrongRootedGraph permutation h) where
  forward graph := ⟨⟨graph.val.val.val, graph.property, graph.val.val.property.1,
    graph.val.val.property.2.2⟩, graph.val.property⟩
  backward graph := ⟨⟨⟨graph.val.val, graph.val.property.2.1, graph.val.property.1 h, graph.val.property.2.2⟩,
    graph.property⟩, graph.val.property.1⟩
  left_inverse _ := Subtype.ext (Subtype.ext (Subtype.ext rfl))
  right_inverse _ := Subtype.ext (Subtype.ext rfl)

theorem rooted_fixed_core_strong_weight_sum (vertices : FiniteListing V) (permutation : LabelIso V V) (h : V) :
    ((rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedReducible h edges) permutation).elements.map
      (fun graph => if Strong graph.val.val then (1 : Int) else 0)).sum =
      (finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation h⟩ : Int) := by
  let population := rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedReducible h edges) permutation
  let filtered := subtypeListing population (fun graph => Strong graph.val.val)
  let labels := equivariantRootedStrongFilterLabels permutation h
  have count := cardinality_bijection ⟨filtered⟩ ⟨equivariantStrongRootedGraphListing vertices permutation h⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact (weighted_subtype_sum_integer population (fun graph => Strong graph.val.val) (fun _ => 1)).symm.trans
    ((finite_listing_ones_integer filtered).trans (congrArg (fun n : Nat => (n : Int)) count))

theorem equivariant_rooted_pointed_partition_indicator_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (partition : EquivariantRootedHeaderPartition permutation h) (exit : V) :
    ((productListing (equivariantRootedHeaderRegionsListing vertices permutation partition)
      (equivariantRootedHeaderGraphListing vertices permutation partition)).elements.map
      (fun pair => if ∀ v, Reach (rootedHeaderAssemblyRelation partition.val pair.fst.val pair.snd.val.val) v exit
        then (1 : Int) else 0)).sum =
      (finiteCardinality ⟨equivariantRootedHeaderRegionsListing vertices permutation partition⟩ : Int) *
        (finiteCardinality ⟨equivariantRootedExitHeaderGraphListing vertices permutation partition exit⟩ : Int) := by
  let regions := equivariantRootedHeaderRegionsListing vertices permutation partition
  let graphs := equivariantRootedHeaderGraphListing vertices permutation partition
  let selected := equivariantRootedExitHeaderGraphListing vertices permutation partition exit
  have inner : ∀ cells : EquivariantRootedHeaderRegions permutation partition,
      (graphs.elements.map (fun graph =>
        if ∀ v, Reach (rootedHeaderAssemblyRelation partition.val cells.val graph.val.val) v exit then (1 : Int) else 0)).sum =
      (finiteCardinality ⟨selected⟩ : Int) := by
    intro cells
    have terms := congrArg List.sum (List.map_congr_left (l := graphs.elements) (fun graph _ => show
      (if ∀ v, Reach (rootedHeaderAssemblyRelation partition.val cells.val graph.val.val) v exit then (1 : Int) else 0) =
      (if ∀ head, Reach (headerCondensation (rootedHeaderOwner partition.val) graph.val.val.val)
        head (rootedHeaderOwner partition.val exit) then (1 : Int) else 0) from by
      rw [propext (rooted_header_assembly_co_reach_iff partition.val cells.val graph.val exit)]))
    exact terms.trans ((weighted_subtype_sum_integer graphs
      (fun graph => ∀ head, Reach (headerCondensation (rootedHeaderOwner partition.val) graph.val.val.val)
        head (rootedHeaderOwner partition.val exit)) (fun _ => 1)).symm.trans (finite_listing_ones_integer selected))
  rw [weighted_product_sum_integer, congrArg List.sum (List.map_congr_left (fun cells _ => inner cells))]
  have terms : (regions.elements.map (fun _ => (finiteCardinality ⟨selected⟩ : Int))).sum =
      (regions.elements.map (fun _ => (1 : Int) * (finiteCardinality ⟨selected⟩ : Int))).sum := by simp only [Int.one_mul]
  rw [terms, sum_map_mul_right_integer, finite_listing_ones_integer]

noncomputable def equivariantRootedExitOutsidePartitionWeight (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (exit : V)
    (partition : EquivariantRootedHeaderPartition permutation h) : Int :=
  if partition.val.owner exit = h then 0 else
    (finiteCardinality ⟨equivariantRootedHeaderRegionsListing vertices permutation partition⟩ : Int) *
      (finiteCardinality ⟨equivariantRootedExitHeaderGraphListing vertices permutation partition exit⟩ : Int)

theorem rooted_exit_fixed_strong_outside_partition_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) (exit : V) :
    ((rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedExit h exit edges) permutation).elements.length : Int) =
      (finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation h⟩ : Int) +
        ((equivariantRootedHeaderPartitionListing vertices permutation h).elements.map
          (equivariantRootedExitOutsidePartitionWeight vertices permutation exit)).sum := by
  have transported := equivariant_rooted_header_assembly_weighted_count vertices permutation h fixed
    (fun edges => if ∀ v, Reach edges v exit then (1 : Int) else 0)
  have terms := congrArg List.sum (List.map_congr_left
    (l := (equivariantRootedHeaderComponentsListing vertices permutation h).elements)
    (fun data _ => rooted_assembly_exit_indicator_split vertices data.fst.val data.snd.fst.val data.snd.snd.val exit))
  have strong := (equivariant_rooted_header_assembly_weighted_count vertices permutation h fixed
    (fun edges => if Strong edges then (1 : Int) else 0)).symm.trans
    (rooted_fixed_core_strong_weight_sum vertices permutation h)
  have rows := weighted_sigma_sum_integer (equivariantRootedHeaderPartitionListing vertices permutation h)
    (fun partition => productListing (equivariantRootedHeaderRegionsListing vertices permutation partition)
      (equivariantRootedHeaderGraphListing vertices permutation partition))
    (fun data : EquivariantRootedHeaderComponents permutation h => if data.fst.val.owner exit = h then 0 else
      if ∀ v, Reach (rootedHeaderAssemblyRelation data.fst.val data.snd.fst.val data.snd.snd.val.val) v exit then (1 : Int) else 0)
  have outer : ∀ partition : EquivariantRootedHeaderPartition permutation h,
      ((productListing (equivariantRootedHeaderRegionsListing vertices permutation partition)
        (equivariantRootedHeaderGraphListing vertices permutation partition)).elements.map
        (fun pair => if partition.val.owner exit = h then 0 else
          if ∀ v, Reach (rootedHeaderAssemblyRelation partition.val pair.fst.val pair.snd.val.val) v exit then (1 : Int) else 0)).sum =
        equivariantRootedExitOutsidePartitionWeight vertices permutation exit partition := by
    intro partition
    by_cases inside : partition.val.owner exit = h
    · unfold equivariantRootedExitOutsidePartitionWeight
      simp only [if_pos inside]
      exact sum_map_zero_integer _
    · unfold equivariantRootedExitOutsidePartitionWeight
      simp only [if_neg inside]
      exact equivariant_rooted_pointed_partition_indicator_count vertices permutation partition exit
  have residual := rows.trans (congrArg List.sum (List.map_congr_left (fun partition _ => outer partition)))
  change ((equivariantRootedHeaderComponentsListing vertices permutation h).elements.map
    (fun data => if data.fst.val.owner exit = h then 0 else
      if ∀ v, Reach (rootedHeaderAssemblyRelation data.fst.val data.snd.fst.val data.snd.snd.val.val) v exit
      then (1 : Int) else 0)).sum = _ at residual
  have split := (rooted_exit_fixed_count_weighted_core vertices permutation h exit).trans
    (transported.trans (terms.trans (sum_map_add_integer _ _ _)))
  rw [strong, residual] at split
  exact split

end ReducibleFlow.Formal

