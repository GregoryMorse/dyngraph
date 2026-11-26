module
public import RootedPointedEnumeration

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem rooted_core_strong_weight_sum (vertices : FiniteListing V) (h : V) :
    ((Classical.choice (core_family_finite vertices (RootedReducible h))).elements.map
      (fun graph => if Strong graph.val then (1 : Int) else 0)).sum =
      (StrongRootNumber vertices.elements.length : Int) := by
  let population := Classical.choice (core_family_finite vertices (RootedReducible h))
  let filtered := subtypeListing population (fun graph => Strong graph.val)
  have count := cardinality_bijection ⟨filtered⟩ ⟨strongRootedGraphListing vertices h⟩
    (fun graph => (⟨graph.val.val, graph.property, graph.val.property.1, graph.val.property.2.2⟩ : StrongRootedGraph V h))
    (fun graph => (⟨⟨graph.val, graph.property.2.1, graph.property.1 h, graph.property.2.2⟩, graph.property.1⟩ :
      {graph : SimpleCoreFamily (RootedReducible h) // Strong graph.val}))
    (fun _ => Subtype.ext (Subtype.ext rfl)) (fun _ => Subtype.ext rfl)
  have ones := finite_listing_ones_integer filtered
  have filteredSum := weighted_subtype_sum_integer population (fun graph => Strong graph.val) (fun _ => 1)
  have cast := congrArg Int.ofNat (count.trans (strong_rooted_graph_count_by_size vertices h))
  exact filteredSum.symm.trans (ones.trans cast)

theorem rooted_assembly_strong_exit_in_root {h : V} (vertices : FiniteListing V)
    (partition : RootedHeaderPartition V h) (regions : RootedHeaderRegions partition)
    (graph : RootedHeaderGraph partition) (exit : V)
    (strong : Strong (rootedHeaderAssemblyRelation partition regions graph.val)) : partition.owner exit = h := by
  have same := (rooted_header_assembly_actual_scc_iff vertices partition regions graph exit h).mp
    ⟨strong exit h, strong h exit⟩
  exact same.trans partition.root

theorem rooted_assembly_exit_indicator_split {h : V} (vertices : FiniteListing V)
    (partition : RootedHeaderPartition V h) (regions : RootedHeaderRegions partition)
    (graph : RootedHeaderGraph partition) (exit : V) :
    (if ∀ v, Reach (rootedHeaderAssemblyRelation partition regions graph.val) v exit then (1 : Int) else 0) =
      (if Strong (rootedHeaderAssemblyRelation partition regions graph.val) then (1 : Int) else 0) +
      (if partition.owner exit = h then 0 else
        if ∀ v, Reach (rootedHeaderAssemblyRelation partition regions graph.val) v exit then (1 : Int) else 0) := by
  by_cases inside : partition.owner exit = h
  · rw [if_pos inside, Int.add_zero,
      propext (rooted_pointed_exit_in_root_iff_strong partition regions graph exit inside)]
  · have notStrong : ¬ Strong (rootedHeaderAssemblyRelation partition regions graph.val) :=
      fun strong => inside (rooted_assembly_strong_exit_in_root vertices partition regions graph exit strong)
    rw [if_neg inside, if_neg notStrong, Int.zero_add]

noncomputable def rootedPointedOutsidePartitionWeight (vertices : FiniteListing V) (h exit : V)
    (partition : RootedHeaderPartition V h) : Int :=
  if partition.owner exit = h then 0 else
    (finiteCardinality ⟨productListing (rootedHeaderRegionListing vertices partition)
      (rootPointedHeaderGraphListing vertices (rootedHeaderListing vertices partition)
        (rootedHeaderOwner partition) (rootedHeaderRoot partition) (rootedHeaderOwner partition exit))⟩ : Int)

theorem rooted_exit_strong_outside_partition_sum (vertices : FiniteListing V) (h exit : V) :
    (simpleLabeledCount vertices (RootedExit h exit) : Int) =
      (StrongRootNumber vertices.elements.length : Int) +
        ((rootedHeaderPartitionListing vertices h).elements.map (rootedPointedOutsidePartitionWeight vertices h exit)).sum := by
  rw [rooted_exit_count_weighted_core]
  have transported := rooted_header_assembly_weighted_count (h := h) vertices
    (fun graph => if ∀ v, Reach graph.val v exit then (1 : Int) else 0)
  have terms := congrArg List.sum (List.map_congr_left
    (l := (rootedHeaderAssemblyDataListing vertices h).elements)
    (fun data _ => rooted_assembly_exit_indicator_split vertices data.fst data.snd.fst data.snd.snd exit))
  have strong := (rooted_header_assembly_weighted_count (h := h) vertices
    (fun graph => if Strong graph.val then (1 : Int) else 0)).symm.trans
    (rooted_core_strong_weight_sum vertices h)
  have rows := weighted_sigma_sum_integer (rootedHeaderPartitionListing vertices h)
    (fun partition => productListing (rootedHeaderRegionListing vertices partition) (rootedHeaderGraphListing vertices partition))
    (fun data : RootedHeaderAssemblyData V h => if data.fst.owner exit = h then 0 else
      if ∀ v, Reach (rootedHeaderAssemblyRelation data.fst data.snd.fst data.snd.snd.val) v exit then (1 : Int) else 0)
  have outer : ∀ partition : RootedHeaderPartition V h,
      ((productListing (rootedHeaderRegionListing vertices partition) (rootedHeaderGraphListing vertices partition)).elements.map
        (fun pair => if partition.owner exit = h then 0 else
          if ∀ v, Reach (rootedHeaderAssemblyRelation partition pair.fst pair.snd.val) v exit then (1 : Int) else 0)).sum =
        rootedPointedOutsidePartitionWeight vertices h exit partition := by
    intro partition
    by_cases inside : partition.owner exit = h
    · unfold rootedPointedOutsidePartitionWeight
      simp only [if_pos inside]
      exact sum_map_zero_integer _
    · unfold rootedPointedOutsidePartitionWeight
      simp only [if_neg inside]
      exact rooted_pointed_partition_indicator_count vertices partition exit
  have residual := rows.trans (congrArg List.sum (List.map_congr_left (fun partition _ => outer partition)))
  have split := transported.trans (terms.trans (sum_map_add_integer _ _ _))
  change ((rootedHeaderAssemblyDataListing vertices h).elements.map (fun data =>
    if Strong (rootedHeaderAssemblyRelation data.fst data.snd.fst data.snd.snd.val) then (1 : Int) else 0)).sum =
      (StrongRootNumber vertices.elements.length : Int) at strong
  change ((rootedHeaderAssemblyDataListing vertices h).elements.map (fun data =>
    if data.fst.owner exit = h then 0 else
      if ∀ v, Reach (rootedHeaderAssemblyRelation data.fst data.snd.fst data.snd.snd.val) v exit then (1 : Int) else 0)).sum =
      ((rootedHeaderPartitionListing vertices h).elements.map (rootedPointedOutsidePartitionWeight vertices h exit)).sum at residual
  rw [strong, residual] at split
  exact split

end ReducibleFlow.Formal

