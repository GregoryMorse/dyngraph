module
public import RootedPointedPoolCounting
public import RootedHeaderSubsetFormula

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def RootedExit (h exit : V) (E : V → V → Prop) : Prop :=
  RootedReducible h E ∧ ∀ v, Reach E v exit

theorem rooted_exit_count_weighted_core (vertices : FiniteListing V) (h exit : V) :
    (simpleLabeledCount vertices (RootedExit h exit) : Int) =
      ((Classical.choice (core_family_finite vertices (RootedReducible h))).elements.map
        (fun graph => if ∀ v, Reach graph.val v exit then (1 : Int) else 0)).sum := by
  let population := Classical.choice (core_family_finite vertices (RootedReducible h))
  let filtered := subtypeListing population (fun graph => ∀ v, Reach graph.val v exit)
  have count := cardinality_bijection (core_family_finite vertices (RootedExit h exit)) ⟨filtered⟩
    (fun graph => (⟨⟨graph.val, graph.property.1, graph.property.2.1⟩, graph.property.2.2⟩ :
      {graph : SimpleCoreFamily (RootedReducible h) // ∀ v, Reach graph.val v exit}))
    (fun graph => (⟨graph.val.val, graph.val.property.1, graph.val.property.2, graph.property⟩ :
      SimpleCoreFamily (RootedExit h exit)))
    (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext (Subtype.ext rfl))
  have cast := congrArg Int.ofNat count
  exact cast.trans ((finite_listing_ones_integer filtered).symm.trans
    (weighted_subtype_sum_integer population (fun graph => ∀ v, Reach graph.val v exit) (fun _ => 1)))

theorem rooted_pointed_partition_indicator_count {h : V} (vertices : FiniteListing V)
    (partition : RootedHeaderPartition V h) (exit : V) :
    ((productListing (rootedHeaderRegionListing vertices partition) (rootedHeaderGraphListing vertices partition)).elements.map
      (fun pair => if ∀ v, Reach (rootedHeaderAssemblyRelation partition pair.fst pair.snd.val) v exit
        then (1 : Int) else 0)).sum =
      (finiteCardinality ⟨productListing (rootedHeaderRegionListing vertices partition)
        (rootPointedHeaderGraphListing vertices (rootedHeaderListing vertices partition)
          (rootedHeaderOwner partition) (rootedHeaderRoot partition) (rootedHeaderOwner partition exit))⟩ : Int) := by
  let regions := rootedHeaderRegionListing vertices partition
  let graphs := rootedHeaderGraphListing vertices partition
  let selected := rootPointedHeaderGraphListing vertices (rootedHeaderListing vertices partition)
    (rootedHeaderOwner partition) (rootedHeaderRoot partition) (rootedHeaderOwner partition exit)
  have inner : ∀ cells : RootedHeaderRegions partition,
      (graphs.elements.map (fun graph =>
        if ∀ v, Reach (rootedHeaderAssemblyRelation partition cells graph.val) v exit then (1 : Int) else 0)).sum =
      (finiteCardinality ⟨selected⟩ : Int) := by
    intro cells
    have terms := congrArg List.sum (List.map_congr_left (l := graphs.elements) (fun graph _ => show
      (if ∀ v, Reach (rootedHeaderAssemblyRelation partition cells graph.val) v exit then (1 : Int) else 0) =
      (if ∀ head, Reach (headerCondensation (rootedHeaderOwner partition) graph.val.val)
        head (rootedHeaderOwner partition exit) then (1 : Int) else 0) from by
      rw [propext (rooted_header_assembly_co_reach_iff partition cells graph exit)]))
    have filtered := weighted_subtype_sum_integer graphs
      (fun graph => ∀ head, Reach (headerCondensation (rootedHeaderOwner partition) graph.val.val)
        head (rootedHeaderOwner partition exit)) (fun _ => 1)
    have ones := finite_listing_ones_integer selected
    exact terms.trans (filtered.symm.trans ones)
  rw [weighted_product_sum_integer, congrArg List.sum (List.map_congr_left (fun cells _ => inner cells)),
    cardinality_product ⟨regions⟩ ⟨selected⟩, Int.natCast_mul]
  have terms : (regions.elements.map (fun _ => (finiteCardinality ⟨selected⟩ : Int))).sum =
      (regions.elements.map (fun _ => (1 : Int) * (finiteCardinality ⟨selected⟩ : Int))).sum := by simp only [Int.one_mul]
  rw [terms, sum_map_mul_right_integer, finite_listing_ones_integer]

theorem rooted_exit_header_partition_sum (vertices : FiniteListing V) (h exit : V) :
    (simpleLabeledCount vertices (RootedExit h exit) : Int) =
      ((rootedHeaderPartitionListing vertices h).elements.map (fun partition =>
        (finiteCardinality ⟨productListing (rootedHeaderRegionListing vertices partition)
          (rootPointedHeaderGraphListing vertices (rootedHeaderListing vertices partition)
            (rootedHeaderOwner partition) (rootedHeaderRoot partition) (rootedHeaderOwner partition exit))⟩ : Int))).sum := by
  rw [rooted_exit_count_weighted_core]
  have transported := rooted_header_assembly_weighted_count (h := h) vertices
    (fun graph => if ∀ v, Reach graph.val v exit then (1 : Int) else 0)
  have rows := weighted_sigma_sum_integer (rootedHeaderPartitionListing vertices h)
    (fun partition => productListing (rootedHeaderRegionListing vertices partition) (rootedHeaderGraphListing vertices partition))
    (fun data : RootedHeaderAssemblyData V h =>
      if ∀ v, Reach (rootedHeaderDataToGraph vertices data).val v exit then (1 : Int) else 0)
  exact transported.trans (rows.trans (congrArg List.sum (List.map_congr_left
    (fun partition _ => rooted_pointed_partition_indicator_count vertices partition exit))))

end ReducibleFlow.Formal

