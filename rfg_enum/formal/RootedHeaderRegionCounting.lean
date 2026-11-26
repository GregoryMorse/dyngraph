module
public import RootedHeaderSplitFibers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem rooted_header_region_independent_count {h : V} (vertices : FiniteListing V)
    (partition : RootedHeaderPartition V h) :
    finiteCardinality ⟨rootedHeaderRegionListing vertices partition⟩ =
      ((rootedHeaderListing vertices partition).elements.map (fun c =>
        finiteCardinality ⟨strongRootedGraphListing (rootedHeaderFiberListing vertices partition c)
          (rootedHeaderFiberRoot partition c)⟩)).prod :=
  cardinality_pi (rootedHeaderListing vertices partition)
    (fun c => ⟨strongRootedGraphListing (rootedHeaderFiberListing vertices partition c) (rootedHeaderFiberRoot partition c)⟩)
    (fun c => flatToStrongRootedGraph
      (starFlatGraph (rootedHeaderFiberListing vertices partition c) (rootedHeaderFiberRoot partition c)))
    ⟨rootedHeaderRegionListing vertices partition⟩

theorem rooted_split_root_region_count {h : V} (vertices : FiniteListing V)
    (data : RootedHeaderSplitPartition V h) :
    finiteCardinality ⟨strongRootedGraphListing
        (rootedHeaderFiberListing vertices (joinRootedHeaderPartition data) (rootedHeaderRoot (joinRootedHeaderPartition data)))
        (rootedHeaderFiberRoot (joinRootedHeaderPartition data) (rootedHeaderRoot (joinRootedHeaderPartition data)))⟩ =
      StrongRootNumber (subtypeListing vertices data.fst.val).elements.length :=
  (strong_rooted_graph_count_relabel
    (rootedHeaderFiberListing vertices (joinRootedHeaderPartition data) (rootedHeaderRoot (joinRootedHeaderPartition data)))
    (subtypeListing vertices data.fst.val)
    (joinedRootedRootFiberLabels data) (joined_rooted_root_fiber_root data)).trans
      (strong_rooted_graph_count_by_size (subtypeListing vertices data.fst.val) ⟨h, data.fst.property⟩)

theorem rooted_split_outside_region_count {h : V} (vertices : FiniteListing V)
    (data : RootedHeaderSplitPartition V h) (c : PartitionRoot data.snd) :
    finiteCardinality ⟨strongRootedGraphListing
        (rootedHeaderFiberListing vertices (joinRootedHeaderPartition data) (joinedRootedOutsideHeader data c))
        (rootedHeaderFiberRoot (joinRootedHeaderPartition data) (joinedRootedOutsideHeader data c))⟩ =
      StrongRootNumber (partitionFiberListing
        (optionListing (subtypeListing vertices (fun v => ¬ data.fst.val v))) data.snd c).elements.length :=
  (strong_rooted_graph_count_relabel
    (rootedHeaderFiberListing vertices (joinRootedHeaderPartition data) (joinedRootedOutsideHeader data c))
    (partitionFiberListing (optionListing (subtypeListing vertices (fun v => ¬ data.fst.val v))) data.snd c)
    (joinedRootedOutsideFiberLabels data c) (joined_rooted_outside_fiber_root data c)).trans
      (strong_rooted_graph_count_by_size
        (partitionFiberListing (optionListing (subtypeListing vertices (fun v => ¬ data.fst.val v))) data.snd c)
        (partitionFiberRoot data.snd c))

theorem rooted_split_header_region_count {h : V} (vertices : FiniteListing V)
    (data : RootedHeaderSplitPartition V h) :
    finiteCardinality ⟨rootedHeaderRegionListing vertices (joinRootedHeaderPartition data)⟩ =
      StrongRootNumber (subtypeListing vertices data.fst.val).elements.length *
        blockWeight StrongRootNumber (optionListing (subtypeListing vertices (fun v => ¬ data.fst.val v))) data.snd := by
  let ordinary := optionListing (subtypeListing vertices (fun v => ¬ data.fst.val v))
  let first : Sum Unit (PartitionRoot data.snd) → Nat := fun tag =>
    match tag with
    | .inl _ => StrongRootNumber (subtypeListing vertices data.fst.val).elements.length
    | .inr c => StrongRootNumber (partitionFiberListing ordinary data.snd c).elements.length
  let second : RootedHeader (joinRootedHeaderPartition data) → Nat := fun c =>
    finiteCardinality ⟨strongRootedGraphListing (rootedHeaderFiberListing vertices (joinRootedHeaderPartition data) c)
      (rootedHeaderFiberRoot (joinRootedHeaderPartition data) c)⟩
  have products := weighted_product_relabel (sumListing unitListing (partitionRootListing ordinary data.snd))
    (rootedHeaderListing vertices (joinRootedHeaderPartition data)) (joinedRootedHeaderLabels data) first second (by
      intro tag
      cases tag with
      | inl tag => exact (rooted_split_root_region_count vertices data).symm
      | inr c => exact (rooted_split_outside_region_count vertices data c).symm)
  rw [rooted_header_region_independent_count]
  refine products.symm.trans ?_
  simp only [sumListing, unitListing, List.map_append, List.map_map, List.prod_append,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one, first]
  rfl

end ReducibleFlow.Formal

