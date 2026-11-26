module
public import MarkedSinkPartitionGrouping
public import SourcePartitionSubsetGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def saturatedPointedPartitionListing (vertices : FiniteListing V) (h : V) (selected : V → Prop) :
    FiniteListing (SaturatedPointedPartition V h selected) :=
  subtypeListing (pointedPartitionListing vertices h) (fun partition =>
    ∀ vertex, selected (partition.owner vertex) ↔ selected vertex)

abbrev FixedMarkedSinkRegionAssembly (vertices : FiniteListing V) (h : V) (selected : V → Prop) (k : Nat) :=
  Sigma (fun partition : {p : SaturatedPointedPartition V h selected // partitionBlockCount vertices p.val = k} =>
    PartitionMarkedSinkAssembly partition.val.val (fun root => selected root.val))

noncomputable def fixedMarkedSinkAssemblyListing (vertices : FiniteListing V) (h : V) (selected : V → Prop) (k : Nat) :
    FiniteListing (FixedMarkedSinkRegionAssembly vertices h selected k) :=
  sigmaListing (subtypeListing (saturatedPointedPartitionListing vertices h selected)
    (fun partition => partitionBlockCount vertices partition.val = k))
    (fun partition => partitionMarkedSinkAssemblyListing vertices partition.val.val (fun root => selected root.val))

noncomputable def markedPartitionSign (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) (selected : V → Prop) : Int :=
  AlternatingSign (selectionSize (partitionRootListing vertices partition).elements (fun root => selected root.val))

noncomputable def fixedMarkedSinkAssemblyCount (vertices : FiniteListing V) (h : V) (selected : V → Prop) (k : Nat) : Int :=
  ((fixedMarkedSinkAssemblyListing vertices h selected k).elements.map
    (fun assembly => markedPartitionSign vertices assembly.fst.val.val selected)).sum

noncomputable def fixedMarkedSinkPartitionWeight (vertices : FiniteListing V) {h : V} (selected : V → Prop) (k : Nat)
    (partition : SaturatedPointedPartition V h selected) : Int :=
  if partitionBlockCount vertices partition.val = k then
    markedPartitionSign vertices partition.val selected *
      (finiteCardinality ⟨partitionMarkedSinkAssemblyListing vertices partition.val (fun root => selected root.val)⟩ : Int)
  else 0

theorem finite_listing_constant_integer {A : Type u} (listing : FiniteListing A) (value : Int) :
    (listing.elements.map (fun _ => value)).sum = value * (finiteCardinality ⟨listing⟩ : Int) := by
  have terms : listing.elements.map (fun _ => value) = listing.elements.map (fun _ => value * 1) := by
    simp only [Int.mul_one]
  rw [terms, sum_map_mul_left_integer, finite_listing_ones_integer]

theorem fixed_marked_sink_assembly_partition_sum (vertices : FiniteListing V) (h : V) (selected : V → Prop) (k : Nat) :
    fixedMarkedSinkAssemblyCount vertices h selected k =
      ((saturatedPointedPartitionListing vertices h selected).elements.map
        (fixedMarkedSinkPartitionWeight vertices selected k)).sum := by
  let partitions := subtypeListing (saturatedPointedPartitionListing vertices h selected)
    (fun partition => partitionBlockCount vertices partition.val = k)
  have rows := weighted_sigma_sum_integer partitions
    (fun partition => partitionMarkedSinkAssemblyListing vertices partition.val.val (fun root => selected root.val))
    (fun assembly => markedPartitionSign vertices assembly.fst.val.val selected)
  have inner := congrArg List.sum (List.map_congr_left (l := partitions.elements)
    (fun partition _ => finite_listing_constant_integer
      (partitionMarkedSinkAssemblyListing vertices partition.val.val (fun root => selected root.val))
      (markedPartitionSign vertices partition.val.val selected)))
  exact rows.trans (inner.trans (weighted_subtype_sum_integer
    (saturatedPointedPartitionListing vertices h selected)
    (fun partition => partitionBlockCount vertices partition.val = k)
    (fun partition => markedPartitionSign vertices partition.val selected *
      (finiteCardinality ⟨partitionMarkedSinkAssemblyListing vertices partition.val (fun root => selected root.val)⟩ : Int))))

theorem split_fixed_marked_sink_partition_weight {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside) (k : Nat) :
    fixedMarkedSinkPartitionWeight vertices selected k (joinSplitSaturatedPartition data) =
      markedSinkPartitionPairWeight (optionListing (splitSelectedListing vertices selected)) none
        (splitComplementListing vertices selected) ⟨h, outside⟩ k data := by
  unfold fixedMarkedSinkPartitionWeight
  change (if partitionBlockCount vertices (joinSplitPointedPartition data) = k then
    markedPartitionSign vertices (joinSplitPointedPartition data) selected *
      (finiteCardinality ⟨partitionMarkedSinkAssemblyListing vertices (joinSplitPointedPartition data)
        (fun root => selected root.val)⟩ : Int) else 0) = _
  rw [split_joined_partition_root_count vertices data, split_marked_sink_region_assembly_count vertices data]
  unfold markedPartitionSign
  rw [split_selected_header_count vertices data]
  unfold markedSinkPartitionPairWeight
  by_cases same : partitionBlockCount (optionListing (splitSelectedListing vertices selected)) data.fst +
      partitionBlockCount (splitComplementListing vertices selected) data.snd = k
  · rw [if_pos same, if_pos same, Int.natCast_mul, Int.natCast_mul]
    ac_rfl
  · rw [if_neg same, if_neg same]

theorem fixed_marked_sink_assembly_split_sum {h : V} {selected : V → Prop} (outside : ¬ selected h)
    (vertices : FiniteListing V) (k : Nat) :
    fixedMarkedSinkAssemblyCount vertices h selected k =
      ((productListing
        (pointedPartitionListing (optionListing (splitSelectedListing vertices selected)) none)
        (pointedPartitionListing (splitComplementListing vertices selected) ⟨h, outside⟩)).elements.map
        (markedSinkPartitionPairWeight (optionListing (splitSelectedListing vertices selected)) none
          (splitComplementListing vertices selected) ⟨h, outside⟩ k)).sum := by
  rw [fixed_marked_sink_assembly_partition_sum]
  have reindex := weighted_sum_relabel_integer (saturatedPointedPartitionListing vertices h selected)
    (productListing
      (pointedPartitionListing (optionListing (splitSelectedListing vertices selected)) none)
      (pointedPartitionListing (splitComplementListing vertices selected) ⟨h, outside⟩))
    (saturatedPointedPartitionLabels outside) (fixedMarkedSinkPartitionWeight vertices selected k)
    (fun data => fixedMarkedSinkPartitionWeight vertices selected k (joinSplitSaturatedPartition data))
    (fun partition => congrArg (fixedMarkedSinkPartitionWeight vertices selected k)
      (join_split_saturated_pointed_partition outside partition).symm)
  exact reindex.trans (congrArg List.sum (List.map_congr_left
    (fun data _ => split_fixed_marked_sink_partition_weight vertices data k)))

noncomputable def markedSinkAssemblyConvolution (unmarked marked k : Nat) : Int :=
  IntPrefixSum (marked + 1) (fun m => (RegionBlockNumber marked m : Int) *
    (if m ≤ k then AlternatingSign m * (RegionAcyclicAssemblyNumber unmarked (k - m) : Int) *
      (2 ^ (unmarked * m) : Nat) else 0))

/-- The first displayed marked table counts actual fixed-color assemblies with the sign of their marked sink blocks. -/
theorem fixed_marked_sink_assembly_count_convolution {h : V} {selected : V → Prop} (outside : ¬ selected h)
    (vertices : FiniteListing V) (k : Nat) :
    fixedMarkedSinkAssemblyCount vertices h selected k =
      markedSinkAssemblyConvolution ((splitComplementListing vertices selected).elements.length - 1)
        (splitSelectedListing vertices selected).elements.length k := by
  rw [fixed_marked_sink_assembly_split_sum outside vertices k,
    marked_sink_partition_pair_block_convolution]
  rw [option_listing_size, Nat.add_sub_cancel]
  rfl

end ReducibleFlow.Formal

