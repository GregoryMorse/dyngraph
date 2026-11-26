module
public import MarkedSaturatedPartitions
public import SelectedRegionAssemblyCounting
public import RetainedForestSieve

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def nonemptySourceSign (k : Nat) : Int := if k = 0 then 0 else AlternatingSign (k + 1)

noncomputable def partitionSourceWeight (vertices : FiniteListing V) (k : Nat) {h : V}
    (data : RootMarkedPointedPartition V h) : Int :=
  if partitionBlockCount vertices data.fst = k then
    nonemptySourceSign (selectionSize (partitionRootListing vertices data.fst).elements data.snd) *
      (finiteCardinality ⟨selectedEventListing (partitionRegionAssemblyListing vertices data.fst)
        (partitionRootListing vertices data.fst)
        (fun assembly head => Source (headerCondensation (regionAssemblyHeaderOwner data.fst) assembly.snd.val) head)
        data.snd⟩ : Int)
  else 0

theorem region_assembly_marked_partition_sum (vertices : FiniteListing V) (h : V) (k : Nat)
    (positive : 0 < k) :
    (finiteCardinality ⟨regionAcyclicAssemblyListing vertices h k⟩ : Int) =
      ((rootMarkedPartitionListing vertices h).elements.map (partitionSourceWeight vertices k)).sum := by
  let row : PointedPartition V h → Int := fun partition =>
    ((predicateCandidates (partitionRootListing vertices partition).elements).map (fun selected =>
      nonemptySourceSign (selectionSize (partitionRootListing vertices partition).elements selected) *
        (finiteCardinality ⟨selectedEventListing (partitionRegionAssemblyListing vertices partition)
          (partitionRootListing vertices partition)
          (fun assembly head => Source (headerCondensation (regionAssemblyHeaderOwner partition) assembly.snd.val) head)
          selected⟩ : Int))).sum
  have sieve := region_acyclic_assembly_source_sieve vertices h k positive
  change (finiteCardinality ⟨regionAcyclicAssemblyListing vertices h k⟩ : Int) =
    ((selectedPartitionListing vertices h k).elements.map (fun partition => row partition.val)).sum at sieve
  have filter := weighted_subtype_sum_integer (pointedPartitionListing vertices h)
    (fun partition => partitionBlockCount vertices partition = k) row
  have rows := weighted_sigma_sum_integer (pointedPartitionListing vertices h)
    (fun partition => predicateListing (partitionRootListing vertices partition).elements
      (partitionRootListing vertices partition).complete) (partitionSourceWeight vertices k)
  have terms : ∀ partition : PointedPartition V h,
      (((predicateListing (partitionRootListing vertices partition).elements
        (partitionRootListing vertices partition).complete).elements.map
        (fun marked => partitionSourceWeight vertices k ⟨partition, marked⟩)).sum) =
      (if partitionBlockCount vertices partition = k then row partition else 0) := by
    intro partition
    have elements : (predicateListing (partitionRootListing vertices partition).elements
        (partitionRootListing vertices partition).complete).elements =
        predicateCandidates (partitionRootListing vertices partition).elements :=
      uniqueList_eq_of_nodup (predicateCandidates_nodup (partitionRootListing vertices partition).nodup)
    rw [elements]
    by_cases equal : partitionBlockCount vertices partition = k
    · simp only [partitionSourceWeight, if_pos equal]
      rfl
    · simp only [partitionSourceWeight, if_neg equal]
      exact sum_map_zero_integer _
  exact sieve.trans (filter.trans (rows.trans
    (congrArg List.sum (List.map_congr_left (fun partition _ => terms partition)))).symm)

abbrev SplitMarkedPartitionData (V : Type u) (h : V) :=
  Sigma (fun selected : {S : V → Prop // ¬ S h} => SplitPointedPartitionData V h selected.val selected.property)

noncomputable def markedSaturatedToSplit {h : V} (data : MarkedSaturatedPartitionData V h) :
    SplitMarkedPartitionData V h := ⟨data.fst, splitSaturatedPointedPartition data.fst.property data.snd⟩

noncomputable def splitToMarkedSaturated {h : V} (data : SplitMarkedPartitionData V h) :
    MarkedSaturatedPartitionData V h := ⟨data.fst, joinSplitSaturatedPartition data.snd⟩

theorem marked_saturated_split_roundtrip {h : V} (data : MarkedSaturatedPartitionData V h) :
    splitToMarkedSaturated (markedSaturatedToSplit data) = data := by
  rcases data with ⟨selected, partition⟩
  change (⟨selected, joinSplitSaturatedPartition (splitSaturatedPointedPartition selected.property partition)⟩ :
    MarkedSaturatedPartitionData V h) = ⟨selected, partition⟩
  rw [join_split_saturated_pointed_partition]

theorem split_marked_saturated_roundtrip {h : V} (data : SplitMarkedPartitionData V h) :
    markedSaturatedToSplit (splitToMarkedSaturated data) = data := by
  rcases data with ⟨selected, partition⟩
  change (⟨selected, splitSaturatedPointedPartition selected.property (joinSplitSaturatedPartition partition)⟩ :
    SplitMarkedPartitionData V h) = ⟨selected, partition⟩
  rw [split_join_saturated_pointed_partition]

noncomputable def markedSaturatedSplitLabels (V : Type u) (h : V) :
    LabelIso (MarkedSaturatedPartitionData V h) (SplitMarkedPartitionData V h) where
  forward := markedSaturatedToSplit
  backward := splitToMarkedSaturated
  left_inverse := marked_saturated_split_roundtrip
  right_inverse := split_marked_saturated_roundtrip

noncomputable def splitMarkedPartitionListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (SplitMarkedPartitionData V h) :=
  sigmaListing (subtypeListing (predicateListing vertices.elements vertices.complete) (fun selected => ¬ selected h))
    (fun selected => productListing
      (pointedPartitionListing (optionListing (splitSelectedListing vertices selected.val)) none)
      (pointedPartitionListing (splitComplementListing vertices selected.val) ⟨h, selected.property⟩))

noncomputable def splitPartitionSourceWeight (vertices : FiniteListing V) (k : Nat) {h : V}
    (data : SplitMarkedPartitionData V h) : Int :=
  let leftSize := partitionBlockCount (optionListing (splitSelectedListing vertices data.fst.val)) data.snd.fst
  let rightSize := partitionBlockCount (splitComplementListing vertices data.fst.val) data.snd.snd
  if leftSize + rightSize = k then
    nonemptySourceSign leftSize *
      (finiteCardinality ⟨partitionRegionListing (optionListing (splitSelectedListing vertices data.fst.val)) data.snd.fst⟩ : Int) *
      (finiteCardinality ⟨partitionRegionAssemblyListing (splitComplementListing vertices data.fst.val) data.snd.snd⟩ : Int) *
      (2 ^ ((splitSelectedListing vertices data.fst.val).elements.length * rightSize) : Nat)
  else 0

theorem split_partition_source_weight_exact (vertices : FiniteListing V) (k : Nat) {h : V}
    (data : SplitMarkedPartitionData V h) :
    partitionSourceWeight vertices k (saturatedToMarkedPartition (splitToMarkedSaturated data)) =
      splitPartitionSourceWeight vertices k data := by
  change (if partitionBlockCount vertices (joinSplitPointedPartition data.snd) = k then
    nonemptySourceSign (selectionSize (partitionRootListing vertices (joinSplitPointedPartition data.snd)).elements
      (fun root => data.fst.val root.val)) *
      (finiteCardinality ⟨selectedEventListing (partitionRegionAssemblyListing vertices (joinSplitPointedPartition data.snd))
        (partitionRootListing vertices (joinSplitPointedPartition data.snd))
        (fun assembly head => Source
          (headerCondensation (regionAssemblyHeaderOwner (joinSplitPointedPartition data.snd)) assembly.snd.val) head)
        (fun root => data.fst.val root.val)⟩ : Int)
      else 0) = _
  rw [split_joined_partition_root_count vertices data.snd, split_selected_header_count vertices data.snd,
    split_selected_region_assembly_count vertices data.snd]
  unfold splitPartitionSourceWeight
  by_cases same : partitionBlockCount (optionListing (splitSelectedListing vertices data.fst.val)) data.snd.fst +
      partitionBlockCount (splitComplementListing vertices data.fst.val) data.snd.snd = k
  · simp only [if_pos same, Int.natCast_mul, Int.mul_assoc]
  · simp only [if_neg same]

theorem region_assembly_split_partition_sum (vertices : FiniteListing V) (h : V) (k : Nat)
    (positive : 0 < k) :
    (finiteCardinality ⟨regionAcyclicAssemblyListing vertices h k⟩ : Int) =
      ((splitMarkedPartitionListing vertices h).elements.map (splitPartitionSourceWeight vertices k)).sum := by
  rw [region_assembly_marked_partition_sum vertices h k positive,
    root_marked_saturated_partition_sum vertices h (partitionSourceWeight vertices k)]
  have reindex := weighted_sum_relabel_integer (markedSaturatedPartitionListing vertices h)
    (splitMarkedPartitionListing vertices h) (markedSaturatedSplitLabels V h)
    (fun data => partitionSourceWeight vertices k (saturatedToMarkedPartition data))
    (fun data => partitionSourceWeight vertices k (saturatedToMarkedPartition (splitToMarkedSaturated data)))
    (fun data => congrArg (fun data => partitionSourceWeight vertices k (saturatedToMarkedPartition data))
      (marked_saturated_split_roundtrip data).symm)
  exact reindex.trans (congrArg List.sum (List.map_congr_left
    (fun data _ => split_partition_source_weight_exact vertices k data)))

end ReducibleFlow.Formal

