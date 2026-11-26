module
public import StrongSetAnchorSplitting
public import StrongSetSignedCounts
public import TransitivePermutationInventories
public import PartitionBlockOrbitInventories

@[expose] public section

/-! The canonical anchor orbit contributes exactly one minus sign.
The resulting whole signed graph identity has no free crossing arcs. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem strong_set_joined_block_orbit_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation)
    (left : EquivariantSetPartition (invariantSubsetPermutation permutation selected))
    (right : EquivariantSetPartition
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) :
    strongSetBlockOrbitCount vertices (joinEquivariantPartitions permutation selected left right) =
      strongSetBlockOrbitCount (subtypeListing vertices selected.val) left +
        strongSetBlockOrbitCount (subtypeListing vertices (fun v => ¬ selected.val v)) right := by
  let first := equivariantPartitionBlockOrbitListing (subtypeListing vertices selected.val) left
  let second := equivariantPartitionBlockOrbitListing (subtypeListing vertices (fun v => ¬ selected.val v)) right
  let labels := (sumPermutationOrbitLabels (equivariantPartitionBlockPermutation left)
    (equivariantPartitionBlockPermutation right)).trans
    (equivariantOrbitLabels (joinedPartitionBlockLabels permutation selected left right)
      ((equivariantPartitionBlockPermutation left).sum (equivariantPartitionBlockPermutation right))
      (equivariantPartitionBlockPermutation (joinEquivariantPartitions permutation selected left right))
      (joined_partition_blocks_commute permutation selected left right))
  have count := bijection_listing_length (sumListing first second)
    (equivariantPartitionBlockOrbitListing vertices (joinEquivariantPartitions permutation selected left right))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact count.symm.trans (by simp only [sumListing, List.length_append, List.length_map]; rfl)

theorem strong_set_single_block_orbit_count (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (anchor : V)
    (single : PartitionSingleBlockOrbit partition anchor) : strongSetBlockOrbitCount vertices partition = 1 := by
  let singleton : FiniteListing (PermutationOrbit (equivariantPartitionBlockPermutation partition)) :=
    ⟨[permutationOrbitOf (equivariantPartitionBlockPermutation partition) (Quotient.mk partition.val anchor)],
      by simp, fun orbit => List.mem_singleton.mpr
        (transitive_permutation_unique_orbit (equivariantPartitionBlockPermutation partition)
          (Quotient.mk partition.val anchor) single orbit)⟩
  exact bijection_listing_length (equivariantPartitionBlockOrbitListing vertices partition) singleton
    id id (fun _ => rfl) (fun _ => rfl)

theorem strong_set_anchor_joined_sign (vertices : FiniteListing V) (permutation : LabelIso V V) (anchor : V)
    (data : EquivariantAnchorOrbitSplit permutation anchor) :
    AlternatingSign (strongSetBlockOrbitCount vertices (joinEquivariantAnchorOrbitSplit permutation anchor data)) =
      -AlternatingSign (strongSetBlockOrbitCount (subtypeListing vertices (fun v => ¬ data.fst.val.val v)) data.snd.snd) := by
  change AlternatingSign (strongSetBlockOrbitCount vertices
    (joinEquivariantPartitions permutation data.fst.val data.snd.fst.val data.snd.snd)) = _
  rw [strong_set_joined_block_orbit_count,
    strong_set_single_block_orbit_count (subtypeListing vertices data.fst.val.val) data.snd.fst.val
      ⟨anchor, data.fst.property⟩ data.snd.fst.property,
    Nat.add_comm 1, alternating_sign_succ]

theorem strong_set_anchor_whole_literal_signed_reindex (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) (loops : Bool) :
    sccSourceDiscreteSignedCount vertices permutation loops =
      ((strongSetAnchorSplitDataListing vertices permutation anchor loops).elements.map (fun data =>
        -AlternatingSign (strongSetBlockOrbitCount
          (subtypeListing vertices (fun v => ¬ data.fst.fst.val.val v)) data.fst.snd.snd))).sum := by
  apply weighted_sum_relabel_integer _ _ (strongSetAnchorGraphLabels permutation anchor loops)
  intro graph
  have count := strong_set_extract_orbit_count vertices graph
  have partition := strong_set_anchor_reconstructed_partition permutation anchor loops
    ((strongSetAnchorGraphLabels permutation anchor loops).forward graph)
  rw [strong_set_anchor_graph_roundtrip] at partition
  exact (congrArg AlternatingSign count).trans
    ((congrArg (fun blocks => AlternatingSign (strongSetBlockOrbitCount vertices blocks)) partition).trans
      (strong_set_anchor_joined_sign vertices permutation anchor _))

theorem strong_set_joined_covariant_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation)
    (left : EquivariantSetPartition (invariantSubsetPermutation permutation selected))
    (right : EquivariantSetPartition
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) (loops : Bool) :
    finiteCardinality ⟨strongSetCovariantAtomsListing vertices loops
      (joinEquivariantPartitions permutation selected left right)⟩ =
      finiteCardinality ⟨strongSetCovariantAtomsListing (subtypeListing vertices selected.val) loops left⟩ *
        finiteCardinality ⟨strongSetCovariantAtomsListing
          (subtypeListing vertices (fun v => ¬ selected.val v)) loops right⟩ := by
  have count := strong_set_covariant_saturated_product vertices
    (joinEquivariantPartitions permutation selected left right) selected
    (joined_equivariant_partition_saturated permutation selected left right) loops
  rw [restrict_join_equivariant_partition_left, restrict_join_equivariant_partition_right] at count
  exact count

abbrev StrongSetSingleOrbitPopulation (permutation : LabelIso V V) (anchor : V) (loops : Bool) :=
  Sigma (fun partition : {partition : EquivariantSetPartition permutation // PartitionSingleBlockOrbit partition anchor} =>
    StrongSetCovariantAtoms partition.val loops)

noncomputable def strongSetSingleOrbitPopulationListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) (loops : Bool) :
    FiniteListing (StrongSetSingleOrbitPopulation permutation anchor loops) :=
  sigmaListing (subtypeListing (equivariantSetPartitionListing vertices permutation) _)
    (fun partition => strongSetCovariantAtomsListing vertices loops partition.val)

noncomputable def strongSetSingleOrbitCount (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) (loops : Bool) : Nat :=
  finiteCardinality ⟨strongSetSingleOrbitPopulationListing vertices permutation anchor loops⟩

theorem strong_set_single_orbit_count_partition_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) (loops : Bool) :
    strongSetSingleOrbitCount vertices permutation anchor loops =
      ((subtypeListing (equivariantSetPartitionListing vertices permutation)
        (fun partition => PartitionSingleBlockOrbit partition anchor)).elements.map (fun partition =>
          finiteCardinality ⟨strongSetCovariantAtomsListing vertices loops partition.val⟩)).sum :=
  cardinality_sigma (subtypeListing (equivariantSetPartitionListing vertices permutation)
    (fun partition => PartitionSingleBlockOrbit partition anchor))
    (fun partition => ⟨strongSetCovariantAtomsListing vertices loops partition.val⟩)
    ⟨strongSetSingleOrbitPopulationListing vertices permutation anchor loops⟩

theorem strong_set_anchor_partition_signed_weight (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) (loops : Bool)
    (data : EquivariantAnchorOrbitSplit permutation anchor) :
    AlternatingSign (strongSetBlockOrbitCount vertices (joinEquivariantAnchorOrbitSplit permutation anchor data)) *
      (finiteCardinality ⟨strongSetCovariantAtomsListing vertices loops
        (joinEquivariantAnchorOrbitSplit permutation anchor data)⟩ : Int) =
      -(finiteCardinality ⟨strongSetCovariantAtomsListing (subtypeListing vertices data.fst.val.val)
        loops data.snd.fst.val⟩ : Int) *
      (AlternatingSign (strongSetBlockOrbitCount (subtypeListing vertices (fun v => ¬ data.fst.val.val v)) data.snd.snd) *
        (finiteCardinality ⟨strongSetCovariantAtomsListing
          (subtypeListing vertices (fun v => ¬ data.fst.val.val v)) loops data.snd.snd⟩ : Int)) := by
  rw [strong_set_anchor_joined_sign]
  change -AlternatingSign _ * (finiteCardinality ⟨strongSetCovariantAtomsListing vertices loops
    (joinEquivariantPartitions permutation data.fst.val data.snd.fst.val data.snd.snd)⟩ : Int) = _
  rw [strong_set_joined_covariant_count vertices permutation data.fst.val data.snd.fst.val data.snd.snd loops,
    Int.natCast_mul]
  simpa only [Int.neg_mul] using congrArg (fun value : Int => -value)
    (Int.mul_left_comm
      (AlternatingSign (strongSetBlockOrbitCount (subtypeListing vertices (fun v => ¬ data.fst.val.val v)) data.snd.snd))
      (finiteCardinality ⟨strongSetCovariantAtomsListing (subtypeListing vertices data.fst.val.val) loops data.snd.fst.val⟩ : Int)
      (finiteCardinality ⟨strongSetCovariantAtomsListing
        (subtypeListing vertices (fun v => ¬ data.fst.val.val v)) loops data.snd.snd⟩ : Int))

theorem strong_set_selected_single_orbit_negative_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) (loops : Bool)
    (selected : AnchoredInvariantSelection permutation anchor) :
    ((selectedSingleBlockOrbitListing vertices permutation anchor selected).elements.map (fun partition =>
      -(finiteCardinality ⟨strongSetCovariantAtomsListing (subtypeListing vertices selected.val.val)
        loops partition.val⟩ : Int))).sum =
      -(strongSetSingleOrbitCount (subtypeListing vertices selected.val.val)
        (invariantSubsetPermutation permutation selected.val) ⟨anchor, selected.property⟩ loops : Int) := by
  rw [strong_set_single_orbit_count_partition_sum, sum_map_neg_integer, sum_map_nat_cast]
  rfl

theorem strong_set_anchor_whole_signed_convolution (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) (loops : Bool) :
    sccSourceDiscreteSignedCount vertices permutation loops =
      ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map (fun selected : AnchoredInvariantSelection permutation anchor =>
        -(strongSetSingleOrbitCount (subtypeListing vertices selected.val.val)
          (invariantSubsetPermutation permutation selected.val) ⟨anchor, selected.property⟩ loops : Int) *
        sccSourceDiscreteSignedCount (subtypeListing vertices (fun v => ¬ selected.val.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)) loops)).sum := by
  rw [strong_set_whole_signed_partition_count]
  have split := equivariant_partition_anchor_orbit_weighted_sum vertices permutation anchor
    (fun partition => AlternatingSign (strongSetBlockOrbitCount vertices partition) *
      (finiteCardinality ⟨strongSetCovariantAtomsListing vertices loops partition⟩ : Int))
  refine split.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  let first := selectedSingleBlockOrbitListing vertices permutation anchor selected
  let second := equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))
  let leftWeight := fun partition : SelectedSingleBlockOrbit permutation anchor selected =>
    -(finiteCardinality ⟨strongSetCovariantAtomsListing (subtypeListing vertices selected.val.val)
      loops partition.val⟩ : Int)
  let rightWeight := fun partition : EquivariantSetPartition
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)) =>
    AlternatingSign (strongSetBlockOrbitCount (subtypeListing vertices (fun v => ¬ selected.val.val v)) partition) *
      (finiteCardinality ⟨strongSetCovariantAtomsListing (subtypeListing vertices (fun v => ¬ selected.val.val v))
        loops partition⟩ : Int)
  have terms := congrArg List.sum (List.map_congr_left (l := (productListing first second).elements)
    (fun pair _ => strong_set_anchor_partition_signed_weight vertices permutation anchor loops ⟨selected, pair⟩))
  refine terms.trans ?_
  rw [weighted_product_sum_integer]
  have inner := congrArg List.sum (List.map_congr_left (l := first.elements)
    (fun part _ => sum_map_mul_left_integer second.elements (leftWeight part) rightWeight))
  refine inner.trans ?_
  rw [sum_map_mul_right_integer]
  have leftSum := strong_set_selected_single_orbit_negative_sum vertices permutation anchor loops selected
  rw [leftSum]
  exact congrArg (fun value =>
    -(strongSetSingleOrbitCount (subtypeListing vertices selected.val.val)
      (invariantSubsetPermutation permutation selected.val) ⟨anchor, selected.property⟩ loops : Int) * value)
    (strong_set_whole_signed_partition_count (subtypeListing vertices (fun v => ¬ selected.val.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)) loops).symm

end ReducibleFlow.Formal

