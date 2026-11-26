module
public import RestrictedPartitionRegionTransport
public import EquivariantAnchorOrbitCounting
public import PartitionBlockOrbitPeriods
public import PrueferWordSums

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {A : Type u} {B : Type w}

noncomputable def EquivariantPartitionRegionNumber (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) : Nat :=
  finiteCardinality ⟨equivariantPartitionRegionFamilyListing vertices partition⟩

noncomputable def EquivariantDecoratedPartitionNumber (vertices : FiniteListing V)
    (permutation : LabelIso V V) : Nat :=
  finiteCardinality ⟨equivariantDecoratedPartitionListing vertices permutation⟩

abbrev EquivariantSingleOrbitDecoratedPartition (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) :=
  Sigma (fun partition : {partition : EquivariantSetPartition permutation //
    PartitionSingleBlockOrbit partition anchor} => EquivariantPartitionRegionFamily vertices partition.val)

noncomputable def equivariantSingleOrbitDecoratedPartitionListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) :
    FiniteListing (EquivariantSingleOrbitDecoratedPartition vertices permutation anchor) :=
  sigmaListing (subtypeListing (equivariantSetPartitionListing vertices permutation) _)
    (fun partition => equivariantPartitionRegionFamilyListing vertices partition.val)

noncomputable def EquivariantSingleOrbitDecoratedPartitionNumber (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) : Nat :=
  finiteCardinality ⟨equivariantSingleOrbitDecoratedPartitionListing vertices permutation anchor⟩

theorem equivariant_decorated_partition_count_sum (vertices : FiniteListing V) (permutation : LabelIso V V) :
    EquivariantDecoratedPartitionNumber vertices permutation =
      ((equivariantSetPartitionListing vertices permutation).elements.map
        (EquivariantPartitionRegionNumber vertices)).sum :=
  cardinality_sigma (equivariantSetPartitionListing vertices permutation)
    (fun partition => ⟨equivariantPartitionRegionFamilyListing vertices partition⟩)
    ⟨equivariantDecoratedPartitionListing vertices permutation⟩

theorem equivariant_single_orbit_decorated_count_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) :
    EquivariantSingleOrbitDecoratedPartitionNumber vertices permutation anchor =
      ((subtypeListing (equivariantSetPartitionListing vertices permutation)
        (fun partition => PartitionSingleBlockOrbit partition anchor)).elements.map
        (fun partition => EquivariantPartitionRegionNumber vertices partition.val)).sum :=
  cardinality_sigma (subtypeListing (equivariantSetPartitionListing vertices permutation) _)
    (fun partition => ⟨equivariantPartitionRegionFamilyListing vertices partition.val⟩)
    ⟨equivariantSingleOrbitDecoratedPartitionListing vertices permutation anchor⟩

theorem joined_equivariant_partition_region_number (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation)
    (left : EquivariantSetPartition (invariantSubsetPermutation permutation selected))
    (right : EquivariantSetPartition
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))) :
    EquivariantPartitionRegionNumber vertices (joinEquivariantPartitions permutation selected left right) =
      EquivariantPartitionRegionNumber (subtypeListing vertices selected.val) left *
      EquivariantPartitionRegionNumber (subtypeListing vertices (fun v => ¬ selected.val v)) right := by
  have counted := equivariant_partition_region_restriction_count vertices
    (joinEquivariantPartitions permutation selected left right) selected
    (joined_equivariant_partition_saturated permutation selected left right)
  rw [restrict_join_equivariant_partition_left, restrict_join_equivariant_partition_right] at counted
  exact counted

theorem weighted_product_separable_sum (first : FiniteListing A) (second : FiniteListing B)
    (leftWeight : A → Nat) (rightWeight : B → Nat) :
    ((productListing first second).elements.map (fun pair => leftWeight pair.fst * rightWeight pair.snd)).sum =
      (first.elements.map leftWeight).sum * (second.elements.map rightWeight).sum := by
  rw [weighted_product_sum]
  have inner : ∀ a, (second.elements.map (fun b => leftWeight a * rightWeight b)).sum =
      leftWeight a * (second.elements.map rightWeight).sum :=
    fun a => sum_map_mul_left second.elements rightWeight (leftWeight a)
  exact (congrArg List.sum (List.map_congr_left (fun a _ => inner a))).trans
    (sum_map_mul_right_nat first.elements (second.elements.map rightWeight).sum leftWeight)

set_option maxHeartbeats 800000 in
/-- Canonical anchor-orbit decomposition including every pointed region
and every covariance condition, on the literal restricted vertex sets. -/
theorem equivariant_decorated_partition_anchor_orbit_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (anchor : V) :
    EquivariantDecoratedPartitionNumber vertices permutation =
      ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map
        (fun selected : AnchoredInvariantSelection permutation anchor =>
        EquivariantSingleOrbitDecoratedPartitionNumber (subtypeListing vertices selected.val.val)
          (invariantSubsetPermutation permutation selected.val) ⟨anchor, selected.property⟩ *
        EquivariantDecoratedPartitionNumber (subtypeListing vertices (fun v => ¬ selected.val.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)))).sum := by
  rw [equivariant_decorated_partition_count_sum]
  let labels := equivariantAnchorOrbitSplitLabels permutation anchor
  have split := weighted_sum_relabel (equivariantSetPartitionListing vertices permutation)
    (equivariantAnchorOrbitSplitListing vertices permutation anchor) labels
    (EquivariantPartitionRegionNumber vertices)
    (fun data : EquivariantAnchorOrbitSplit permutation anchor =>
      EquivariantPartitionRegionNumber (subtypeListing vertices data.fst.val.val) data.snd.fst.val *
      EquivariantPartitionRegionNumber (subtypeListing vertices (fun v => ¬ data.fst.val.val v)) data.snd.snd)
    (fun partition => by
      have joined := joined_equivariant_partition_region_number vertices permutation
        (splitEquivariantAnchorOrbitPartition permutation anchor partition).fst.val
        (splitEquivariantAnchorOrbitPartition permutation anchor partition).snd.fst.val
        (splitEquivariantAnchorOrbitPartition permutation anchor partition).snd.snd
      exact (congrArg (EquivariantPartitionRegionNumber vertices)
        (join_split_equivariant_anchor_orbit permutation anchor partition)).symm.trans joined)
  refine split.trans ((weighted_sigma_sum (anchoredInvariantSelectionListing vertices permutation anchor)
    (fun selected => productListing (selectedSingleBlockOrbitListing vertices permutation anchor selected)
      (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val.val v))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))))
    (fun data : EquivariantAnchorOrbitSplit permutation anchor =>
      EquivariantPartitionRegionNumber (subtypeListing vertices data.fst.val.val) data.snd.fst.val *
      EquivariantPartitionRegionNumber (subtypeListing vertices (fun v => ¬ data.fst.val.val v)) data.snd.snd)).trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  have separated := weighted_product_separable_sum
    (selectedSingleBlockOrbitListing vertices permutation anchor selected)
    (equivariantSetPartitionListing (subtypeListing vertices (fun v => ¬ selected.val.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val)))
    (fun partition => EquivariantPartitionRegionNumber (subtypeListing vertices selected.val.val) partition.val)
    (EquivariantPartitionRegionNumber (subtypeListing vertices (fun v => ¬ selected.val.val v)))
  exact separated.trans (congr (congrArg Nat.mul
    (equivariant_single_orbit_decorated_count_sum (subtypeListing vertices selected.val.val)
      (invariantSubsetPermutation permutation selected.val) ⟨anchor, selected.property⟩).symm)
    (equivariant_decorated_partition_count_sum (subtypeListing vertices (fun v => ¬ selected.val.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))).symm)

end ReducibleFlow.Formal

