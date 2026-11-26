module
public import EquivariantQuotientMarkedReturnSieve
public import EquivariantSignedMarkedInventoryFibers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def EquivariantBlockMarkedReturnWeight (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : EquivariantBlockMarkedPartition permutation) : Int :=
  EquivariantQuotientMarkedReturnCoreWeight vertices data.fst data.snd *
    (EquivariantQuotientFreeReturnBits vertices data.fst data.snd : Int)

noncomputable def EquivariantUnmarkedReturnChoices (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) : Nat :=
  2 ^ ((quotientListing vertices (permutationOrbitSetoid permutation)).elements.length -
    InvariantPredicateOrbitSize vertices permutation selected)

noncomputable def EquivariantMarkedReturnCoreNumber (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) : Int :=
  ((equivariantSaturatedMarkedSinkPartitionListing vertices permutation selected).elements.map
    (equivariantSignedMarkedCoreWeight vertices permutation selected
      (fun partition => EquivariantSaturatedReachableMarkedPoolGraph partition sourceRootPoolPermutation)
      (equivariantSaturatedReachableMarkedPoolGraphListing unitListing sourceRootPoolPermutation vertices))).sum

theorem equivariant_quotient_marked_core_support_weight (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : EquivariantVertexMarkedPartition permutation) :
    EquivariantQuotientMarkedReturnCoreWeight vertices data.snd.val
      (equivariantPartitionBlockSelection data.snd.val data.fst data.snd.property) =
      equivariantSignedMarkedCoreWeight vertices permutation data.fst
        (fun partition => EquivariantSaturatedReachableMarkedPoolGraph partition sourceRootPoolPermutation)
        (equivariantSaturatedReachableMarkedPoolGraphListing unitListing sourceRootPoolPermutation vertices) data.snd := rfl

theorem equivariant_quotient_free_return_support_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : EquivariantVertexMarkedPartition permutation) :
    EquivariantQuotientFreeReturnBits vertices data.snd.val
      (equivariantPartitionBlockSelection data.snd.val data.fst data.snd.property) =
      EquivariantUnmarkedReturnChoices vertices permutation data.fst := by
  have supports := congrArg Subtype.val
    ((equivariantPartitionMarkLabels data.snd.val).right_inverse ⟨data.fst, data.snd.property⟩)
  change equivariantPartitionMarkedVertices data.snd.val
    (equivariantPartitionBlockSelection data.snd.val data.fst data.snd.property) = data.fst at supports
  change 2 ^ (_ - InvariantPredicateOrbitSize vertices permutation
    (equivariantPartitionMarkedVertices data.snd.val
      (equivariantPartitionBlockSelection data.snd.val data.fst data.snd.property))) = _
  rw [supports]
  rfl

theorem equivariant_block_marked_return_support_weight (vertices : FiniteListing V)
    (permutation : LabelIso V V) (data : EquivariantVertexMarkedPartition permutation) :
    EquivariantBlockMarkedReturnWeight vertices permutation (equivariantVertexMarksToBlocks permutation data) =
      equivariantSignedMarkedCoreWeight vertices permutation data.fst
        (fun partition => EquivariantSaturatedReachableMarkedPoolGraph partition sourceRootPoolPermutation)
        (equivariantSaturatedReachableMarkedPoolGraphListing unitListing sourceRootPoolPermutation vertices) data.snd *
          (EquivariantUnmarkedReturnChoices vertices permutation data.fst : Int) := by
  change EquivariantQuotientMarkedReturnCoreWeight vertices data.snd.val
    (equivariantPartitionBlockSelection data.snd.val data.fst data.snd.property) *
      (EquivariantQuotientFreeReturnBits vertices data.snd.val
        (equivariantPartitionBlockSelection data.snd.val data.fst data.snd.property) : Int) = _
  rw [equivariant_quotient_marked_core_support_weight vertices permutation data,
    equivariant_quotient_free_return_support_count vertices permutation data]

/-- All block marks are reindexed by their saturated invariant vertex
support before the free return bits are factored out. -/
theorem equivariant_block_marked_return_support_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    ((equivariantBlockMarkedPartitionListing vertices permutation).elements.map
      (EquivariantBlockMarkedReturnWeight vertices permutation)).sum =
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        EquivariantMarkedReturnCoreNumber vertices permutation selected *
          (EquivariantUnmarkedReturnChoices vertices permutation selected : Int))).sum := by
  have reindexed := equivariant_partition_marked_integer_sum vertices permutation
    (EquivariantBlockMarkedReturnWeight vertices permutation)
  have weights := congrArg List.sum (List.map_congr_left (l :=
    (equivariantVertexMarkedPartitionListing vertices permutation).elements)
    (fun data _ => equivariant_block_marked_return_support_weight vertices permutation data))
  apply reindexed.trans (weights.trans _)
  have grouped := weighted_sigma_sum_integer (invariantPredicateListing vertices permutation)
    (fun selected => equivariantSaturatedMarkedSinkPartitionListing vertices permutation selected)
    (fun data => equivariantSignedMarkedCoreWeight vertices permutation data.fst
      (fun partition => EquivariantSaturatedReachableMarkedPoolGraph partition sourceRootPoolPermutation)
      (equivariantSaturatedReachableMarkedPoolGraphListing unitListing sourceRootPoolPermutation vertices) data.snd *
        (EquivariantUnmarkedReturnChoices vertices permutation data.fst : Int))
  apply grouped.trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact sum_map_mul_right_integer
    (equivariantSaturatedMarkedSinkPartitionListing vertices permutation selected).elements
    (EquivariantUnmarkedReturnChoices vertices permutation selected : Int)
    (equivariantSignedMarkedCoreWeight vertices permutation selected
      (fun partition => EquivariantSaturatedReachableMarkedPoolGraph partition sourceRootPoolPermutation)
      (equivariantSaturatedReachableMarkedPoolGraphListing unitListing sourceRootPoolPermutation vertices))

theorem equivariant_root_region_block_marked_return_sum {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h) :
    (finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation h⟩ : Int) =
      ((equivariantBlockMarkedPartitionListing (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)).elements.map
          (EquivariantBlockMarkedReturnWeight (subtypeListing vertices (fun v => v ≠ h))
            (fixedRootComplementPermutation permutation h fixed))).sum := by
  let complement := subtypeListing vertices (fun v => v ≠ h)
  let induced := fixedRootComplementPermutation permutation h fixed
  let partitions := equivariantSetPartitionListing complement induced
  have cast := congrArg (fun count : Nat => (count : Int))
    (equivariant_root_region_quotient_assembly_sum vertices permutation fixed)
  have rows := congrArg List.sum (List.map_congr_left (l := partitions.elements)
    (fun partition _ => equivariant_quotient_return_assembly_marked_sieve complement partition))
  have expanded := (sum_map_nat_cast partitions.elements
    (fun partition => finiteCardinality ⟨equivariantQuotientReturnAssemblyListing complement partition⟩)).symm.trans rows
  have grouped := weighted_sigma_sum_integer partitions
    (fun partition => invariantPredicateListing (quotientListing complement partition.val)
      (equivariantPartitionBlockPermutation partition)) (EquivariantBlockMarkedReturnWeight complement induced)
  exact cast.trans (expanded.trans grouped.symm)

theorem equivariant_root_region_marked_support_formula {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h) :
    (finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation h⟩ : Int) =
      ((invariantPredicateListing (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)).elements.map (fun selected =>
          EquivariantMarkedReturnCoreNumber (subtypeListing vertices (fun v => v ≠ h))
            (fixedRootComplementPermutation permutation h fixed) selected *
              (EquivariantUnmarkedReturnChoices (subtypeListing vertices (fun v => v ≠ h))
                (fixedRootComplementPermutation permutation h fixed) selected : Int))).sum :=
  (equivariant_root_region_block_marked_return_sum vertices permutation fixed).trans
    (equivariant_block_marked_return_support_sum (subtypeListing vertices (fun v => v ≠ h))
      (fixedRootComplementPermutation permutation h fixed))

end ReducibleFlow.Formal

