module
public import EquivariantRestrictedHeaderCounting
public import EquivariantOrbitMaps

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Orbits of an invariant subset are exactly the selected whole orbits,
not arbitrary subsets of the original orbit classes. -/
noncomputable def invariantSubsetOrbitLabels (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) :
    LabelIso (PermutationOrbit (invariantSubsetPermutation permutation selected))
      {orbit : PermutationOrbit permutation // (invariantPredicateOrbitLabels permutation).forward selected orbit} := by
  let subsetPermutation := invariantSubsetPermutation permutation selected
  let embed : {v // selected.val v} → V := Subtype.val
  have commutes : ∀ v, embed (subsetPermutation.forward v) = permutation.forward (embed v) := fun _ => rfl
  let orbitMap := equivariantOrbitMap subsetPermutation permutation embed commutes
  have membership : ∀ orbit, (invariantPredicateOrbitLabels permutation).forward selected (orbitMap orbit) := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h v => exact v.property
  have onto : ∀ orbit : {orbit : PermutationOrbit permutation //
      (invariantPredicateOrbitLabels permutation).forward selected orbit},
      ∃ source, orbitMap source = orbit.val := by
    intro orbit
    rcases orbit with ⟨orbit, member⟩
    revert member
    induction orbit using Quotient.inductionOn with
    | h v =>
      intro member
      exact ⟨permutationOrbitOf subsetPermutation ⟨v, member⟩, rfl⟩
  exact {
    forward := fun orbit => ⟨orbitMap orbit, membership orbit⟩
    backward := fun orbit => Classical.choose (onto orbit)
    left_inverse := fun orbit => equivariant_orbit_map_injective subsetPermutation permutation embed
      (fun {_ _} same => Subtype.ext same) commutes (Classical.choose_spec (onto _))
    right_inverse := fun orbit => Subtype.ext (Classical.choose_spec (onto orbit)) }

theorem invariant_subset_orbit_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) :
    finiteCardinality ⟨quotientListing (subtypeListing vertices selected.val)
      (permutationOrbitSetoid (invariantSubsetPermutation permutation selected))⟩ =
    selectionSize (quotientListing vertices (permutationOrbitSetoid permutation)).elements
      ((invariantPredicateOrbitLabels permutation).forward selected) := by
  let orbits := quotientListing vertices (permutationOrbitSetoid permutation)
  let selectedOrbits := subtypeListing orbits ((invariantPredicateOrbitLabels permutation).forward selected)
  let labels := invariantSubsetOrbitLabels permutation selected
  exact (cardinality_bijection
    ⟨quotientListing (subtypeListing vertices selected.val)
      (permutationOrbitSetoid (invariantSubsetPermutation permutation selected))⟩
    ⟨selectedOrbits⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    ((cardinality_from_listing ⟨selectedOrbits⟩ selectedOrbits).trans (selection_size_listing orbits _))

theorem restricted_partition_selected_orbit_count (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (selected : InvariantPredicate permutation) (saturated : PartitionSaturated partition.val selected.val) :
    selectionSize (equivariantPartitionBlockOrbitListing vertices partition).elements
      ((invariantPredicateOrbitLabels (equivariantPartitionBlockPermutation partition)).forward
        (equivariantPartitionBlockSelection partition selected saturated)) =
    (equivariantPartitionBlockOrbitListing (subtypeListing vertices selected.val)
      (equivariantPartitionRestriction partition selected)).elements.length := by
  let source := equivariantPartitionBlockOrbitListing (subtypeListing vertices selected.val)
    (equivariantPartitionRestriction partition selected)
  let blockSelection := equivariantPartitionBlockSelection partition selected saturated
  let target := quotientListing (subtypeListing (quotientListing vertices partition.val) blockSelection.val)
    (permutationOrbitSetoid (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition) blockSelection))
  let labels := equivariantOrbitLabels (restrictedPartitionBlockLabels partition selected saturated)
    (equivariantPartitionBlockPermutation (equivariantPartitionRestriction partition selected))
    (invariantSubsetPermutation (equivariantPartitionBlockPermutation partition) blockSelection)
    (restricted_partition_block_labels_commutes partition selected saturated)
  have transported := cardinality_bijection ⟨source⟩ ⟨target⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  have selectedCount := invariant_subset_orbit_count (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition) blockSelection
  exact selectedCount.symm.trans (transported.symm.trans (cardinality_from_listing ⟨source⟩ source))

end ReducibleFlow.Formal

