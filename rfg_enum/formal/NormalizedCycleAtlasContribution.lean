module
public import SingleBlockOrbitAnchorIndependence
public import SelectedCycleAtlas

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

theorem divisible_positive_cycle_normalization (size length : Nat) (positive : 0 < size) (divides : length + 1 ∣ size) :
    (length + 1) * (size / (length + 1) - 1 + 1) = size := by
  have product : (length + 1) * (size / (length + 1)) = size :=
    (Nat.mul_comm _ _).trans (Nat.div_mul_cancel divides)
  have nonzero : 0 < size / (length + 1) := by
    by_cases zero : size / (length + 1) = 0
    · rw [zero, Nat.mul_zero] at product
      omega
    · exact Nat.pos_of_ne_zero zero
  rw [show size / (length + 1) - 1 + 1 = size / (length + 1) by omega]
  exact product

noncomputable def nonemptyCycleEnumeration (cycles : FiniteListing I) (witness : I) :
    LabelIso I (Fin (cycles.elements.length - 1 + 1)) :=
  (listingLabelIso cycles).trans (finLabelIso (by have positive := finite_listing_positive cycles witness; omega))

noncomputable def normalizedCycleOffsets (cycles : FiniteListing I) (witness : I) (sizes : I → Nat) (length : Nat) :
    Fin (cycles.elements.length - 1 + 1) → Nat :=
  fun i => sizes ((nonemptyCycleEnumeration cycles witness).backward i) / (length + 1) - 1

theorem normalized_cycle_offsets_length (cycles : FiniteListing I) (witness : I) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (length : Nat) (divides : ∀ i, length + 1 ∣ sizes i) (i : I) :
    orbitCycleSizes length (normalizedCycleOffsets cycles witness sizes length)
      ((nonemptyCycleEnumeration cycles witness).forward i) = sizes i := by
  change (length + 1) * (sizes ((nonemptyCycleEnumeration cycles witness).backward
    ((nonemptyCycleEnumeration cycles witness).forward i)) / (length + 1) - 1 + 1) = sizes i
  rw [(nonemptyCycleEnumeration cycles witness).left_inverse]
  exact divisible_positive_cycle_normalization (sizes i) length (positive i) (divides i)

noncomputable def normalizedCycleAtlas (cycles : FiniteListing I) (witness : I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (length : Nat) (divides : ∀ i, length + 1 ∣ sizes i) :
    PermutationCycleAtlas permutation (orbitCycleSizes length (normalizedCycleOffsets cycles witness sizes length))
      (orbit_cycle_sizes_positive length (normalizedCycleOffsets cycles witness sizes length)) :=
  transportedCycleAtlas permutation sizes (orbitCycleSizes length (normalizedCycleOffsets cycles witness sizes length)) positive
    (orbit_cycle_sizes_positive length (normalizedCycleOffsets cycles witness sizes length)) atlas
    (nonemptyCycleEnumeration cycles witness) (normalized_cycle_offsets_length cycles witness sizes positive length divides)

/-- The single-orbit content formula for any finite occupied cycle
atlas. Divisibility is used to construct, rather than assume, the
normalized return chart; the anchor need not be an atlas origin. -/
theorem exact_single_orbit_number_general_cycle_formula (vertices : FiniteListing V) (cycles : FiniteListing I)
    (witness : I) (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (length : Nat)
    (divides : ∀ i, length + 1 ∣ sizes i) (anchor : V) :
    ExactSingleOrbitDecoratedNumber vertices permutation length anchor =
      (length + 1) ^ (cycles.elements.length - 1) *
        finiteCardinality ⟨pointedEquivariantRegionListing (returnCycleVertexListing (normalizedCycleOffsets cycles witness sizes length))
          (returnCyclePermutation (normalizedCycleOffsets cycles witness sizes length))⟩ :=
  exact_single_orbit_number_normalized_formula vertices permutation length (normalizedCycleOffsets cycles witness sizes length)
    (normalizedCycleAtlas cycles witness permutation sizes positive atlas length divides) anchor

theorem normalized_cycle_header_remainder_decreases (period returnWeight : Nat)
    (periodPositive : 0 < period) (returnPositive : 0 < returnWeight) : returnWeight - 1 < period * returnWeight := by
  have larger := Nat.mul_le_mul_right returnWeight (Nat.succ_le_of_lt periodPositive)
  simp only [Nat.one_mul] at larger
  omega

end ReducibleFlow.Formal

