module
public import ArithmeticPermutationClassWeights
public import StrongSingleOrbitNumeric
public import GraphMassWeights

@[expose] public section

/-! Exact centralizer dilation from actual length-preserving cycle
permutations and independent rotation phases. -/
namespace ReducibleFlow.Formal

universe u
variable {I : Type u}

noncomputable def cycleLengthPermutationListing (cycles : FiniteListing I) (sizes : I → Nat) :
    FiniteListing {indices : LabelIso I I // ∀ i, sizes (indices.forward i) = sizes i} :=
  subtypeListing (labelIsoListing cycles) _

noncomputable def cycleRotationListing (cycles : FiniteListing I) (sizes : I → Nat) :
    FiniteListing (∀ i, Fin (sizes i)) := generalPiListing cycles (fun i => finListing (sizes i))

noncomputable def cycleCentralizerFactor (cycles : FiniteListing I) (sizes : I → Nat) : Nat :=
  finiteCardinality ⟨cycleLengthPermutationListing cycles sizes⟩ * (cycles.elements.map sizes).prod

theorem actual_cyclic_centralizer_factor (cycles : FiniteListing I) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) :
    (permutationCentralizerListing (cyclicAtlasVertexListing cycles sizes) (cyclicAtlasPermutation sizes positive)).elements.length =
      cycleCentralizerFactor cycles sizes := by
  let codes := productListing (cycleLengthPermutationListing cycles sizes) (cycleRotationListing cycles sizes)
  let labels := cyclicAtlasCentralizerLabels sizes positive
  have counted := (bijection_listing_length
    (permutationCentralizerListing (cyclicAtlasVertexListing cycles sizes) (cyclicAtlasPermutation sizes positive))
    codes labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (listProduct_length (cycleLengthPermutationListing cycles sizes).elements (cycleRotationListing cycles sizes).elements)
  have phases := cardinality_pi_general cycles (fun i => ⟨finListing (sizes i)⟩) ⟨cycleRotationListing cycles sizes⟩
  rw [cardinality_from_listing] at phases
  have phaseSizes : (cycles.elements.map (fun i => finiteCardinality ⟨finListing (sizes i)⟩)).prod =
      (cycles.elements.map sizes).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro i _
    rw [cardinality_from_listing, fin_listing_length]
  rw [phases, phaseSizes] at counted
  exact counted.trans (congrArg (· * (cycles.elements.map sizes).prod)
    (cardinality_from_listing ⟨cycleLengthPermutationListing cycles sizes⟩ _).symm)

def scaledCycleLengthPermutationLabels (sizes : I → Nat) (d : Nat) (positive : 0 < d) :
    LabelIso {indices : LabelIso I I // ∀ i, d * sizes (indices.forward i) = d * sizes i}
      {indices : LabelIso I I // ∀ i, sizes (indices.forward i) = sizes i} where
  forward indices := ⟨indices.val, fun i => Nat.eq_of_mul_eq_mul_left positive (indices.property i)⟩
  backward indices := ⟨indices.val, fun i => congrArg (d * ·) (indices.property i)⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

theorem cycle_centralizer_factor_dilation (cycles : FiniteListing I) (sizes : I → Nat) (d : Nat) (positive : 0 < d) :
    cycleCentralizerFactor cycles (fun i => d * sizes i) = d ^ cycles.elements.length * cycleCentralizerFactor cycles sizes := by
  have permutations := cardinality_bijection ⟨cycleLengthPermutationListing cycles (fun i => d * sizes i)⟩
    ⟨cycleLengthPermutationListing cycles sizes⟩ (scaledCycleLengthPermutationLabels sizes d positive).forward
    (scaledCycleLengthPermutationLabels sizes d positive).backward
    (scaledCycleLengthPermutationLabels sizes d positive).left_inverse (scaledCycleLengthPermutationLabels sizes d positive).right_inverse
  unfold cycleCentralizerFactor
  rw [permutations, product_map_mul, list_product_constant_nat]
  exact Nat.mul_left_comm _ _ _

theorem actual_permutation_centralizer_numeric_factor {V : Type u} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    (permutationCentralizerListing vertices permutation).elements.length = numericCycleCentralizerFactor profile := by
  let target := numericCycleProfileVertexListing profile
  let canonical := numericCycleProfilePermutation profile
  have compatible := same.trans (numeric_cycle_profile_permutation_inventory profile).symm
  let labels := actualCycleInventoryConjugacy vertices target permutation canonical compatible
  exact (permutation_centralizer_relabel_count vertices target labels permutation canonical
    (actual_cycle_inventory_conjugacy_commutes vertices target permutation canonical compatible)).trans
    ((listing_length_independent (permutationCentralizerListing target canonical) (numericCycleCentralizerListing profile)).trans
      (numeric_cycle_centralizer_count profile))

theorem actual_cycle_atlas_centralizer_factor {V : Type u} (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (profile : NumericCycleProfile)
    (same : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    numericCycleCentralizerFactor profile = cycleCentralizerFactor cycles sizes :=
  (actual_permutation_centralizer_numeric_factor vertices permutation profile same).symm.trans
    ((permutation_centralizer_relabel_count vertices (cyclicAtlasVertexListing cycles sizes) atlas.labels permutation
      (cyclicAtlasPermutation sizes positive) atlas.commutes).trans (actual_cyclic_centralizer_factor cycles sizes positive))

theorem numeric_centralizer_factor_profile_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) : numericCycleCentralizerFactor first = numericCycleCentralizerFactor second :=
  (actual_permutation_centralizer_numeric_factor (numericCycleProfileVertexListing first)
    (numericCycleProfilePermutation first) first (numeric_cycle_profile_permutation_inventory first)).symm.trans
      (actual_permutation_centralizer_numeric_factor (numericCycleProfileVertexListing first)
        (numericCycleProfilePermutation first) second ((numeric_cycle_profile_permutation_inventory first).trans same))

end ReducibleFlow.Formal

