module
public import CyclicAtlasCentralizerCoordinates
public import MarkedPermutationClassWeights
public import FinitePermutationWords

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ReducibleFlow.Formal

abbrev NumericCycleLengthPermutations (profile : NumericCycleProfile) :=
  {indices : LabelIso (NumericCycleProfileIndex profile) (NumericCycleProfileIndex profile) //
    ∀ i, numericCycleProfileIndexLength profile (indices.forward i) = numericCycleProfileIndexLength profile i}

abbrev NumericCycleFiberPermutations (profile : NumericCycleProfile) :=
  ∀ length : Fin (profile.bound + 1), LabelIso (Fin (profile.multiplicity length.val)) (Fin (profile.multiplicity length.val))

def numericCycleFiberPermutation (profile : NumericCycleProfile)
    (indices : NumericCycleLengthPermutations profile) (length : Fin (profile.bound + 1)) :
    LabelIso (Fin (profile.multiplicity length.val)) (Fin (profile.multiplicity length.val)) :=
  (numericCycleProfileLengthFiberLabels profile length.val (Nat.le_of_lt_succ length.isLt)).symm.trans
    ((tagFiberRelabelLabels (numericCycleProfileIndexLength profile) (numericCycleProfileIndexLength profile)
      indices.val indices.property length.val).trans
      (numericCycleProfileLengthFiberLabels profile length.val (Nat.le_of_lt_succ length.isLt)))

def numericCycleFiberPermutationAssemble (profile : NumericCycleProfile)
    (fibers : NumericCycleFiberPermutations profile) : NumericCycleLengthPermutations profile :=
  ⟨fiberwiseLabelIso fibers, fun _ => rfl⟩

theorem numeric_cycle_fiber_permutation_assemble (profile : NumericCycleProfile)
    (indices : NumericCycleLengthPermutations profile) :
    numericCycleFiberPermutationAssemble profile (numericCycleFiberPermutation profile indices) = indices := by
  apply Subtype.ext
  apply label_iso_ext
  rintro ⟨length, digit⟩
  apply cyclic_atlas_vertex_ext
  · exact (Fin.ext (indices.property ⟨length, digit⟩)).symm
  · rfl

theorem numeric_cycle_fiber_permutation_split (profile : NumericCycleProfile)
    (fibers : NumericCycleFiberPermutations profile) :
    numericCycleFiberPermutation profile (numericCycleFiberPermutationAssemble profile fibers) = fibers := by
  funext length
  apply label_iso_ext
  intro digit
  apply Fin.ext
  rfl

def numericCycleLengthPermutationLabels (profile : NumericCycleProfile) :
    LabelIso (NumericCycleLengthPermutations profile) (NumericCycleFiberPermutations profile) where
  forward := numericCycleFiberPermutation profile
  backward := numericCycleFiberPermutationAssemble profile
  left_inverse := numeric_cycle_fiber_permutation_assemble profile
  right_inverse := numeric_cycle_fiber_permutation_split profile

noncomputable def numericCycleLengthPermutationListing (profile : NumericCycleProfile) :
    FiniteListing (NumericCycleLengthPermutations profile) :=
  subtypeListing (labelIsoListing (numericCycleProfileIndexListing profile)) _

noncomputable def numericCycleFiberPermutationListing (profile : NumericCycleProfile) :
    FiniteListing (NumericCycleFiberPermutations profile) :=
  generalPiListing (finListing (profile.bound + 1))
    (fun length => labelIsoListing (finListing (profile.multiplicity length.val)))

theorem numeric_cycle_length_permutation_count (profile : NumericCycleProfile) :
    (numericCycleLengthPermutationListing profile).elements.length =
      ((finListing (profile.bound + 1)).elements.map
        (fun length => Factorial (profile.multiplicity length.val))).prod := by
  let labels := numericCycleLengthPermutationLabels profile
  have transported := bijection_listing_length (numericCycleLengthPermutationListing profile)
    (numericCycleFiberPermutationListing profile) labels.forward labels.backward labels.left_inverse labels.right_inverse
  have counted := cardinality_pi_general (finListing (profile.bound + 1))
    (fun length => ⟨labelIsoListing (finListing (profile.multiplicity length.val))⟩)
    ⟨numericCycleFiberPermutationListing profile⟩
  rw [cardinality_from_listing] at counted
  refine transported.trans (counted.trans ?_)
  apply congrArg List.prod
  apply List.map_congr_left
  intro length _
  rw [cardinality_from_listing, label_iso_listing_factorial, fin_listing_length]

theorem list_sigma_natural_product {A : Type} {B : A → Type}
    (domain : List A) (fibers : ∀ a, List (B a)) (weight : Sigma B → Nat) :
    ((listSigma domain fibers).map weight).prod =
      (domain.map (fun a => ((fibers a).map (fun b => weight ⟨a, b⟩)).prod)).prod := by
  induction domain with
  | nil => rfl
  | cons a tail ih =>
    simp only [listSigma, List.flatMap_cons, List.map_append, List.map_map,
      List.prod_append, List.map_cons, List.prod_cons] at *
    exact congrArg (fun value => ((fibers a).map (fun b => weight ⟨a, b⟩)).prod * value) ih

noncomputable def numericCyclePhaseListing (profile : NumericCycleProfile) :
    FiniteListing (∀ i : NumericCycleProfileIndex profile, Fin (numericCycleProfileIndexLength profile i)) :=
  generalPiListing (numericCycleProfileIndexListing profile)
    (fun i => finListing (numericCycleProfileIndexLength profile i))

theorem numeric_cycle_phase_count (profile : NumericCycleProfile) :
    (numericCyclePhaseListing profile).elements.length =
      ((finListing (profile.bound + 1)).elements.map
        (fun length => length.val ^ profile.multiplicity length.val)).prod := by
  have counted := cardinality_pi_general (numericCycleProfileIndexListing profile)
    (fun i => ⟨finListing (numericCycleProfileIndexLength profile i)⟩) ⟨numericCyclePhaseListing profile⟩
  rw [cardinality_from_listing] at counted
  have fibers : ((numericCycleProfileIndexListing profile).elements.map
      (fun i => finiteCardinality ⟨finListing (numericCycleProfileIndexLength profile i)⟩)).prod =
      ((numericCycleProfileIndexListing profile).elements.map (numericCycleProfileIndexLength profile)).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro i _
    rw [cardinality_from_listing, fin_listing_length]
  refine counted.trans (fibers.trans ?_)
  change ((listSigma (finListing (profile.bound + 1)).elements
    (fun length => (finListing (profile.multiplicity length.val)).elements)).map
      (numericCycleProfileIndexLength profile)).prod = _
  rw [list_sigma_natural_product]
  apply congrArg List.prod
  apply List.map_congr_left
  intro length _
  change ((finListing (profile.multiplicity length.val)).elements.map (fun _ => length.val)).prod = _
  rw [list_product_constant_nat, fin_listing_length]

def numericCycleCentralizerFactor (profile : NumericCycleProfile) : Nat :=
  ((List.finRange (profile.bound + 1)).map
    (fun length => Factorial (profile.multiplicity length.val))).prod *
  ((List.finRange (profile.bound + 1)).map
    (fun length => length.val ^ profile.multiplicity length.val)).prod

noncomputable def numericCycleCentralizerCodeListing (profile : NumericCycleProfile) :
    FiniteListing (CyclicAtlasCentralizerCode (numericCycleProfileIndexLength profile)) :=
  productListing (numericCycleLengthPermutationListing profile) (numericCyclePhaseListing profile)

noncomputable def numericCycleCentralizerListing (profile : NumericCycleProfile) :
    FiniteListing (CyclicAtlasCentralizer (numericCycleProfileIndexLength profile)
      (numeric_cycle_profile_index_positive profile)) :=
  listingViaLabels
    (cyclicAtlasCentralizerLabels (numericCycleProfileIndexLength profile)
      (numeric_cycle_profile_index_positive profile)) (numericCycleCentralizerCodeListing profile)

theorem numeric_cycle_centralizer_count (profile : NumericCycleProfile) :
    (numericCycleCentralizerListing profile).elements.length = numericCycleCentralizerFactor profile := by
  let labels := cyclicAtlasCentralizerLabels (numericCycleProfileIndexLength profile)
    (numeric_cycle_profile_index_positive profile)
  have transported := bijection_listing_length (numericCycleCentralizerListing profile)
    (numericCycleCentralizerCodeListing profile) labels.forward labels.backward labels.left_inverse labels.right_inverse
  have product := listProduct_length (numericCycleLengthPermutationListing profile).elements
    (numericCyclePhaseListing profile).elements
  change (numericCycleCentralizerCodeListing profile).elements.length = _ at product
  rw [numeric_cycle_length_permutation_count, numeric_cycle_phase_count] at product
  exact transported.trans product

end ReducibleFlow.Formal

