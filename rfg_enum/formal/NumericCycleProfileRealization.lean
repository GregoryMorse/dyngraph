module
public import EquivariantFixedHeaderCycleProfileFormula
public import CyclicAtlasLabelTransport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u

/-- A finite numeric cycle inventory. Zero-length cycles are excluded. -/
structure NumericCycleProfile where
  bound : Nat
  multiplicity : Nat → Nat
  zero : multiplicity 0 = 0
  outside : ∀ length, bound < length → multiplicity length = 0

abbrev NumericCycleProfileIndex (profile : NumericCycleProfile) :=
  Sigma (fun length : Fin (profile.bound + 1) => Fin (profile.multiplicity length.val))

def numericCycleProfileIndexLength (profile : NumericCycleProfile) : NumericCycleProfileIndex profile → Nat :=
  fun index => index.fst.val

theorem numeric_cycle_profile_index_positive (profile : NumericCycleProfile) (index : NumericCycleProfileIndex profile) :
    0 < numericCycleProfileIndexLength profile index := by
  have digitBound := index.snd.isLt
  by_cases zero : index.fst.val = 0
  · have none := (congrArg profile.multiplicity zero).trans profile.zero
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq digitBound none))
  · change 0 < index.fst.val
    omega

noncomputable def numericCycleProfileIndexListing (profile : NumericCycleProfile) :
    FiniteListing (NumericCycleProfileIndex profile) :=
  sigmaListing (finListing (profile.bound + 1)) (fun length => finListing (profile.multiplicity length.val))

abbrev NumericCycleProfileVertex (profile : NumericCycleProfile) :=
  CyclicAtlasVertex (numericCycleProfileIndexLength profile)

def numericCycleProfilePermutation (profile : NumericCycleProfile) :
    LabelIso (NumericCycleProfileVertex profile) (NumericCycleProfileVertex profile) :=
  cyclicAtlasPermutation (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)

noncomputable def numericCycleProfileVertexListing (profile : NumericCycleProfile) :
    FiniteListing (NumericCycleProfileVertex profile) :=
  cyclicAtlasVertexListing (numericCycleProfileIndexListing profile) (numericCycleProfileIndexLength profile)

def numericCycleProfileAtlas (profile : NumericCycleProfile) :
    PermutationCycleAtlas (numericCycleProfilePermutation profile) (numericCycleProfileIndexLength profile)
      (numeric_cycle_profile_index_positive profile) where
  labels := LabelIso.identity _
  commutes _ := rfl

def numericCycleProfileLengthFiberLabels (profile : NumericCycleProfile) (length : Nat) (within : length ≤ profile.bound) :
    LabelIso (TagFiber (numericCycleProfileIndexLength profile) length) (Fin (profile.multiplicity length)) where
  forward := fun value => ⟨value.val.snd.val, by
    have digitBound := value.val.snd.isLt
    have same : value.val.fst.val = length := value.property
    exact Nat.lt_of_lt_of_eq digitBound (congrArg profile.multiplicity same)⟩
  backward := fun digit => ⟨⟨⟨length, Nat.lt_succ_of_le within⟩, digit⟩, rfl⟩
  left_inverse := by
    rintro ⟨⟨⟨actual, actualBound⟩, ⟨digit, digitBound⟩⟩, same⟩
    change actual = length at same
    subst actual
    rfl
  right_inverse := fun _ => Fin.ext rfl

theorem numeric_cycle_profile_length_fiber (profile : NumericCycleProfile) (length : Nat) (within : length ≤ profile.bound) :
    (tagFiberListing (numericCycleProfileIndexListing profile) (numericCycleProfileIndexLength profile) length).elements.length =
      profile.multiplicity length := by
  let labels := numericCycleProfileLengthFiberLabels profile length within
  exact (bijection_listing_length
    (tagFiberListing (numericCycleProfileIndexListing profile) (numericCycleProfileIndexLength profile) length)
    (finListing (profile.multiplicity length)) labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (fin_listing_length (profile.multiplicity length))

theorem cycle_index_inventory_length_fiber {I : Type u} (cycles : FiniteListing I) (sizes : I → Nat) (length : Nat) :
    (tagFiberListing cycles sizes length).elements.length = CycleIndexLengthInventory cycles sizes length := by
  classical
  have indicator := sum_map_indicator_filter cycles.elements sizes length 1
  rw [Nat.mul_one] at indicator
  have filtered : (tagFiberListing cycles sizes length).elements.length =
      (cycles.elements.filter (fun i => decide (sizes i = length))).length := by
    change (subtypeListing cycles (fun i => sizes i = length)).elements.length = _
    rw [subtypeListing_length]
  exact filtered.trans indicator.symm

theorem numeric_cycle_profile_index_inventory (profile : NumericCycleProfile) :
    CycleIndexLengthInventory (numericCycleProfileIndexListing profile) (numericCycleProfileIndexLength profile) =
      profile.multiplicity := by
  funext length
  by_cases within : length ≤ profile.bound
  · rw [← cycle_index_inventory_length_fiber]
    exact numeric_cycle_profile_length_fiber profile length within
  · have above : profile.bound < length := by omega
    have noCycles : CycleIndexLengthInventory (numericCycleProfileIndexListing profile)
        (numericCycleProfileIndexLength profile) length = 0 := by
      unfold CycleIndexLengthInventory
      have entries : (numericCycleProfileIndexListing profile).elements.map
          (fun index => if numericCycleProfileIndexLength profile index = length then (1 : Nat) else 0) =
          (numericCycleProfileIndexListing profile).elements.map (fun _ => 0) := by
        apply List.map_congr_left
        intro index _
        apply if_neg
        intro same
        have bound := index.fst.isLt
        change index.fst.val = length at same
        omega
      exact (congrArg List.sum entries).trans (sum_map_zero_weights _)
    exact noCycles.trans (profile.outside length above).symm

/-- The canonical finite permutation has exactly the requested numeric profile. -/
theorem numeric_cycle_profile_permutation_inventory (profile : NumericCycleProfile) :
    PermutationOrbitInventory (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) =
      profile.multiplicity :=
  (permutation_orbit_inventory_atlas (numericCycleProfileVertexListing profile) (numericCycleProfileIndexListing profile)
    (numericCycleProfilePermutation profile) (numericCycleProfileIndexLength profile)
    (numeric_cycle_profile_index_positive profile) (numericCycleProfileAtlas profile)).trans
      (numeric_cycle_profile_index_inventory profile)

def numericCycleProfileWeight (profile : NumericCycleProfile) : Nat :=
  ((finListing (profile.bound + 1)).elements.map (fun length => length.val * profile.multiplicity length.val)).sum

theorem numeric_cycle_profile_vertex_weight (profile : NumericCycleProfile) :
    (numericCycleProfileVertexListing profile).elements.length = numericCycleProfileWeight profile := by
  change (cyclicAtlasVertexListing (numericCycleProfileIndexListing profile) (numericCycleProfileIndexLength profile)).elements.length = _
  rw [cyclic_atlas_vertex_listing_length]
  have split := weighted_sigma_sum (finListing (profile.bound + 1))
    (fun length => finListing (profile.multiplicity length.val)) (numericCycleProfileIndexLength profile)
  apply split.trans
  exact congrArg List.sum (List.map_congr_left (fun length _ => by
    change ((finListing (profile.multiplicity length.val)).elements.map (fun _ => length.val)).sum =
      length.val * profile.multiplicity length.val
    rw [sum_map_constant, fin_listing_length]
    exact Nat.mul_comm _ _))

end ReducibleFlow.Formal

