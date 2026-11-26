module
public import EndpointWeightedProfilePairs
public import CiSourceConvolution

@[expose] public section

/-! Actual complete CI/GGF coefficients and native stored getters are the
class-weighted profile-selection models. No positive multiset/Euler premise. -/
namespace ReducibleFlow.Formal

noncomputable def endpointClassProfileSeries (value : NumericCycleProfile → Int) : GgfProfileSeries :=
  fun size part => (arithmeticCycleClassWeight (cyclePartitionNumericProfile size part) : Int) *
    value (cyclePartitionNumericProfile size part)

noncomputable def endpointGgfPairWeight (left right : NumericCycleProfile → Int)
    (first second : NumericCycleProfile) : Int :=
  left first * right second *
    (2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord first) (unrestrictedCycleProfileWord second) : Nat)

theorem endpoint_ci_entire_pair_column (left right : NumericCycleProfile → Int) (size : Nat) (key : List Nat) :
    ciProfileConvolution (endpointClassProfileSeries left) (endpointClassProfileSeries right) size key =
      endpointProfilePairColumn size key (fun first second => left first * right second) := by
  classical
  unfold endpointProfilePairColumn sccSourceSplitProfileListing
  rw [weighted_sigma_sum_integer]
  unfold ciProfileConvolution IntPrefixSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [weighted_product_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro second _
  apply congrArg List.sum
  apply List.map_congr_left
  intro first _
  dsimp only
  unfold endpointProfilePairWeight endpointClassProfileSeries
  split <;> simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem endpoint_ggf_entire_pair_column (left right : NumericCycleProfile → Int) (size : Nat) (key : List Nat) :
    ggfProfileConvolution (endpointClassProfileSeries left) (endpointClassProfileSeries right) size key =
      endpointProfilePairColumn size key (endpointGgfPairWeight left right) := by
  classical
  unfold endpointProfilePairColumn sccSourceSplitProfileListing
  rw [weighted_sigma_sum_integer]
  unfold ggfProfileConvolution IntPrefixSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [weighted_product_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro second _
  apply congrArg List.sum
  apply List.map_congr_left
  intro first _
  dsimp only
  unfold endpointProfilePairWeight endpointClassProfileSeries endpointGgfPairWeight
  split <;> simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem endpoint_ci_native_entire_pair_column (left right : NumericCycleProfile → Int)
    (leftBound rightBound size : Nat) (bounded : size < min leftBound rightBound) (key : List Nat) :
    ggfDictionaryLookup ((ciSourceMultiply (ggfProfileLevels (endpointClassProfileSeries left) leftBound)
      (ggfProfileLevels (endpointClassProfileSeries right) rightBound)).getD size []) key =
      endpointProfilePairColumn size key (fun first second => left first * right second) :=
  (ci_complete_profile_source_export _ _ leftBound rightBound size bounded key).trans
    (endpoint_ci_entire_pair_column left right size key)

theorem endpoint_ggf_native_entire_pair_column (left right : NumericCycleProfile → Int)
    (leftBound rightBound size : Nat) (bounded : size < min leftBound rightBound) (key : List Nat) :
    ggfDictionaryLookup ((ggfSourceMultiply (ggfProfileLevels (endpointClassProfileSeries left) leftBound)
      (ggfProfileLevels (endpointClassProfileSeries right) rightBound)).getD size []) key =
      endpointProfilePairColumn size key (endpointGgfPairWeight left right) :=
  (ggf_complete_profile_source_export _ _ leftBound rightBound size bounded key).trans
    (endpoint_ggf_entire_pair_column left right size key)

theorem endpoint_ci_whole_selection_model (left right : NumericCycleProfile → Int)
    (invariant : ∀ a b c d, a.multiplicity = c.multiplicity → b.multiplicity = d.multiplicity →
      left a * right b = left c * right d) {size : Nat} (output : CyclePartition size) :
    ciProfileConvolution (endpointClassProfileSeries left) (endpointClassProfileSeries right) size
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile size output)) =
      (arithmeticCycleClassWeight (cyclePartitionNumericProfile size output) : Int) *
        endpointProfileSelectionSum (cyclePartitionNumericProfile size output) (fun a b => left a * right b) :=
  (endpoint_ci_entire_pair_column left right size _).trans
    ((endpoint_profile_pair_supported_column output _ invariant).trans
      (endpoint_whole_selection_class_normalization _ _).symm)

theorem endpoint_ggf_whole_selection_model (left right : NumericCycleProfile → Int)
    (invariant : ∀ a b c d, a.multiplicity = c.multiplicity → b.multiplicity = d.multiplicity →
      endpointGgfPairWeight left right a b = endpointGgfPairWeight left right c d)
    {size : Nat} (output : CyclePartition size) :
    ggfProfileConvolution (endpointClassProfileSeries left) (endpointClassProfileSeries right) size
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile size output)) =
      (arithmeticCycleClassWeight (cyclePartitionNumericProfile size output) : Int) *
        endpointProfileSelectionSum (cyclePartitionNumericProfile size output) (endpointGgfPairWeight left right) :=
  (endpoint_ggf_entire_pair_column left right size _).trans
    ((endpoint_profile_pair_supported_column output _ invariant).trans
      (endpoint_whole_selection_class_normalization _ _).symm)

theorem endpoint_ci_native_unsupported_zero (left right : NumericCycleProfile → Int)
    (leftBound rightBound size : Nat) (bounded : size < min leftBound rightBound) (key : List Nat)
    (absent : ∀ output : CyclePartition size, unrestrictedCycleProfileWord (cyclePartitionNumericProfile size output) ≠ key) :
    ggfDictionaryLookup ((ciSourceMultiply (ggfProfileLevels (endpointClassProfileSeries left) leftBound)
      (ggfProfileLevels (endpointClassProfileSeries right) rightBound)).getD size []) key = 0 :=
  (endpoint_ci_native_entire_pair_column left right leftBound rightBound size bounded key).trans
    (endpoint_profile_pair_unsupported_zero size key absent _)

theorem endpoint_ggf_native_unsupported_zero (left right : NumericCycleProfile → Int)
    (leftBound rightBound size : Nat) (bounded : size < min leftBound rightBound) (key : List Nat)
    (absent : ∀ output : CyclePartition size, unrestrictedCycleProfileWord (cyclePartitionNumericProfile size output) ≠ key) :
    ggfDictionaryLookup ((ggfSourceMultiply (ggfProfileLevels (endpointClassProfileSeries left) leftBound)
      (ggfProfileLevels (endpointClassProfileSeries right) rightBound)).getD size []) key = 0 :=
  (endpoint_ggf_native_entire_pair_column left right leftBound rightBound size bounded key).trans
    (endpoint_profile_pair_unsupported_zero size key absent _)

theorem endpoint_ggf_pair_inventory_invariant (left right : NumericCycleProfile → Int)
    (leftInvariant : ∀ a b, a.multiplicity = b.multiplicity → left a = left b)
    (rightInvariant : ∀ a b, a.multiplicity = b.multiplicity → right a = right b)
    (a b c d : NumericCycleProfile) (first : a.multiplicity = c.multiplicity)
    (second : b.multiplicity = d.multiplicity) :
    endpointGgfPairWeight left right a b = endpointGgfPairWeight left right c d := by
  unfold endpointGgfPairWeight
  rw [leftInvariant a c first, rightInvariant b d second,
    ggf_profile_word_inventory_equal a c first, ggf_profile_word_inventory_equal b d second]

theorem endpoint_ci_native_whole_selection_model (left right : NumericCycleProfile → Int)
    (invariant : ∀ a b c d, a.multiplicity = c.multiplicity → b.multiplicity = d.multiplicity →
      left a * right b = left c * right d) (leftBound rightBound size : Nat)
    (bounded : size < min leftBound rightBound) (output : CyclePartition size) :
    ggfDictionaryLookup ((ciSourceMultiply (ggfProfileLevels (endpointClassProfileSeries left) leftBound)
      (ggfProfileLevels (endpointClassProfileSeries right) rightBound)).getD size [])
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile size output)) =
      (arithmeticCycleClassWeight (cyclePartitionNumericProfile size output) : Int) *
        endpointProfileSelectionSum (cyclePartitionNumericProfile size output) (fun a b => left a * right b) :=
  (ci_complete_profile_source_export _ _ leftBound rightBound size bounded _).trans
    (endpoint_ci_whole_selection_model left right invariant output)

theorem endpoint_ggf_native_whole_selection_model (left right : NumericCycleProfile → Int)
    (leftInvariant : ∀ a b, a.multiplicity = b.multiplicity → left a = left b)
    (rightInvariant : ∀ a b, a.multiplicity = b.multiplicity → right a = right b)
    (leftBound rightBound size : Nat) (bounded : size < min leftBound rightBound) (output : CyclePartition size) :
    ggfDictionaryLookup ((ggfSourceMultiply (ggfProfileLevels (endpointClassProfileSeries left) leftBound)
      (ggfProfileLevels (endpointClassProfileSeries right) rightBound)).getD size [])
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile size output)) =
      (arithmeticCycleClassWeight (cyclePartitionNumericProfile size output) : Int) *
        endpointProfileSelectionSum (cyclePartitionNumericProfile size output) (endpointGgfPairWeight left right) :=
  (ggf_complete_profile_source_export _ _ leftBound rightBound size bounded _).trans
    (endpoint_ggf_whole_selection_model left right
      (endpoint_ggf_pair_inventory_invariant left right leftInvariant rightInvariant) output)

end ReducibleFlow.Formal

