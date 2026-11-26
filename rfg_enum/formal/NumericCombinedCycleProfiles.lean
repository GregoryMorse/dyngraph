module
public import NumericSignedConvolutionProfileInvariance

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def numericCycleProfileSum (first second : NumericCycleProfile) : NumericCycleProfile where
  bound := max first.bound second.bound
  multiplicity := fun length => first.multiplicity length + second.multiplicity length
  zero := by rw [first.zero, second.zero]
  outside := by
    intro length beyond
    have firstBeyond : first.bound < length := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) beyond
    have secondBeyond : second.bound < length := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) beyond
    rw [first.outside length firstBeyond, second.outside length secondBeyond]

theorem numeric_cycle_profile_sum_multiplicity (first second : NumericCycleProfile) (length : Nat) :
    (numericCycleProfileSum first second).multiplicity length =
      first.multiplicity length + second.multiplicity length := rfl

theorem numeric_marked_profile_combined_inventory (unmarked marked : NumericCycleProfile) :
    PermutationOrbitInventory (numericMarkedProfileVertexListing unmarked marked)
      (numericMarkedProfilePermutation unmarked marked) = (numericCycleProfileSum unmarked marked).multiplicity := by
  funext length
  have split := invariant_selection_cycle_inventory_split (numericMarkedProfileVertexListing unmarked marked)
    (numericMarkedProfilePermutation unmarked marked) (numericMarkedProfileMarks unmarked marked) length
  rw [numeric_marked_profile_marked_inventory, numeric_marked_profile_unmarked_inventory] at split
  exact split.trans (Nat.add_comm _ _)

theorem numeric_marked_pair_combined_numeric_profile (unmarked marked : NumericCycleProfile) :
    (actualPermutationNumericProfile (numericMarkedProfileVertexListing unmarked marked)
      (numericMarkedProfilePermutation unmarked marked)).multiplicity =
        (numericCycleProfileSum unmarked marked).multiplicity :=
  numeric_marked_profile_combined_inventory unmarked marked

theorem numeric_cycle_profile_sum_weight (first second : NumericCycleProfile) :
    numericCycleProfileWeight (numericCycleProfileSum first second) =
      numericCycleProfileWeight first + numericCycleProfileWeight second := by
  have weights := numeric_cycle_profile_weight_invariant (numericCycleProfileSum first second)
    (actualPermutationNumericProfile (numericMarkedProfileVertexListing first second)
      (numericMarkedProfilePermutation first second)) (numeric_marked_pair_combined_numeric_profile first second).symm
  exact weights.trans ((actual_permutation_numeric_profile_weight
    (numericMarkedProfileVertexListing first second) (numericMarkedProfilePermutation first second)).trans
      (numeric_marked_profile_vertex_weight first second))

end ReducibleFlow.Formal


