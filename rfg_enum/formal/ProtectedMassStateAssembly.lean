module
public import ProtectedPositiveMassRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

structure TwoHeaderKernelState where
  first : Nat
  second : Nat
  ordinary : List Nat
  deriving DecidableEq

def canonicalTwoHeaderKernelState (a b : Nat) (weights : List Nat) : TwoHeaderKernelState :=
  if a ≤ b then ⟨a, b, sortedMassList weights⟩ else ⟨b, a, sortedMassList weights⟩

noncomputable def twoHeaderKernelStateValue (state : TwoHeaderKernelState) : Nat :=
  listTwoHeaderMass state.first state.second state.ordinary

theorem canonical_two_header_kernel_state_value (a b : Nat) (weights : List Nat) :
    twoHeaderKernelStateValue (canonicalTwoHeaderKernelState a b weights) = canonicalTwoHeaderMass a b weights := by
  unfold twoHeaderKernelStateValue canonicalTwoHeaderKernelState canonicalTwoHeaderMass
  by_cases ordered : a ≤ b <;> simp only [ordered, if_true, if_false]

theorem canonical_two_header_kernel_state_size (a b : Nat) (weights : List Nat) :
    (canonicalTwoHeaderKernelState a b weights).ordinary.length = weights.length := by
  unfold canonicalTwoHeaderKernelState
  by_cases ordered : a ≤ b <;> simp only [ordered, if_true, if_false, sorted_mass_list_length]

theorem canonical_two_header_kernel_state_total (a b : Nat) (weights : List Nat) :
    (canonicalTwoHeaderKernelState a b weights).first + (canonicalTwoHeaderKernelState a b weights).second +
      (canonicalTwoHeaderKernelState a b weights).ordinary.sum = a + b + weights.sum := by
  unfold canonicalTwoHeaderKernelState
  by_cases ordered : a ≤ b
  · simp only [ordered, if_true, sorted_mass_list_total]
  · simp only [ordered, if_false, sorted_mass_list_total]
    rw [Nat.add_comm b a]

abbrev ProtectedKernelChoices (vertices : FiniteListing V) (mass : V → Nat) (a b : V) :=
  Σ partition : ProperProtectedMassPartition vertices a b,
    PositivePartitionMassVector vertices partition.val mass

noncomputable def protectedKernelChoicesListing (vertices : FiniteListing V) (mass : V → Nat) (a b : V) :
    FiniteListing (ProtectedKernelChoices vertices mass a b) :=
  sigmaListing (properProtectedMassPartitionListing vertices a b)
    (fun partition => positivePartitionMassVectorListing vertices partition.val mass)

noncomputable def protectedChoiceState (vertices : FiniteListing V) (mass : V → Nat) (a b : V)
    (choices : ProtectedKernelChoices vertices mass a b) : TwoHeaderKernelState :=
  canonicalTwoHeaderKernelState (choices.snd.val (Quotient.mk choices.fst.val a)).val
    (choices.snd.val (Quotient.mk choices.fst.val b)).val
    ((ordinaryTwoMarkListing (quotientListing vertices choices.fst.val)
      (Quotient.mk choices.fst.val a) (Quotient.mk choices.fst.val b)).elements.map
        (fun block => (choices.snd.val block.val).val))

noncomputable def protectedChoiceCoefficient (vertices : FiniteListing V) (mass : V → Nat) (a b : V)
    (choices : ProtectedKernelChoices vertices mass a b) : Int :=
  AlternatingSign (vertices.elements.length - (quotientListing vertices choices.fst.val).elements.length + 1) *
    protectedPartitionKernelCoefficient vertices choices.fst.val mass a b choices.snd.val

abbrev ProtectedAssemblyState (vertices : FiniteListing V) (mass : V → Nat) (a b : V) :=
  {state : TwoHeaderKernelState // ∃ choices : ProtectedKernelChoices vertices mass a b,
    protectedChoiceState vertices mass a b choices = state}

noncomputable def protectedChoiceStateTag (vertices : FiniteListing V) (mass : V → Nat) (a b : V)
    (choices : ProtectedKernelChoices vertices mass a b) : ProtectedAssemblyState vertices mass a b :=
  ⟨protectedChoiceState vertices mass a b choices, choices, rfl⟩

noncomputable def protectedMassAssemblyStateListing (vertices : FiniteListing V) (mass : V → Nat) (a b : V) :
    FiniteListing (ProtectedAssemblyState vertices mass a b) :=
  listingFromCover ((protectedKernelChoicesListing vertices mass a b).elements.map
    (protectedChoiceStateTag vertices mass a b)) (by
      intro state
      obtain ⟨choices, same⟩ := state.property
      exact List.mem_map.mpr ⟨choices, (protectedKernelChoicesListing vertices mass a b).complete choices, Subtype.ext same⟩)

noncomputable def protectedMassAssemblyCoefficient (vertices : FiniteListing V) (mass : V → Nat) (a b : V)
    (state : TwoHeaderKernelState) : Int :=
  ((protectedKernelChoicesListing vertices mass a b).elements.map (fun choices =>
    if protectedChoiceState vertices mass a b choices = state then
      protectedChoiceCoefficient vertices mass a b choices else 0)).sum

/-- The assembly coefficient counts every actual unordered partition
and positive block-mass choice once, with its product-kernel weight. -/
theorem protected_mass_assembly_coefficient_blocks (vertices : FiniteListing V) (mass : V → Nat) (a b : V)
    (state : TwoHeaderKernelState) :
    protectedMassAssemblyCoefficient vertices mass a b state =
      ((properProtectedMassPartitionListing vertices a b).elements.map (fun partition =>
        AlternatingSign (vertices.elements.length - (quotientListing vertices partition.val).elements.length + 1) *
          ((positivePartitionMassVectorListing vertices partition.val mass).elements.map (fun vector =>
            if protectedChoiceState vertices mass a b ⟨partition, vector⟩ = state then
              protectedPartitionKernelCoefficient vertices partition.val mass a b vector.val else 0)).sum)).sum := by
  unfold protectedMassAssemblyCoefficient protectedKernelChoicesListing
  rw [weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  rw [← sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  unfold protectedChoiceCoefficient
  by_cases same : protectedChoiceState vertices mass a b ⟨partition, vector⟩ = state
  · simp only [if_pos same]
  · simp only [if_neg same, Int.mul_zero]

/-- The finite assembly coefficient is derived by grouping actual
partition kernels, rather than postulating a recurrence on mass states. -/
theorem two_header_mass_state_assembly_recurrence (vertices : FiniteListing V) (mass : V → Nat)
    (positive : ∀ v, 0 < mass v) (a b : V) (different : a ≠ b) :
    (twoHeaderGraphMass vertices (fun v => 2 ^ mass v - 1) a b : Int) =
      (twoRootTerminalMass vertices (fun v => 2 ^ mass v - 1) a b : Int) +
        ((protectedMassAssemblyStateListing vertices mass a b).elements.map (fun state =>
          protectedMassAssemblyCoefficient vertices mass a b state.val *
            (twoHeaderKernelStateValue state.val : Int))).sum := by
  rw [two_header_proper_positive_mass_recurrence vertices mass positive a b different]
  apply congrArg (fun n => (twoRootTerminalMass vertices (fun v => 2 ^ mass v - 1) a b : Int) + n)
  have expanded := weighted_sigma_sum_integer (properProtectedMassPartitionListing vertices a b)
    (fun partition => positivePartitionMassVectorListing vertices partition.val mass)
    (fun choices => protectedChoiceCoefficient vertices mass a b choices *
      (twoHeaderKernelStateValue (protectedChoiceState vertices mass a b choices) : Int))
  have first : ((properProtectedMassPartitionListing vertices a b).elements.map (fun partition =>
      AlternatingSign (vertices.elements.length - (quotientListing vertices partition.val).elements.length + 1) *
        ((positivePartitionMassVectorListing vertices partition.val mass).elements.map (fun vector =>
          protectedPartitionKernelCoefficient vertices partition.val mass a b vector.val *
            (canonicalTwoHeaderMass (vector.val (Quotient.mk partition.val a)).val
              (vector.val (Quotient.mk partition.val b)).val
              ((ordinaryTwoMarkListing (quotientListing vertices partition.val)
                (Quotient.mk partition.val a) (Quotient.mk partition.val b)).elements.map
                  (fun block => (vector.val block.val).val)) : Int))).sum)).sum =
      ((protectedKernelChoicesListing vertices mass a b).elements.map (fun choices =>
        protectedChoiceCoefficient vertices mass a b choices *
          (twoHeaderKernelStateValue (protectedChoiceState vertices mass a b choices) : Int))).sum := by
    refine Eq.trans ?_ expanded.symm
    apply congrArg List.sum
    apply List.map_congr_left
    intro partition _
    rw [← sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro vector _
    unfold protectedChoiceCoefficient protectedChoiceState
    rw [canonical_two_header_kernel_state_value, Int.mul_assoc]
  have grouped := weighted_tag_grouping_integer (protectedKernelChoicesListing vertices mass a b).elements
    (protectedMassAssemblyStateListing vertices mass a b) (protectedChoiceStateTag vertices mass a b)
    (protectedChoiceCoefficient vertices mass a b) (fun state => (twoHeaderKernelStateValue state.val : Int))
  refine first.trans (grouped.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro state _
  apply congrArg (fun n => n * (twoHeaderKernelStateValue state.val : Int))
  apply congrArg List.sum
  apply List.map_congr_left
  intro choices _
  have same : protectedChoiceStateTag vertices mass a b choices = state ↔
      protectedChoiceState vertices mass a b choices = state.val :=
    ⟨fun equal => congrArg Subtype.val equal, fun equal => Subtype.ext equal⟩
  by_cases equal : protectedChoiceStateTag vertices mass a b choices = state
  · rw [if_pos equal, if_pos (same.mp equal)]
  · rw [if_neg equal, if_neg (fun values => equal (same.mpr values))]

theorem protected_assembly_state_smaller (vertices : FiniteListing V) (mass : V → Nat) (a b : V)
    (state : ProtectedAssemblyState vertices mass a b) : 2 + state.val.ordinary.length < vertices.elements.length := by
  obtain ⟨choices, same⟩ := state.property
  rw [← same]
  unfold protectedChoiceState
  rw [canonical_two_header_kernel_state_size, List.length_map]
  exact protected_recursive_state_smaller vertices a b choices.fst

theorem protected_assembly_state_total_bound (vertices : FiniteListing V) (mass : V → Nat) (a b : V)
    (state : ProtectedAssemblyState vertices mass a b) :
    state.val.first + state.val.second + state.val.ordinary.sum ≤ (vertices.elements.map mass).sum := by
  obtain ⟨choices, same⟩ := state.property
  rw [← same]
  unfold protectedChoiceState
  rw [canonical_two_header_kernel_state_total]
  exact protected_recursive_state_total_bound vertices choices.fst.val mass a b choices.snd.val choices.fst.property.1

end ReducibleFlow.Formal

