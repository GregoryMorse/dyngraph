module
public import ProtectedMassStateAssembly
public import AnchorKernelAssembly

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def protectedMarkedBlockKernel (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (root : V) (t : Nat) : Int :=
  protectedBlockMassKernel
    (subtypeListing (partitionBlockListing vertices partition (Quotient.mk partition root))
      (fun v => v ≠ ⟨root, rfl⟩)) (fun v => mass v.val.val) (mass root) t

/-- The coefficient really has exactly the two displayed protected
kernels and the product of all ordinary kernels, without root-choice
factors attached to either protected mark. -/
theorem protected_partition_kernel_explicit (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) (vector : PartitionMassVector vertices partition mass)
    (different : Quotient.mk partition a ≠ Quotient.mk partition b) :
    protectedPartitionKernelCoefficient vertices partition mass a b vector =
      protectedMarkedBlockKernel vertices partition mass a (vector (Quotient.mk partition a)).val *
        protectedMarkedBlockKernel vertices partition mass b (vector (Quotient.mk partition b)).val *
          ((ordinaryTwoMarkListing (quotientListing vertices partition)
            (Quotient.mk partition a) (Quotient.mk partition b)).elements.map (fun block =>
              blockMassKernel (partitionBlockListing vertices partition block.val) (fun v => mass v.val)
                (vector block.val).val)).prod := by
  let labels := twoMarkLabels (Quotient.mk partition a) (Quotient.mk partition b) different
  let weight : Quotient partition → Int := fun block =>
    protectedLocalBlockKernel vertices partition mass a b block (vector block).val
  have transported := weighted_product_relabel_integer (quotientListing vertices partition)
    (twoMarkVertices (ordinaryTwoMarkListing (quotientListing vertices partition)
      (Quotient.mk partition a) (Quotient.mk partition b))) labels weight
    (fun coord => weight (twoMarkBackward (Quotient.mk partition a) (Quotient.mk partition b) coord))
    (fun block => congrArg weight (labels.left_inverse block).symm)
  change protectedPartitionKernelCoefficient vertices partition mass a b vector = _ at transported
  simp only [twoMarkVertices, protectedBlockVertices, List.map_cons, List.map_map,
    List.prod_cons, Function.comp_def, twoMarkBackward] at transported
  refine transported.trans ?_
  unfold weight
  rw [protected_local_first_kernel vertices partition mass a b _ different,
    protected_local_second_kernel vertices partition mass a b _ different, ← Int.mul_assoc]
  apply congrArg (fun n => protectedMarkedBlockKernel vertices partition mass a (vector (Quotient.mk partition a)).val *
    protectedMarkedBlockKernel vertices partition mass b (vector (Quotient.mk partition b)).val * n)
  apply congrArg List.prod
  apply List.map_congr_left
  intro block _
  exact protected_local_ordinary_kernel vertices partition mass a b block.val _ block.property.1 block.property.2

theorem protected_choice_sign_state (vertices : FiniteListing V) (mass : V → Nat) (a b : V)
    (choices : ProtectedKernelChoices vertices mass a b) :
    AlternatingSign (vertices.elements.length - (quotientListing vertices choices.fst.val).elements.length + 1) =
      AlternatingSign (vertices.elements.length - (2 + (protectedChoiceState vertices mass a b choices).ordinary.length) + 1) := by
  unfold protectedChoiceState
  rw [canonical_two_header_kernel_state_size, List.length_map]
  exact congrArg (fun size => AlternatingSign (vertices.elements.length - size + 1))
    (two_header_marked_size (quotientListing vertices choices.fst.val)
      (Quotient.mk choices.fst.val a) (Quotient.mk choices.fst.val b) choices.fst.property.1)

noncomputable def protectedUnsignedMassAssembly (vertices : FiniteListing V) (mass : V → Nat) (a b : V)
    (state : TwoHeaderKernelState) : Int :=
  ((protectedKernelChoicesListing vertices mass a b).elements.map (fun choices =>
    if protectedChoiceState vertices mass a b choices = state then
      protectedPartitionKernelCoefficient vertices choices.fst.val mass a b choices.snd.val else 0)).sum

theorem protected_unsigned_mass_assembly_blocks (vertices : FiniteListing V) (mass : V → Nat) (a b : V)
    (state : TwoHeaderKernelState) :
    protectedUnsignedMassAssembly vertices mass a b state =
      ((properProtectedMassPartitionListing vertices a b).elements.map (fun partition =>
        ((positivePartitionMassVectorListing vertices partition.val mass).elements.map (fun vector =>
          if protectedChoiceState vertices mass a b ⟨partition, vector⟩ = state then
            protectedPartitionKernelCoefficient vertices partition.val mass a b vector.val else 0)).sum)).sum :=
  weighted_sigma_sum_integer (properProtectedMassPartitionListing vertices a b)
    (fun partition => positivePartitionMassVectorListing vertices partition.val mass) _

/-- Inclusion-exclusion depends only on the target state's vertex
count, so it is factored outside the sign-free assembly coefficient A. -/
theorem protected_mass_assembly_sign_factor (vertices : FiniteListing V) (mass : V → Nat) (a b : V)
    (state : TwoHeaderKernelState) :
    protectedMassAssemblyCoefficient vertices mass a b state =
      AlternatingSign (vertices.elements.length - (2 + state.ordinary.length) + 1) *
        protectedUnsignedMassAssembly vertices mass a b state := by
  unfold protectedMassAssemblyCoefficient protectedUnsignedMassAssembly
  rw [← sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro choices _
  by_cases same : protectedChoiceState vertices mass a b choices = state
  · simp only [if_pos same]
    unfold protectedChoiceCoefficient
    rw [protected_choice_sign_state vertices mass a b choices, same]
  · simp only [if_neg same, Int.mul_zero]

/-- The manuscript's sign-free A coefficient and outer n-m sign are
obtained from the actual graph-family assembly, with m=2+|U'|. -/
theorem two_header_unsigned_state_assembly_recurrence (vertices : FiniteListing V) (mass : V → Nat)
    (positive : ∀ v, 0 < mass v) (a b : V) (different : a ≠ b) :
    (twoHeaderGraphMass vertices (fun v => 2 ^ mass v - 1) a b : Int) =
      (twoRootTerminalMass vertices (fun v => 2 ^ mass v - 1) a b : Int) +
        ((protectedMassAssemblyStateListing vertices mass a b).elements.map (fun state =>
          AlternatingSign (vertices.elements.length - (2 + state.val.ordinary.length) + 1) *
            protectedUnsignedMassAssembly vertices mass a b state.val *
              (twoHeaderKernelStateValue state.val : Int))).sum := by
  rw [two_header_mass_state_assembly_recurrence vertices mass positive a b different]
  apply congrArg (fun n => (twoRootTerminalMass vertices (fun v => 2 ^ mass v - 1) a b : Int) + n)
  apply congrArg List.sum
  apply List.map_congr_left
  intro state _
  rw [protected_mass_assembly_sign_factor]

end ReducibleFlow.Formal

