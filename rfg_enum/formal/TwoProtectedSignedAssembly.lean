module
public import ExecutableTwoProtectedAssemblies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def inverseTwoProtectedAssemblyValue (n a b : Nat) (ordinary : List Nat) : Int :=
  if 2 + ordinary.length = n then 0 else
    AlternatingSign (n - (2 + ordinary.length) + 1) * (listTwoHeaderMass a b ordinary : Int)

theorem protected_partition_vector_list_state (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) (vector : PartitionMassVector vertices partition mass)
    (different : Quotient.mk partition a ≠ Quotient.mk partition b) :
    protectedPartitionVectorMass vertices partition mass a b vector =
      listTwoHeaderMass (vector (Quotient.mk partition a)).val (vector (Quotient.mk partition b)).val
        (twoProtectedOrdinaryMassState vertices partition a b (fun block => (vector block).val)) :=
  arbitrary_two_header_sorted_state (quotientListing vertices partition) (fun block => (vector block).val)
    (Quotient.mk partition a) (Quotient.mk partition b) different

theorem protected_inverse_assembly_value_term (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (a b : V) (vector : PartitionMassVector vertices partition mass)
    (different : Quotient.mk partition a ≠ Quotient.mk partition b) :
    protectedPartitionKernelCoefficient vertices partition mass a b vector *
      inverseTwoProtectedAssemblyValue vertices.elements.length (vector (Quotient.mk partition a)).val
        (vector (Quotient.mk partition b)).val
        (twoProtectedOrdinaryMassState vertices partition a b (fun block => (vector block).val)) =
      partitionSieveSign vertices partition * protectedPartitionKernelCoefficient vertices partition mass a b vector *
        (protectedPartitionVectorMass vertices partition mass a b vector : Int) := by
  have length : 2 + (twoProtectedOrdinaryMassState vertices partition a b (fun block => (vector block).val)).length =
      (quotientListing vertices partition).elements.length := by
    unfold twoProtectedOrdinaryMassState
    rw [sorted_mass_list_length, List.length_map]
    exact (two_header_marked_size (quotientListing vertices partition) _ _ different).symm
  have state := protected_partition_vector_list_state vertices partition mass a b vector different
  unfold inverseTwoProtectedAssemblyValue partitionSieveSign
  rw [length, ← state]
  by_cases same : (quotientListing vertices partition).elements.length = vertices.elements.length
  · rw [if_pos same, if_pos same, Int.mul_zero, Int.zero_mul, Int.zero_mul]
  · rw [if_neg same, if_neg same, ← Int.mul_assoc,
      Int.mul_comm (protectedPartitionKernelCoefficient vertices partition mass a b vector)]

theorem two_header_separated_partition_mass_recurrence (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (different : a ≠ b) :
    (twoHeaderGraphMass vertices (fun v => 2 ^ mass v - 1) a b : Int) =
      (twoRootTerminalMass vertices (fun v => 2 ^ mass v - 1) a b : Int) +
        ((separatedPartitionListing vertices a b).elements.map (fun partition =>
          partitionSieveSign vertices partition.val *
            ((partitionMassVectorListing vertices partition.val mass).elements.map (fun vector =>
              protectedPartitionKernelCoefficient vertices partition.val mass a b vector *
                (protectedPartitionVectorMass vertices partition.val mass a b vector : Int))).sum)).sum := by
  rw [two_header_canonical_inverse_mass_recurrence vertices mass a b different]
  apply congrArg (fun term => (twoRootTerminalMass vertices (fun v => 2 ^ mass v - 1) a b : Int) + term)
  let weight : Setoid V → Int := fun partition =>
    partitionSieveSign vertices partition *
      ((partitionMassVectorListing vertices partition mass).elements.map (fun vector =>
        protectedPartitionKernelCoefficient vertices partition mass a b vector *
          (protectedPartitionVectorMass vertices partition mass a b vector : Int))).sum
  have filtered : ((unrootedPartitionListing vertices).elements.map weight).sum =
      ((unrootedPartitionListing vertices).elements.map (fun partition =>
        if Quotient.mk partition a ≠ Quotient.mk partition b then weight partition else 0)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro partition _
    by_cases separate : Quotient.mk partition a ≠ Quotient.mk partition b
    · rw [if_pos separate]
    · rw [if_neg separate]
      unfold weight
      have zero : ((partitionMassVectorListing vertices partition mass).elements.map (fun vector =>
          protectedPartitionKernelCoefficient vertices partition mass a b vector *
            (protectedPartitionVectorMass vertices partition mass a b vector : Int))).sum = 0 := by
        have equal : Quotient.mk partition a = Quotient.mk partition b := Classical.not_not.mp separate
        have terms : (partitionMassVectorListing vertices partition mass).elements.map (fun vector =>
            protectedPartitionKernelCoefficient vertices partition mass a b vector *
              (protectedPartitionVectorMass vertices partition mass a b vector : Int)) =
            (partitionMassVectorListing vertices partition mass).elements.map (fun _ => (0 : Int)) := by
          apply List.map_congr_left
          intro vector _
          rw [protected_partition_merged_coefficient_zero vertices partition mass a b different equal vector,
            Int.zero_mul]
        rw [terms]
        exact sum_map_zero_integer _
      rw [zero, Int.mul_zero]
  exact filtered.trans (weighted_subtype_sum_integer (unrootedPartitionListing vertices)
    (fun partition => Quotient.mk partition a ≠ Quotient.mk partition b) weight).symm

theorem two_header_signed_assembly_recurrence (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (different : a ≠ b) :
    (twoHeaderGraphMass vertices (fun v => 2 ^ mass v - 1) a b : Int) =
      (twoRootTerminalMass vertices (fun v => 2 ^ mass v - 1) a b : Int) +
        twoProtectedMassAssemblySum vertices mass a b (inverseTwoProtectedAssemblyValue vertices.elements.length) := by
  rw [two_header_separated_partition_mass_recurrence vertices mass a b different]
  apply congrArg (fun term => (twoRootTerminalMass vertices (fun v => 2 ^ mass v - 1) a b : Int) + term)
  unfold twoProtectedMassAssemblySum
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  rw [← sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro vector _
  rw [← Int.mul_assoc]
  exact (protected_inverse_assembly_value_term vertices partition.val mass a b vector partition.property).symm

noncomputable def listTwoRootTerminalMass (a b : Nat) (weights : List Nat) : Nat :=
  twoRootTerminalMass (twoMarkVertices (finListing weights.length))
    (fun v => 2 ^ twoMarkMass a b (fun i => weights[i.val]'i.isLt) v - 1) none (some none)

/-- The numerical assembly table is now connected to the original two-header graph mass.
Only the terminal term and smaller-state values remain mathematical in this identity. -/
theorem two_header_compact_signed_assembly_recurrence (a b : Nat) (weights : List Nat) :
    (listTwoHeaderMass a b weights : Int) = (listTwoRootTerminalMass a b weights : Int) +
      ((compactTwoProtectedMassAssemblies a b weights).map (fun term =>
        term.snd * inverseTwoProtectedAssemblyValue (2 + weights.length)
          term.fst.fst term.fst.snd.fst term.fst.snd.snd)).sum := by
  rw [executable_two_protected_mass_assemblies_exact]
  have recurrence := two_header_signed_assembly_recurrence (twoMarkVertices (finListing weights.length))
    (twoMarkMass a b (fun i => weights[i.val]'i.isLt)) none (some none) (by intro same; cases same)
  have size : (twoMarkVertices (finListing weights.length)).elements.length = 2 + weights.length := by
    simp only [twoMarkVertices, protectedBlockVertices, List.length_cons, List.length_map, fin_listing_length]
    omega
  rw [size] at recurrence
  exact recurrence

end ReducibleFlow.Formal

