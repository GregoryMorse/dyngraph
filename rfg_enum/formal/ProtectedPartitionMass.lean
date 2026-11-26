module
public import MarkedRetainedAssignmentEvaluation
public import PartitionClosedFactors
public import TwoHeaderMassRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev ProtectedPartitionRoots (partition : Setoid V) (a b : V) :=
  {roots : UnrootedPartitionRoots partition // roots.val a = a ∧ roots.val b = b}

def protectedPartitionFirst (partition : Setoid V) {a b : V} (roots : ProtectedPartitionRoots partition a b) :
    ChosenPartitionRoot partition roots.val := ⟨a, fun different => different roots.property.1.symm⟩

def protectedPartitionSecond (partition : Setoid V) {a b : V} (roots : ProtectedPartitionRoots partition a b) :
    ChosenPartitionRoot partition roots.val := ⟨b, fun different => different roots.property.2.symm⟩

theorem protected_partition_marks_distinct (partition : Setoid V) {a b : V} (different : a ≠ b)
    (roots : ProtectedPartitionRoots partition a b) : Quotient.mk partition a ≠ Quotient.mk partition b := by
  intro same
  have rootsSame := roots.val.property.2 a b (Quotient.exact same)
  rw [roots.property.1, roots.property.2] at rootsSame
  exact different rootsSame

noncomputable def protectedPartitionQuotientMass (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) (a b : V) : Nat :=
  twoHeaderGraphMass (quotientListing vertices partition)
    (fun block => 2 ^ partitionRetainedMass vertices partition mass allowed block - 1)
    (Quotient.mk partition a) (Quotient.mk partition b)

/-- Choosing different names for ordinary block roots does not change
the actual two-mark quotient family. Both protected marks stay fixed. -/
theorem protected_assignment_quotient_mass (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) {a b : V} (roots : ProtectedPartitionRoots partition a b) :
    markedAssignmentQuotientMass vertices mass
      (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots.val⟩)).snd allowed
      (protectedPartitionFirst partition roots) (protectedPartitionSecond partition roots) =
      protectedPartitionQuotientMass vertices partition mass allowed a b := by
  apply two_header_mass_relabel
    (subtypeListing vertices (fun v => ¬ v ≠ roots.val.val v)) (quotientListing vertices partition)
    (chosenPartitionRootLabels partition roots.val) rfl rfl
  intro r
  exact congrArg (fun value => 2 ^ value - 1)
    (chosen_assignment_retained_mass vertices partition roots.val mass allowed r)

theorem protected_assignment_closed_mass (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) {a b : V} (roots : ProtectedPartitionRoots partition a b) :
    markedRetainedAssignmentClosedMassTerm vertices mass
      (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots.val⟩)).snd allowed
      (protectedPartitionFirst partition roots) (protectedPartitionSecond partition roots) =
      (((quotientListing vertices partition).elements.map (fun block =>
        partitionRootFactor vertices partition mass allowed block
          (rootsToBlockSystem partition roots.val block))).prod) *
        protectedPartitionQuotientMass vertices partition mass allowed a b := by
  exact (congrArg (fun value => value * markedAssignmentQuotientMass vertices mass
      (partitionMapAssignment (partitionChoicesRootedMap ⟨partition, roots.val⟩)).snd allowed
      (protectedPartitionFirst partition roots) (protectedPartitionSecond partition roots))
    (chosen_assignment_factor_product vertices partition roots.val mass allowed)).trans
    (congrArg (fun value => (((quotientListing vertices partition).elements.map (fun block =>
      partitionRootFactor vertices partition mass allowed block
        (rootsToBlockSystem partition roots.val block))).prod) * value)
      (protected_assignment_quotient_mass vertices partition mass allowed roots))

theorem protected_partition_quotient_canonical (vertices : FiniteListing V) (partition : Setoid V)
    (mass : V → Nat) (allowed : V → Prop) {a b : V} (different : a ≠ b)
    (roots : ProtectedPartitionRoots partition a b) :
    protectedPartitionQuotientMass vertices partition mass allowed a b =
      canonicalTwoHeaderMass
        (partitionRetainedMass vertices partition mass allowed (Quotient.mk partition a))
        (partitionRetainedMass vertices partition mass allowed (Quotient.mk partition b))
        ((ordinaryTwoMarkListing (quotientListing vertices partition)
          (Quotient.mk partition a) (Quotient.mk partition b)).elements.map
          (fun block => partitionRetainedMass vertices partition mass allowed block.val)) :=
  arbitrary_two_header_canonical_state (quotientListing vertices partition)
    (partitionRetainedMass vertices partition mass allowed) _ _ (protected_partition_marks_distinct partition different roots)

theorem protected_partition_two_mark_size (vertices : FiniteListing V) (partition : Setoid V)
    {a b : V} (different : a ≠ b) (roots : ProtectedPartitionRoots partition a b) :
    (quotientListing vertices partition).elements.length = 2 +
      (ordinaryTwoMarkListing (quotientListing vertices partition)
        (Quotient.mk partition a) (Quotient.mk partition b)).elements.length :=
  two_header_marked_size (quotientListing vertices partition) _ _ (protected_partition_marks_distinct partition different roots)

end ReducibleFlow.Formal

