module
public import RebalancedCompanionPackages

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem rooted_identities : IdentitySpecification := by
  exact rooted_enumeration_package.identities

theorem rooted_labeled_counts : RootedLabeledSpecification := by
  exact rooted_enumeration_package.labeled.1

theorem rooted_exit_counts : ∃ T F, RootedSinkSpecification programmedReach T ∧ RootedExitSpecification programmedReach F := by
  exact rooted_enumeration_package.labeled.2

theorem rooted_unlabeled_counts : RootedInventorySpecification := by
  exact rooted_enumeration_package.equivariant

theorem rooted_normal_form : ∀ n (E : Fin n → Fin n → Prop), Loopless E → Strong E →
    ∃ N, Reach (PartitionStep E) (discretePartition (Fin n)) N ∧ PartitionNormal E N ∧
      (∀ T, Reach (PartitionStep E) (discretePartition (Fin n)) T →
        PartitionNormal E T → T=N) ∧ (PartitionOneCell N ↔ HasUnpointedHeader E) := by
  exact rooted_normal_form_package.normalForm

def UnitProfileOutput (candidate : NumericCycleProfile) : Prop :=
  candidate.bound = 1 ∧ candidate.multiplicity = singletonOrbitInventory 1

theorem unit_profile_native : UnitProfileOutput unitPoolNumericProfile := ⟨rfl, rfl⟩

theorem unit_profile_unique (candidate : NumericCycleProfile)
    (specified : UnitProfileOutput candidate) : candidate = unitPoolNumericProfile  := by
  cases candidate with
  | mk bound multiplicity zero outside =>
    rcases specified with ⟨rfl, rfl⟩
    rfl

abbrev AnchorSelectionProgram := (profile : NumericCycleProfile) → (length : Nat) →
  0 < profile.multiplicity length → NumericCycleSelectionVector profile

def AnchorSelectionOutput (candidate : AnchorSelectionProgram) : Prop :=
  ∀ profile length present index, (candidate profile length present index).val =
    if length = index.val then 1 else 0

theorem anchor_selection_native : AnchorSelectionOutput numericCycleAnchorSelection  := by
  intro profile length present index
  dsimp [numericCycleAnchorSelection]
  split <;> rfl

theorem anchor_selection_unique (candidate : AnchorSelectionProgram)
    (specified : AnchorSelectionOutput candidate) : candidate = numericCycleAnchorSelection  := by
  funext profile length present index
  apply Fin.ext
  exact (specified profile length present index).trans
    (anchor_selection_native profile length present index).symm


def ProfileValues (candidate : NumericCycleProfile) (bound : Nat) (multiplicity : Nat → Nat) : Prop :=
  candidate.bound = bound ∧ candidate.multiplicity = multiplicity

theorem profile_values_unique {candidate reference : NumericCycleProfile}
    (same : ProfileValues candidate reference.bound reference.multiplicity) : candidate = reference := by
  cases candidate with
  | mk bound multiplicity zero outside =>
    cases reference with
    | mk referenceBound referenceMultiplicity referenceZero referenceOutside =>
      rcases same with ⟨rfl, rfl⟩
      rfl

theorem profile_constructors :
  (∀ first second, ProfileValues (numericCycleProfileSum first second)
    (max first.bound second.bound) (fun length => first.multiplicity length + second.multiplicity length)) ∧
  (∀ profile selected, ProfileValues (numericCycleSelectedProfile profile selected)
    (profile.bound) (numericCycleSelectionMultiplicity profile selected)) ∧
  (∀ profile selected, ProfileValues (numericCycleRemainderProfile profile selected)
    (profile.bound) (fun length => profile.multiplicity length - numericCycleSelectionMultiplicity profile selected length)) ∧
  (∀ profile, ProfileValues (numericCycleProfileRemoveUnit profile)
    (profile.bound) (removeOrbitInventory profile.multiplicity 1)) ∧
  (∀ profile period periodPositive, ProfileValues (numericCycleProfileQuotient profile period periodPositive)
    (profile.bound) (fun length => profile.multiplicity (period * length))) ∧
  (∀ profile length positive, ProfileValues (numericInventoryRemoveCycle profile length positive)
    (profile.bound) (removeOrbitInventory profile.multiplicity length)) ∧
  (∀ size partition, ProfileValues (cyclePartitionNumericProfile size partition)
    (size) partition.val) ∧
  ProfileValues unitPoolNumericProfile 1 (singletonOrbitInventory 1) ∧
  (∀ profile length present index, (numericCycleAnchorSelection profile length present index).val =
    if length = index.val then 1 else 0) ∧
  (∀ p v, (cycleSuccessor p v).1 = v.1 ∧
    (cycleSuccessor p v).2.val = (v.2.val+1)%v.1.1.val) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro first second
    exact ⟨rfl, rfl⟩
  · intro profile selected
    exact ⟨rfl, rfl⟩
  · intro profile selected
    exact ⟨rfl, rfl⟩
  · intro profile
    exact ⟨rfl, rfl⟩
  · intro profile period periodPositive
    exact ⟨rfl, rfl⟩
  · intro profile length positive
    exact ⟨rfl, rfl⟩
  · intro size partition
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro profile length present index
    dsimp [numericCycleAnchorSelection]
    split <;> rfl
  · intro p v
    exact ⟨rfl, rfl⟩

def profile_output_numericCycleProfileSum (candidate : (first second : NumericCycleProfile) → NumericCycleProfile) : Prop :=
  ∀ first second, ProfileValues (candidate first second) (max first.bound second.bound) (fun length => first.multiplicity length + second.multiplicity length)

theorem profile_numericCycleProfileSum_native : profile_output_numericCycleProfileSum numericCycleProfileSum := by
  intro first second
  exact ⟨rfl, rfl⟩

theorem profile_numericCycleProfileSum_unique (candidate : (first second : NumericCycleProfile) → NumericCycleProfile)
    (specified : profile_output_numericCycleProfileSum candidate) : candidate = numericCycleProfileSum := by
  funext first second
  apply profile_values_unique
  exact ⟨(specified first second).1.trans (profile_numericCycleProfileSum_native first second).1.symm,
    (specified first second).2.trans (profile_numericCycleProfileSum_native first second).2.symm⟩

def profile_output_numericCycleSelectedProfile (candidate : (profile : NumericCycleProfile) → (selected : NumericCycleSelectionVector profile) → NumericCycleProfile) : Prop :=
  ∀ profile selected, ProfileValues (candidate profile selected) (profile.bound) (numericCycleSelectionMultiplicity profile selected)

theorem profile_numericCycleSelectedProfile_native : profile_output_numericCycleSelectedProfile numericCycleSelectedProfile := by
  intro profile selected
  exact ⟨rfl, rfl⟩

theorem profile_numericCycleSelectedProfile_unique (candidate : (profile : NumericCycleProfile) → (selected : NumericCycleSelectionVector profile) → NumericCycleProfile)
    (specified : profile_output_numericCycleSelectedProfile candidate) : candidate = numericCycleSelectedProfile := by
  funext profile selected
  apply profile_values_unique
  exact ⟨(specified profile selected).1.trans (profile_numericCycleSelectedProfile_native profile selected).1.symm,
    (specified profile selected).2.trans (profile_numericCycleSelectedProfile_native profile selected).2.symm⟩

def profile_output_numericCycleRemainderProfile (candidate : (profile : NumericCycleProfile) → (selected : NumericCycleSelectionVector profile) → NumericCycleProfile) : Prop :=
  ∀ profile selected, ProfileValues (candidate profile selected) (profile.bound) (fun length => profile.multiplicity length - numericCycleSelectionMultiplicity profile selected length)

theorem profile_numericCycleRemainderProfile_native : profile_output_numericCycleRemainderProfile numericCycleRemainderProfile := by
  intro profile selected
  exact ⟨rfl, rfl⟩

theorem profile_numericCycleRemainderProfile_unique (candidate : (profile : NumericCycleProfile) → (selected : NumericCycleSelectionVector profile) → NumericCycleProfile)
    (specified : profile_output_numericCycleRemainderProfile candidate) : candidate = numericCycleRemainderProfile := by
  funext profile selected
  apply profile_values_unique
  exact ⟨(specified profile selected).1.trans (profile_numericCycleRemainderProfile_native profile selected).1.symm,
    (specified profile selected).2.trans (profile_numericCycleRemainderProfile_native profile selected).2.symm⟩

def profile_output_numericCycleProfileRemoveUnit (candidate : (profile : NumericCycleProfile) → NumericCycleProfile) : Prop :=
  ∀ profile, ProfileValues (candidate profile) (profile.bound) (removeOrbitInventory profile.multiplicity 1)

theorem profile_numericCycleProfileRemoveUnit_native : profile_output_numericCycleProfileRemoveUnit numericCycleProfileRemoveUnit := by
  intro profile
  exact ⟨rfl, rfl⟩

theorem profile_numericCycleProfileRemoveUnit_unique (candidate : (profile : NumericCycleProfile) → NumericCycleProfile)
    (specified : profile_output_numericCycleProfileRemoveUnit candidate) : candidate = numericCycleProfileRemoveUnit := by
  funext profile
  apply profile_values_unique
  exact ⟨(specified profile).1.trans (profile_numericCycleProfileRemoveUnit_native profile).1.symm,
    (specified profile).2.trans (profile_numericCycleProfileRemoveUnit_native profile).2.symm⟩

def profile_output_numericCycleProfileQuotient (candidate : (profile : NumericCycleProfile) → (period : Nat) → (periodPositive : 0 < period) → NumericCycleProfile) : Prop :=
  ∀ profile period periodPositive, ProfileValues (candidate profile period periodPositive) (profile.bound) (fun length => profile.multiplicity (period * length))

theorem profile_numericCycleProfileQuotient_native : profile_output_numericCycleProfileQuotient numericCycleProfileQuotient := by
  intro profile period periodPositive
  exact ⟨rfl, rfl⟩

theorem profile_numericCycleProfileQuotient_unique (candidate : (profile : NumericCycleProfile) → (period : Nat) → (periodPositive : 0 < period) → NumericCycleProfile)
    (specified : profile_output_numericCycleProfileQuotient candidate) : candidate = numericCycleProfileQuotient := by
  funext profile period periodPositive
  apply profile_values_unique
  exact ⟨(specified profile period periodPositive).1.trans (profile_numericCycleProfileQuotient_native profile period periodPositive).1.symm,
    (specified profile period periodPositive).2.trans (profile_numericCycleProfileQuotient_native profile period periodPositive).2.symm⟩

def profile_output_numericInventoryRemoveCycle (candidate : (profile : NumericCycleProfile) → (length : Nat) → (positive : 0 < length) → NumericCycleProfile) : Prop :=
  ∀ profile length positive, ProfileValues (candidate profile length positive) (profile.bound) (removeOrbitInventory profile.multiplicity length)

theorem profile_numericInventoryRemoveCycle_native : profile_output_numericInventoryRemoveCycle numericInventoryRemoveCycle := by
  intro profile length positive
  exact ⟨rfl, rfl⟩

theorem profile_numericInventoryRemoveCycle_unique (candidate : (profile : NumericCycleProfile) → (length : Nat) → (positive : 0 < length) → NumericCycleProfile)
    (specified : profile_output_numericInventoryRemoveCycle candidate) : candidate = numericInventoryRemoveCycle := by
  funext profile length positive
  apply profile_values_unique
  exact ⟨(specified profile length positive).1.trans (profile_numericInventoryRemoveCycle_native profile length positive).1.symm,
    (specified profile length positive).2.trans (profile_numericInventoryRemoveCycle_native profile length positive).2.symm⟩

def profile_output_cyclePartitionNumericProfile (candidate : (size : Nat) → (partition : CyclePartition size) → NumericCycleProfile) : Prop :=
  ∀ size partition, ProfileValues (candidate size partition) (size) partition.val

theorem profile_cyclePartitionNumericProfile_native : profile_output_cyclePartitionNumericProfile cyclePartitionNumericProfile := by
  intro size partition
  exact ⟨rfl, rfl⟩

theorem profile_cyclePartitionNumericProfile_unique (candidate : (size : Nat) → (partition : CyclePartition size) → NumericCycleProfile)
    (specified : profile_output_cyclePartitionNumericProfile candidate) : candidate = cyclePartitionNumericProfile := by
  funext size partition
  apply profile_values_unique
  exact ⟨(specified size partition).1.trans (profile_cyclePartitionNumericProfile_native size partition).1.symm,
    (specified size partition).2.trans (profile_cyclePartitionNumericProfile_native size partition).2.symm⟩

def CycleSuccessorOutput (candidate : (p : NumericCycleProfile) → CycleVertices p → CycleVertices p) : Prop :=
  ∀ p v, (candidate p v).1 = v.1 ∧ (candidate p v).2.val = (v.2.val+1)%v.1.1.val

theorem cycle_successor_output_native : CycleSuccessorOutput cycleSuccessor := by
  intro p v
  exact ⟨rfl, rfl⟩

theorem cycle_successor_output_unique
    (candidate : (p : NumericCycleProfile) → CycleVertices p → CycleVertices p)
    (specified : CycleSuccessorOutput candidate) : candidate = cycleSuccessor := by
  funext p v
  rcases v with ⟨index, position⟩
  have law := specified p ⟨index, position⟩
  rcases h : candidate p ⟨index, position⟩ with ⟨other, value⟩
  rw [h] at law
  obtain ⟨rfl, second⟩ := law
  apply congrArg (Sigma.mk other)
  apply Fin.ext
  exact second


#print axioms rooted_identities
#print axioms rooted_labeled_counts
#print axioms rooted_exit_counts
#print axioms rooted_unlabeled_counts
#print axioms rooted_normal_form
end ReducibleFlow.Statement
