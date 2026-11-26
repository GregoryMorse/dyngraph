module
public import NetworkMarkedModels

/-! Direct SET substitution over actual equivariant partitions. Each block
orbit contributes one returned S state. This is a finite population formula,
not an anchored divisor recurrence and not a supplied graph-count table. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Equivariant partitions of a finite private carrier form a finite set. -/
theorem network_partitions_finite {U : Type} (vertices : FiniteListing U)
    (action : LabelIso U U) : Finite (EquivariantSetPartition action) := by
  classical
  let listing := equivariantSetPartitionListing vertices action
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

/-- Full parallel product of all returned block-orbit states, before any
direct pole flags. Every position in each orbit is retained. -/
def partitionSetState (machine : NetworkRecognizer) {U : Type} (vertices : FiniteListing U)
    {action : LabelIso U U} (exchange : Bool) (partition : EquivariantSetPartition action)
    (codes : ElectionSPBranchBlockOrbit partition → machine.State) : machine.State :=
  networkParallelWord machine ((equivariantPartitionBlockOrbitListing vertices partition).elements.map
    (fun orbit => networkOrbitWeight machine exchange
      (ElectionSPBranchBlockCyclePeriod vertices partition orbit) (codes orbit)))

/-- One partition coefficient: sum over every returned state assignment
whose complete parallel result is the requested state; multiply its S weights. -/
def partitionSetCoefficient (machine : NetworkRecognizer) (series : NetworkLookup machine)
    {U : Type} (vertices : FiniteListing U) {action : LabelIso U U} (exchange : Bool)
    (partition : EquivariantSetPartition action) (target : machine.State) : Nat := by
  classical
  letI := network_state_finite machine
  letI := network_branch_orbits_finite vertices partition
  exact populationSum (fun codes : {codes : ElectionSPBranchBlockOrbit partition → machine.State //
      partitionSetState machine vertices exchange partition codes = target} =>
    populationProduct (fun orbit => series
      (actualPermutationNumericProfile
        (partitionBlockListing vertices partition.val (strongSetOrbitBase partition orbit))
        (electionSPBranchOrbitReturn vertices partition orbit))
      (networkPoleParity exchange (ElectionSPBranchBlockCyclePeriod vertices partition orbit))
      (codes.val orbit)))

/-- Sum once over each actual equivariant partition of the canonical private
carrier. The empty partition gives the UNIT coefficient without a special case. -/
def partitionSetOperator (machine : NetworkRecognizer) (series : NetworkLookup machine)
    (profile : NumericCycleProfile) (exchange : Bool) (target : machine.State) : Nat :=
  let vertices := numericCycleProfileVertexListing profile
  let action := numericCycleProfilePermutation profile
  letI := network_partitions_finite vertices action
  populationSum (fun partition : EquivariantSetPartition action =>
    partitionSetCoefficient machine series vertices exchange partition target)

/-- Only current or earlier S is supplied. No SET table is a recursive operand. -/
def partitionGuardedSet (machine : NetworkRecognizer) (profile : NumericCycleProfile)
    (series : NetworkBoundedLookup machine (numericCycleProfileWeight profile))
    (exchange : Bool) (target : machine.State) : Nat :=
  partitionSetOperator machine
    (networkExtendBounded machine (numericCycleProfileWeight profile) series) profile exchange target

end ReducibleFlow.Statement
