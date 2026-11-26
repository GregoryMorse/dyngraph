module
public import NetworkRingModels

/-! The M contribution uses arity-filtered SET frames over the common
finite algebra. The already closed S program supplies every orbit weight. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- There are finitely many orbits of blocks of a finite partition. -/
theorem network_branch_orbits_finite {U : Type} (vertices : FiniteListing U)
    {action : LabelIso U U} (partition : EquivariantSetPartition action) :
    Finite (ElectionSPBranchBlockOrbit partition) := by
  classical
  let listing := equivariantPartitionBlockOrbitListing vertices partition
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

/-- Compose every branch orbit in full and apply both directed pole flags
once, after the entire parallel product. -/
def networkFrameState (machine : NetworkRecognizer) {U : Type} (vertices : FiniteListing U)
    {action : LabelIso U U} {exchange : Bool} (frame : ElectionSPFixedProfileFrame action exchange)
    (codes : ElectionSPBranchBlockOrbit frame.partition → machine.State) : machine.State :=
  machine.add frame.forward frame.backward
    (networkParallelWord machine ((equivariantPartitionBlockOrbitListing vertices frame.partition).elements.map
      (fun orbit => networkOrbitWeight machine exchange
        (ElectionSPBranchBlockCyclePeriod vertices frame.partition orbit) (codes orbit))))

/-- One marked-M frame requires at least three ports and acceptance only
of the complete closed output. It retains every state assignment. -/
def networkMarkedFrame (machine : NetworkRecognizer) {U : Type} (vertices : FiniteListing U)
    {action : LabelIso U U} {exchange : Bool} (frame : ElectionSPFixedProfileFrame action exchange)
    (target : machine.State) : Nat := by
  classical
  letI := network_state_finite machine
  letI := network_branch_orbits_finite vertices frame.partition
  exact populationSum (fun codes : {codes : ElectionSPBranchBlockOrbit frame.partition → machine.State //
      (machine.accept (networkFrameState machine vertices frame codes) = true ∧
        3 ≤ electionRMTMarkedMPartitionPortCount vertices frame.partition.val frame.forward frame.backward) ∧
      networkFrameState machine vertices frame codes = target} =>
    populationProduct (fun orbit => networkSeriesEvaluator machine
      (actualPermutationNumericProfile
        (partitionBlockListing vertices frame.partition.val (strongSetOrbitBase frame.partition orbit))
        (electionSPBranchOrbitReturn vertices frame.partition orbit))
      (networkPoleParity exchange (ElectionSPBranchBlockCyclePeriod vertices frame.partition orbit))
      (codes.val orbit)))

/-- The literal finite frame sum for one retained whole output state. -/
def networkMarkedNative (machine : NetworkRecognizer) (profile : NumericCycleProfile)
    (exchange : Bool) (target : machine.State) : Nat :=
  ((electionSPFixedProfileFrameListing (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) exchange).elements.map
      (fun frame => networkMarkedFrame machine (numericCycleProfileVertexListing profile) frame target)).sum

/-- Sum all whole output states AFTER the M filter. Intermediate rejection
is never used as a pruning condition. -/
def networkMarkedCount (machine : NetworkRecognizer) (profile : NumericCycleProfile) (exchange : Bool) : Nat :=
  letI := network_state_finite machine
  populationSum (networkMarkedNative machine profile exchange)

/-- Both physical pole orientations, with their exact fixed-cycle factors,
give the unordered M contribution after division by two. -/
def networkMarkedTotal (machine : NetworkRecognizer) (profile : NumericCycleProfile) : Nat :=
  (electionRMTPoleFrameMultiplicity profile false *
      networkMarkedCount machine (electionRMTPoleRemovalProfile profile false) false +
    electionRMTPoleFrameMultiplicity profile true *
      networkMarkedCount machine (electionRMTPoleRemovalProfile profile true) true) / 2

end ReducibleFlow.Statement
