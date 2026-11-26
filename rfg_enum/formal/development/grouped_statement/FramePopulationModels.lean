module
public import PartitionRMTModels

/-! The M term as an ordinary population sum of complete fixed frames and
returned state assignments. No partition-code enumerator or output-state
histogram is part of this formula. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- All fixed frames on a finite private carrier form a finite population. -/
theorem network_frames_finite {U : Type} (vertices : FiniteListing U)
    (action : LabelIso U U) (exchange : Bool) : Finite (ElectionSPFixedProfileFrame action exchange) := by
  classical
  let listing := electionSPFixedProfileFrameListing vertices action exchange
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

/-- Sum every returned assignment accepted by the WHOLE frame with at
least three ports. No output-state index or intermediate rejection is used. -/
def populationMarkedFrame (machine : NetworkRecognizer) {U : Type} (vertices : FiniteListing U)
    {action : LabelIso U U} {exchange : Bool} (frame : ElectionSPFixedProfileFrame action exchange) : Nat := by
  classical
  letI := network_state_finite machine
  letI := network_branch_orbits_finite vertices frame.partition
  exact populationSum (fun codes : {codes : ElectionSPBranchBlockOrbit frame.partition → machine.State //
      machine.accept (networkFrameState machine vertices frame codes) = true ∧
        3 ≤ electionRMTMarkedMPartitionPortCount vertices frame.partition.val frame.forward frame.backward} =>
    populationProduct (fun orbit => partitionSeriesEvaluator machine
      (actualPermutationNumericProfile
        (partitionBlockListing vertices frame.partition.val (strongSetOrbitBase frame.partition orbit))
        (electionSPBranchOrbitReturn vertices frame.partition orbit))
      (networkPoleParity exchange (ElectionSPBranchBlockCyclePeriod vertices frame.partition orbit)) (codes.val orbit)))

/-- All actual fixed frames, counted once each, not a supplied inventory. -/
def populationMarkedCount (machine : NetworkRecognizer) (profile : NumericCycleProfile) (exchange : Bool) : Nat :=
  let vertices := numericCycleProfileVertexListing profile
  let action := numericCycleProfilePermutation profile
  letI := network_frames_finite vertices action exchange
  populationSum (fun frame : ElectionSPFixedProfileFrame action exchange => populationMarkedFrame machine vertices frame)

/-- Both pole orientations and the exact physical twofold normalization. -/
def populationMarkedTotal (machine : NetworkRecognizer) (profile : NumericCycleProfile) : Nat :=
  (electionRMTPoleFrameMultiplicity profile false * populationMarkedCount machine (electionRMTPoleRemovalProfile profile false) false +
    electionRMTPoleFrameMultiplicity profile true * populationMarkedCount machine (electionRMTPoleRemovalProfile profile true) true) / 2

/-- The complete closed block program, with M expressed by frame populations. -/
def populationFullBlockIndex (machine : NetworkRecognizer) (bound : Nat) : CycleFunctional :=
  cAdd bound [cCountIndex bound cBareBlockCount, cCountIndex bound (partitionRingCount machine),
    cCountIndex bound (populationMarkedTotal machine), cScale bound (-1) (cCountIndex bound (partitionIncidenceCount machine))]

/-- Full physical mass correctness and unpointed block-tree semantics for
the same closed program, retaining every order and derangement refinement. -/
def PopulationFullUnpointedCounting : Prop := ∃ machine : NetworkRecognizer,
  NetworkAlgebraLaws machine ∧ NetworkAlgebraSemantics machine ∧ NetworkPhysicalSpecification machine ∧
    (∀ mass, NetworkMassCorrect machine mass (partitionRecursiveStage machine mass)) ∧
      BlockTreeSpecification (populationFullBlockIndex machine)

end ReducibleFlow.Statement
