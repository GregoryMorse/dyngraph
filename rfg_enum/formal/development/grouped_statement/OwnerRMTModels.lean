module
public import OwnerRecursionModels
public import BlockTreeModels

/-! Complete R/M/RM backend over the histogram-free owner recursion. Every
numeric leaf below is supplied by the same closed mass program, not by an
external count table or the earlier histogram evaluator. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- All signed R boundary phases with the new computed Gamma column. -/
def ownerRingNumerator (machine : NetworkRecognizer) (profile : NumericCycleProfile) (n : Nat) : Nat :=
  populationSum (fun phase : Fin (n+2) × Bool =>
    electionRMTNumericBoundaryProfileFactor profile n phase *
      networkDirectRingCoefficient machine (ownerGammaEvaluator machine)
        (electionRMTNumericBoundaryRemovalProfile profile n phase) n phase)

/-- Exact twice-degree dihedral normalization and low-degree zeros. -/
def ownerRingDegree (machine : NetworkRecognizer) (profile : NumericCycleProfile) (degree : Nat) : Nat :=
  if 3 ≤ degree then ownerRingNumerator machine profile (degree-2) / (2*degree) else 0

/-- Complete R stock over every original degree. -/
def ownerRingCount (machine : NetworkRecognizer) (profile : NumericCycleProfile) : Nat :=
  populationSum (fun degree : Fin (numericCycleProfileWeight profile+1) => ownerRingDegree machine profile degree.val)

/-- The original-degree open ring uses the same actual joint/owner S
sum, retaining count+2 as the degree rather than inferring it from a state. -/
def ownerOpenDegree (machine : NetworkRecognizer) (profile : NumericCycleProfile)
    (exchange : Bool) (degree : Nat) (target : machine.State) : Nat :=
  ((ownerJointOrders (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) exchange).map
    (fun count => if count+2 = degree then ownerJointCoefficient machine (ownerGammaEvaluator machine)
      (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) exchange count target else 0)).sum

/-- Arity-filtered M frame with every original flag and the full output
gate, now using the S column computed by the owner-only recursion. -/
def ownerMarkedFrame (machine : NetworkRecognizer) {U : Type} (vertices : FiniteListing U)
    {action : LabelIso U U} {exchange : Bool} (frame : ElectionSPFixedProfileFrame action exchange)
    (target : machine.State) : Nat := by
  classical
  letI := network_state_finite machine
  letI := network_branch_orbits_finite vertices frame.partition
  exact populationSum (fun codes : {codes : ElectionSPBranchBlockOrbit frame.partition → machine.State //
      (machine.accept (networkFrameState machine vertices frame codes) = true ∧
        3 ≤ electionRMTMarkedMPartitionPortCount vertices frame.partition.val frame.forward frame.backward) ∧
      networkFrameState machine vertices frame codes = target} =>
    populationProduct (fun orbit => ownerSeriesEvaluator machine
      (actualPermutationNumericProfile
        (partitionBlockListing vertices frame.partition.val (strongSetOrbitBase frame.partition orbit))
        (electionSPBranchOrbitReturn vertices frame.partition orbit))
      (networkPoleParity exchange (ElectionSPBranchBlockCyclePeriod vertices frame.partition orbit)) (codes.val orbit)))

/-- All preserved physical M frames and every complete output state. -/
def ownerMarkedCount (machine : NetworkRecognizer) (profile : NumericCycleProfile) (exchange : Bool) : Nat :=
  letI := network_state_finite machine
  populationSum (fun target =>
    ((electionSPFixedProfileFrameListing (numericCycleProfileVertexListing profile)
      (numericCycleProfilePermutation profile) exchange).elements.map
      (fun frame => ownerMarkedFrame machine (numericCycleProfileVertexListing profile) frame target)).sum)

/-- Both genuine pole orientations with their exact twofold quotient. -/
def ownerMarkedTotal (machine : NetworkRecognizer) (profile : NumericCycleProfile) : Nat :=
  (electionRMTPoleFrameMultiplicity profile false * ownerMarkedCount machine (electionRMTPoleRemovalProfile profile false) false +
    electionRMTPoleFrameMultiplicity profile true * ownerMarkedCount machine (electionRMTPoleRemovalProfile profile true) true) / 2

/-- Complete final-accepted R/Gamma pair on two nonempty stocks. -/
def ownerIncidencePair (machine : NetworkRecognizer) (selected remainder : NumericCycleProfile)
    (exchange : Bool) (degree : Nat) : Nat := by
  classical
  letI := network_state_finite machine
  exact if 0 < numericCycleProfileWeight selected ∧ 0 < numericCycleProfileWeight remainder then
    populationSum (fun pair : {pair : machine.State × machine.State //
        machine.accept (machine.parallel pair.1 pair.2) = true} =>
      ownerOpenDegree machine selected exchange degree pair.val.1 * ownerGammaEvaluator machine remainder exchange pair.val.2)
    else 0

/-- All invariant support-cycle selections with their exact multiplicities. -/
def ownerIncidenceConvolution (machine : NetworkRecognizer) (profile : NumericCycleProfile) (exchange : Bool) (degree : Nat) : Nat :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
    electionRMTSupportCycleBinomial profile selected * ownerIncidencePair machine (numericCycleSelectedProfile profile selected)
      (numericCycleRemainderProfile profile selected) exchange degree)).sum

/-- The physical two-orientation normalization at one original degree. -/
def ownerIncidenceDegree (machine : NetworkRecognizer) (profile : NumericCycleProfile) (degree : Nat) : Nat :=
  (electionRMTPoleFrameMultiplicity profile false *
      ownerIncidenceConvolution machine (electionRMTPoleRemovalProfile profile false) false degree +
    electionRMTPoleFrameMultiplicity profile true *
      ownerIncidenceConvolution machine (electionRMTPoleRemovalProfile profile true) true degree) / 2

/-- Full RM incidence at every possible original degree. -/
def ownerIncidenceCount (machine : NetworkRecognizer) (profile : NumericCycleProfile) : Nat :=
  populationSum (fun degree : Fin (numericCycleProfileWeight profile+1) => ownerIncidenceDegree machine profile degree.val)

/-- Complete signed block program; every R/M/RM operand is closed above. -/
def ownerFullBlockIndex (machine : NetworkRecognizer) (bound : Nat) : CycleFunctional :=
  cAdd bound [cCountIndex bound cBareBlockCount, cCountIndex bound (ownerRingCount machine),
    cCountIndex bound (ownerMarkedTotal machine), cScale bound (-1) (cCountIndex bound (ownerIncidenceCount machine))]

/-- One finite effective algebra simultaneously gives the owner-only
physical mass recursion and the complete unpointed block-tree construction. -/
def OwnerFullUnpointedCounting : Prop := ∃ machine : NetworkRecognizer,
  NetworkAlgebraLaws machine ∧ NetworkAlgebraSemantics machine ∧ NetworkPhysicalSpecification machine ∧
    (∀ mass, NetworkMassCorrect machine mass (ownerRecursiveStage machine mass)) ∧
      BlockTreeSpecification (ownerFullBlockIndex machine)

end ReducibleFlow.Statement
