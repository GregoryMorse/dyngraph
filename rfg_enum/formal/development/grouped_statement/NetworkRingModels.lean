module
public import NetworkRecursionModels

/-! Complete ring contributions over the same finite algebra and the closed
Gamma program. Orbit expansion preserves the closing factor and tests only
the final state; it does not require individual factors to be accepted. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Every orbit of a permutation of a finite population is finite. -/
theorem network_orbits_finite {I : Type} (indices : FiniteListing I)
    (slots : LabelIso I I) : Finite (PermutationOrbit slots) := by
  classical
  let listing := permutationOrbitListing indices slots
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

/-- The actual accumulated pole exchange along successive slot images. -/
def networkSlotParity {I : Type} (slots : LabelIso I I) (exchange : I → Bool) : Nat → I → Bool
  | 0, _ => false
  | power+1, slot => Bool.xor (networkSlotParity slots exchange power slot)
      (exchange ((slots.power power).forward slot))

/-- Expand one returned state per orbit to every physical factor position. -/
def networkReturnedExpansion (machine : NetworkRecognizer) {I : Type}
    (indices : FiniteListing I) (slots : LabelIso I I) (exchange : I → Bool)
    (codes : PermutationOrbit slots → machine.State) : I → machine.State :=
  fun slot =>
    let point := (electionRMTGammaSlotCycleLabels indices slots).backward slot
    if networkSlotParity slots exchange point.snd.val (permutationOrbitRepresentative slots point.fst)
    then machine.exchange (codes point.fst) else codes point.fst

/-- Open factors occupy positions one through n+1. The complete closing
factor occupies position zero and is attached once by parallel composition. -/
def networkClosedWord (machine : NetworkRecognizer) {n : Nat}
    (codes : Fin (n+2) → machine.State) : Option machine.State :=
  (networkSeriesWord machine ((List.finRange (n+1)).map
    (fun slot => codes ⟨slot.val+1, by have bound := slot.isLt; omega⟩))).map
      (fun inner => machine.parallel inner (codes ⟨0, by omega⟩))

/-- Acceptance is imposed on the final closed word, not its children. -/
def NetworkClosedAccepted (machine : NetworkRecognizer) {n : Nat}
    (codes : Fin (n+2) → machine.State) : Prop :=
  ∃ output, networkClosedWord machine codes = some output ∧ machine.accept output = true

/-- The full returned-state coefficient of one explicit ownership matrix.
Every orbit contributes its genuine returned profile and signed phase. -/
def networkRingMatrixWeight (machine : NetworkRecognizer) (gamma : NetworkLookup machine)
    {U : Type} (vertices : FiniteListing U) (source : LabelIso U U)
    (n : Nat) (phase : Fin (n+2) × Bool)
    (matrix : ElectionSPActualOwnerHistogramMatrix vertices source
      (electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
        (electionRMTPhysicalDihedralPhaseInverse phase).snd)) : Nat := by
  classical
  let slots := electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
    (electionRMTPhysicalDihedralPhaseInverse phase).snd
  letI := network_state_finite machine
  letI := network_orbits_finite (finListing (n+2)) slots
  exact populationSum (fun codes : {codes : PermutationOrbit slots → machine.State //
      NetworkClosedAccepted machine (networkReturnedExpansion machine (finListing (n+2)) slots
        (electionRMTFiniteOwnerPoleMode n phase) codes)} =>
    populationProduct (fun orbit => gamma
      (electionRMTFiniteOwnerHistogramColumnProfile vertices source n phase matrix orbit)
      (electionRMTWordPhasePowerOrientation phase.snd (finiteOrbitPeriod (finListing (n+2)) slots orbit))
      (codes.val orbit)))

/-- Complete multinomial/phase sum over all ownership matrices. The matrix
listing and weight involve only permutations and finite inventories. -/
def networkRingCoefficient (machine : NetworkRecognizer) (gamma : NetworkLookup machine)
    (profile : NumericCycleProfile) (n : Nat) (phase : Fin (n+2) × Bool) : Nat :=
  let vertices := numericCycleProfileVertexListing profile
  let source := numericCycleProfilePermutation profile
  let slots := electionRMTNaturalOwnerIndexLabels n (electionRMTPhysicalDihedralPhaseInverse phase).fst.val
    (electionRMTPhysicalDihedralPhaseInverse phase).snd
  ((electionRMTAllPhaseOwnerHistogramListing vertices (finListing (n+2)) source slots).elements.map
    (fun matrix => electionRMTAllPhaseOwnerHistogramMultinomialFactor vertices (finListing (n+2)) source slots matrix *
      networkRingMatrixWeight machine gamma vertices source n phase matrix)).sum

/-- All rotations and reflections, including the actual removed boundary
cycles and their physical falling factors. -/
def networkRingNumerator (machine : NetworkRecognizer) (profile : NumericCycleProfile) (n : Nat) : Nat :=
  populationSum (fun phase : Fin (n+2) × Bool =>
    electionRMTNumericBoundaryProfileFactor profile n phase *
      networkRingCoefficient machine (networkGammaEvaluator machine)
        (electionRMTNumericBoundaryRemovalProfile profile n phase) n phase)

/-- The physical dihedral normalization is exactly twice the degree.
Low degrees contribute zero; no supplied count table defines this value. -/
def networkRingDegree (machine : NetworkRecognizer) (profile : NumericCycleProfile) (degree : Nat) : Nat :=
  if 3 ≤ degree then networkRingNumerator machine profile (degree-2) / (2*degree) else 0

/-- The full R contribution from the closed Gamma program at every degree. -/
def networkRingCount (machine : NetworkRecognizer) (profile : NumericCycleProfile) : Nat :=
  populationSum (fun degree : Fin (numericCycleProfileWeight profile+1) =>
    networkRingDegree machine profile degree.val)

end ReducibleFlow.Statement
