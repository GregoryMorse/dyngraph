module
public import NetworkCellModels

/-! Both-pole S compilation over an arbitrary finite constructor algebra.
The ownership matrices and their scalar phase factors are independent of
the algebra. All state assignments and the full ordered return gate remain. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- A table operand of the displayed recurrences, not a field of the machine. -/
abbrev NetworkLookup (machine : NetworkRecognizer) :=
  NumericCycleProfile → Bool → machine.State → Nat

/-- Reflection-position orbits are a finite population. -/
theorem network_reflection_finite (slots : Nat) :
    Finite (PermutationOrbit (electionSPFlatPositionAction true slots)) := by
  classical
  let listing := permutationOrbitListing (finListing slots) (electionSPFlatPositionAction true slots)
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

/-- Recover every ordered factor position from one state per reflection
orbit, applying pole exchange at the second position of a pair. -/
def networkReflectedWord (machine : NetworkRecognizer) (slots : Nat)
    (codes : PermutationOrbit (electionSPFlatPositionAction true slots) → machine.State) :
    List machine.State := by
  classical
  exact (List.finRange slots).map (fun slot =>
    let point := (electionSPReflectedOwnerCyclePositionLabels slots).backward slot
    if point.snd = electionSPReflectedOwnerCycleFirst slots point.fst then codes point.fst
    else machine.exchange (codes point.fst))

/-- Ordinary ownership-matrix coefficient, including the exact realization
guard and scalar multinomial weight. Column profiles contain only the matrix. -/
def networkOrdinaryCoefficient (machine : NetworkRecognizer) (gamma : NetworkLookup machine)
    (profile : NumericCycleProfile) (joints : Nat) (target : machine.State) : Nat := by
  classical
  let vertices := electionSPNumericJointPopulationListing profile joints
  let action := electionSPNumericJointPermutation profile joints
  let selected := electionSPNumericSelectedJoints profile joints
  exact ((electionSPOrdinaryOwnerHistogramListing vertices action selected).elements.map (fun matrix =>
    electionSPOrdinaryOwnerHistogramMultinomial vertices action selected matrix *
      (if realized : ∃ owners, electionSPOrdinaryOwnerLengthHistogram vertices action selected owners = matrix then
        networkSeriesCoefficient machine (joints+1)
          (fun slot state => gamma (electionSPOrdinaryHistogramColumnProfile vertices action selected matrix realized slot) false state)
          target
       else 0))).sum

/-- The full reflected coefficient: complete matrix/phase census, one state
per return orbit, every ordered-word gate, and the actual returned profile
and pole action in each factor weight. No fixed-state proxy is used. -/
def networkReflectedCoefficient (machine : NetworkRecognizer) (gamma : NetworkLookup machine)
    (profile : NumericCycleProfile) (slots : Nat) (target : machine.State) : Nat := by
  classical
  letI := network_state_finite machine
  letI := network_reflection_finite slots
  let vertices := numericCycleProfileVertexListing profile
  let action := numericCycleProfilePermutation profile
  exact ((electionSPReflectedHistogramListing vertices action slots).elements.map (fun matrix =>
    electionSPReflectedHistogramMultinomialPhaseFactor vertices action slots matrix *
      populationSum (fun codes : {codes : PermutationOrbit (electionSPFlatPositionAction true slots) → machine.State //
          networkSeriesWord machine (networkReflectedWord machine slots codes) = some target} =>
        populationProduct (fun orbit => gamma
          (electionSPReflectedHistogramColumnProfile vertices action slots matrix orbit)
          (electionSPReflectedOwnerOrbitReturnExchange slots orbit) (codes.val orbit))))).sum

/-- Complete S operator for ordinary and exchanged poles. The joint-choice
falling factors and central fixed joint are retained literally. -/
def networkSeriesOperator (machine : NetworkRecognizer) (gamma : NetworkLookup machine)
    (profile : NumericCycleProfile) (exchange : Bool) (target : machine.State) : Nat :=
  let vertices := numericCycleProfileVertexListing profile
  let action := numericCycleProfilePermutation profile
  if exchange then
    ((electionSPReversingPositiveJointOrderListing vertices).elements.map (fun order =>
      (2^(order.val.val/2) * electionSPFallingPhysicalChoices (PermutationOrbitInventory vertices action 2) (order.val.val/2) *
        (if order.val.val%2=1 then (permutationFixedPointListing vertices action).elements.length else 1)) *
      networkReflectedCoefficient machine gamma (electionSPAfterReversingJointsProfile vertices action order.val.val)
        (order.val.val+1) target)).sum
  else
    ((electionSPOrdinaryPositiveJointOrderListing vertices action).elements.map (fun order =>
      electionSPFallingPhysicalChoices (permutationFixedPointListing vertices action).elements.length order.val.val *
        networkOrdinaryCoefficient machine gamma (electionSPAfterOrdinaryJointsProfile vertices action order.val.val)
          order.val.val target)).sum

/-- Every recursive Gamma lookup is strictly below the present private mass. -/
abbrev NetworkStrictLookup (machine : NetworkRecognizer) (bound : Nat) :=
  (profile : NumericCycleProfile) → numericCycleProfileWeight profile < bound → Bool → machine.State → Nat

/-- Total extension of the guarded operand; out-of-domain queries are zero. -/
def networkExtendStrict (machine : NetworkRecognizer) (bound : Nat)
    (lookup : NetworkStrictLookup machine bound) : NetworkLookup machine := by
  classical
  exact fun profile exchange state => if smaller : numericCycleProfileWeight profile < bound then
    lookup profile smaller exchange state else 0

/-- Guarded S compilation with no same-mass Gamma call. -/
def networkGuardedSeries (machine : NetworkRecognizer) (profile : NumericCycleProfile)
    (gamma : NetworkStrictLookup machine (numericCycleProfileWeight profile))
    (exchange : Bool) (state : machine.State) : Nat :=
  networkSeriesOperator machine (networkExtendStrict machine (numericCycleProfileWeight profile) gamma)
    profile exchange state

end ReducibleFlow.Statement
