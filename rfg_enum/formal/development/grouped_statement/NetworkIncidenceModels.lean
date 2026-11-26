module
public import NetworkMarkedModels

/-! The RM incidence counts a genuine-degree open ring and a complete
closing Gamma on two nonempty stocks, with only the final parent gate. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- The same S ownership sums, with the original ring degree retained.
Neither the degree nor the output is inferred from a compressed state key. -/
def networkOpenDegree (machine : NetworkRecognizer) (profile : NumericCycleProfile)
    (exchange : Bool) (degree : Nat) (target : machine.State) : Nat :=
  let vertices := numericCycleProfileVertexListing profile
  let action := numericCycleProfilePermutation profile
  if exchange then
    ((electionSPReversingPositiveJointOrderListing vertices).elements.map (fun order =>
      if order.val.val+2 = degree then
        (2^(order.val.val/2) * electionSPFallingPhysicalChoices (PermutationOrbitInventory vertices action 2)
          (order.val.val/2) *
          (if order.val.val%2 = 1 then (permutationFixedPointListing vertices action).elements.length else 1)) *
        networkReflectedCoefficient machine (networkGammaEvaluator machine)
          (electionSPAfterReversingJointsProfile vertices action order.val.val) (order.val.val+1) target
      else 0)).sum
  else
    ((electionSPOrdinaryPositiveJointOrderListing vertices action).elements.map (fun order =>
      if order.val.val+2 = degree then
        electionSPFallingPhysicalChoices (permutationFixedPointListing vertices action).elements.length order.val.val *
        networkOrdinaryCoefficient machine (networkGammaEvaluator machine)
          (electionSPAfterOrdinaryJointsProfile vertices action order.val.val) order.val.val target
      else 0)).sum

/-- Full finite-state convolution on the two nonempty private stocks.
Every accepted final pair is included, irrespective of child acceptance. -/
def networkIncidencePair (machine : NetworkRecognizer) (selected remainder : NumericCycleProfile)
    (exchange : Bool) (degree : Nat) : Nat := by
  classical
  letI := network_state_finite machine
  exact if 0 < numericCycleProfileWeight selected ∧ 0 < numericCycleProfileWeight remainder then
    populationSum (fun pair : {pair : machine.State × machine.State //
        machine.accept (machine.parallel pair.1 pair.2) = true} =>
      networkOpenDegree machine selected exchange degree pair.val.1 *
        networkGammaEvaluator machine remainder exchange pair.val.2)
    else 0

/-- Sum all invariant cycle subinventories with their exact binomial factors. -/
def networkIncidenceConvolution (machine : NetworkRecognizer) (profile : NumericCycleProfile)
    (exchange : Bool) (degree : Nat) : Nat :=
  ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
    electionRMTSupportCycleBinomial profile selected *
      networkIncidencePair machine (numericCycleSelectedProfile profile selected)
        (numericCycleRemainderProfile profile selected) exchange degree)).sum

/-- The two pole orientations normalized by their actual twofold quotient. -/
def networkIncidenceDegree (machine : NetworkRecognizer) (profile : NumericCycleProfile) (degree : Nat) : Nat :=
  (electionRMTPoleFrameMultiplicity profile false *
      networkIncidenceConvolution machine (electionRMTPoleRemovalProfile profile false) false degree +
    electionRMTPoleFrameMultiplicity profile true *
      networkIncidenceConvolution machine (electionRMTPoleRemovalProfile profile true) true degree) / 2

/-- The complete RM incidence, over every possible original degree. -/
def networkIncidenceCount (machine : NetworkRecognizer) (profile : NumericCycleProfile) : Nat :=
  populationSum (fun degree : Fin (numericCycleProfileWeight profile+1) =>
    networkIncidenceDegree machine profile degree.val)

end ReducibleFlow.Statement
