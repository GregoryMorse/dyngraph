module
public import NetworkOwnerModels

/-! Both S modes use the same actual-owner sum. Joint choice and phase
factors remain literal; separate ordinary/reflected ownership histograms
are not used in these coefficient definitions. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- One ordered coefficient on arbitrary private labels. Identity and
reflection are the two actual slot actions, with constant pole gauge. -/
def ownerOrderedWeight (machine : NetworkRecognizer) (gamma : NetworkLookup machine)
    {U : Type} (vertices : FiniteListing U) (action : LabelIso U U)
    (exchange : Bool) (slots : Nat)
    (owner : ElectionSPActualEquivariantFunction action (electionSPFlatPositionAction exchange slots))
    (target : machine.State) : Nat :=
  networkOwnerWeight machine gamma vertices (finListing slots) action (electionSPFlatPositionAction exchange slots)
    (fun _ => exchange) (fun codes => networkSeriesWord machine ((List.finRange slots).map codes) = some target) owner

/-- Sum every equivariant remaining-label ownership, without requiring a
fixed state at any slot or discarding empty factor cells. -/
def ownerOrderedSum (machine : NetworkRecognizer) (gamma : NetworkLookup machine)
    {U : Type} (vertices : FiniteListing U) (action : LabelIso U U)
    (exchange : Bool) (slots : Nat) (target : machine.State) : Nat :=
  networkOwnerSum machine gamma vertices (finListing slots) action (electionSPFlatPositionAction exchange slots)
    (fun _ => exchange) (fun codes => networkSeriesWord machine ((List.finRange slots).map codes) = some target)

/-- Ordinary S's canonical remaining stock, with all n+1 ordered factors.
The chosen joint presentation is the same explicit numeric presentation
as in the verified falling-factor formula; no owner matrix is needed. -/
def ownerOrdinaryCoefficient (machine : NetworkRecognizer) (gamma : NetworkLookup machine)
    (profile : NumericCycleProfile) (joints : Nat) (target : machine.State) : Nat :=
  let vertices := electionSPNumericJointPopulationListing profile joints
  let action := electionSPNumericJointPermutation profile joints
  let selected := electionSPNumericSelectedJoints profile joints
  ownerOrderedSum machine gamma (electionSPOrdinaryRemainingListing vertices selected)
    (electionSPOrdinaryRemainingPermutation action selected) false (joints+1) target

/-- Reflected S on the literal remaining profile, using full returned
orbits and the whole ordered word rather than a native-state fixedness test. -/
def ownerReflectedCoefficient (machine : NetworkRecognizer) (gamma : NetworkLookup machine)
    (profile : NumericCycleProfile) (slots : Nat) (target : machine.State) : Nat :=
  ownerOrderedSum machine gamma (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) true slots target

/-- Full S arithmetic: exact physical joint multiplicities, then the
common ownership coefficients in the two genuine pole modes. -/
def ownerSeriesOperator (machine : NetworkRecognizer) (gamma : NetworkLookup machine)
    (profile : NumericCycleProfile) (exchange : Bool) (target : machine.State) : Nat :=
  let vertices := numericCycleProfileVertexListing profile
  let action := numericCycleProfilePermutation profile
  if exchange then
    ((electionSPReversingPositiveJointOrderListing vertices).elements.map (fun order =>
      (2^(order.val.val/2) * electionSPFallingPhysicalChoices (PermutationOrbitInventory vertices action 2) (order.val.val/2) *
        (if order.val.val%2=1 then (permutationFixedPointListing vertices action).elements.length else 1)) *
      ownerReflectedCoefficient machine gamma (electionSPAfterReversingJointsProfile vertices action order.val.val)
        (order.val.val+1) target)).sum
  else
    ((electionSPOrdinaryPositiveJointOrderListing vertices action).elements.map (fun order =>
      electionSPFallingPhysicalChoices (permutationFixedPointListing vertices action).elements.length order.val.val *
        ownerOrdinaryCoefficient machine gamma (electionSPAfterOrdinaryJointsProfile vertices action order.val.val)
          order.val.val target)).sum

end ReducibleFlow.Statement
