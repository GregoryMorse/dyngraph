module
public import OwnerSeriesModels

/-! S as a literal sum over physical joint tuples and equivariant owners.
No histogram or canonical remaining-stock choice occurs in this program. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Ordered distinct joints fixed individually or paired by reflection. -/
def OwnerJoints {U : Type} (action : LabelIso U U) (exchange : Bool) (count : Nat) : Type :=
  Bool.casesOn exchange (ElectionSPOrdinaryFixedJointTuple action count) (ElectionSPReversingPhysicalJointTuple action count)

/-- The finite actual joint-tuple population in the specified pole mode. -/
def ownerJointListing {U : Type} (vertices : FiniteListing U) (action : LabelIso U U)
    (exchange : Bool) (count : Nat) : FiniteListing (OwnerJoints action exchange count) := by
  cases exchange with
  | false => exact electionSPInjectivePhysicalTupleListing (permutationFixedPointListing vertices action) count
  | true => exact electionSPReversingPhysicalJointTupleListing vertices action count

/-- Finiteness is a proposition; no joint enumeration implementation is
needed in the mathematical counting operator. -/
theorem owner_joints_finite {U : Type} (vertices : FiniteListing U) (action : LabelIso U U)
    (exchange : Bool) (count : Nat) : Finite (OwnerJoints action exchange count) := by
  classical
  let listing := ownerJointListing vertices action exchange count
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

/-- The literal complement of all chosen physical joints. -/
def OwnerJointStock {U : Type} (action : LabelIso U U) (exchange : Bool) (count : Nat) :
    OwnerJoints action exchange count → Type := by
  cases exchange with
  | false => exact fun joints => ElectionSPOrdinaryJointRemaining joints
  | true => exact fun joints => ElectionSPReversingJointRemaining joints

/-- Every remaining original label, with no multiplicity compression. -/
def ownerJointStockListing {U : Type} (vertices : FiniteListing U) (action : LabelIso U U)
    (exchange : Bool) (count : Nat) (joints : OwnerJoints action exchange count) :
    FiniteListing (OwnerJointStock action exchange count joints) := by
  cases exchange with
  | false => exact electionSPOrdinaryRemainingListing vertices joints
  | true => exact electionSPReversingRemainingListing vertices joints

/-- The original permutation restricted to the whole remaining stock. -/
def ownerJointStockAction {U : Type} (action : LabelIso U U) (exchange : Bool) (count : Nat)
    (joints : OwnerJoints action exchange count) :
    LabelIso (OwnerJointStock action exchange count joints) (OwnerJointStock action exchange count joints) := by
  cases exchange with
  | false => exact electionSPOrdinaryRemainingPermutation action joints
  | true => exact electionSPReversingRemainingPermutation action joints

/-- Sum every actual joint tuple, then every equivariant owner assignment
on its actual complement. The ordered S word has exactly count+1 factors. -/
def ownerJointCoefficient (machine : NetworkRecognizer) (gamma : NetworkLookup machine)
    {U : Type} (vertices : FiniteListing U) (action : LabelIso U U)
    (exchange : Bool) (count : Nat) (target : machine.State) : Nat :=
  letI := owner_joints_finite vertices action exchange count
  populationSum (fun joints =>
    ownerOrderedSum machine gamma (ownerJointStockListing vertices action exchange count joints)
      (ownerJointStockAction action exchange count joints) exchange (count+1) target)

/-- Complete positive joint orders. The ordinary range is bounded by the
actual fixed points; the reflected range by the whole physical population. -/
def ownerJointOrders {U : Type} (vertices : FiniteListing U) (action : LabelIso U U) (exchange : Bool) : List Nat :=
  if exchange then (electionSPReversingPositiveJointOrderListing vertices).elements.map (fun order => order.val.val)
  else (electionSPOrdinaryPositiveJointOrderListing vertices action).elements.map (fun order => order.val.val)

/-- Full S operator from joint tuples and actual owners only. -/
def ownerJointSeriesOperator (machine : NetworkRecognizer) (gamma : NetworkLookup machine)
    (profile : NumericCycleProfile) (exchange : Bool) (target : machine.State) : Nat :=
  ((ownerJointOrders (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile) exchange).map
    (fun count => ownerJointCoefficient machine gamma (numericCycleProfileVertexListing profile)
      (numericCycleProfilePermutation profile) exchange count target)).sum

/-- The guarded version reads only strictly smaller mass layers. -/
def ownerJointGuardedSeries (machine : NetworkRecognizer) (profile : NumericCycleProfile)
    (gamma : NetworkStrictLookup machine (numericCycleProfileWeight profile))
    (exchange : Bool) (target : machine.State) : Nat :=
  ownerJointSeriesOperator machine (networkExtendStrict machine (numericCycleProfileWeight profile) gamma)
    profile exchange target

end ReducibleFlow.Statement
