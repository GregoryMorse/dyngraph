module
public import InventoryOrbitPackages
public import EndpointPackages

/-! One co-reaching convolution covers both fixed endpoint conventions. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Aggregate the natural coefficients over all output masses up to a bound. -/
def partitionNatSum (bound : Nat) (weight : NumericCycleProfile → Nat) : Nat :=
  ((List.range (bound+1)).map (fun size => cyclePartitionSum size weight)).sum

/-- A retained real exit contributes its extra fixed cycle to the feeder port. -/
def inventoryExitPort (pointed : Bool) (p : NumericCycleProfile) : NumericCycleProfile :=
  if pointed then numericRootPoolProfile p else p

/-- Proper-complement subtraction, with the same convolution in both exit cases. -/
def inventoryCoUpdate (pointed : Bool)
    (previous reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (pools p output : NumericCycleProfile) : Nat :=
  ((if pointed then (reachable pools (numericRootPoolProfile p) output : Int)
    else (2^numericCycleProfileCycleCount p : Nat) * (reachable pools p output : Int)) -
    cycleSplit p (fun selected rest =>
      if numericCycleProfileWeight rest = 0 then 0 else
        inventoryConvolution (numericCycleProfileWeight (inventoryExitPort pointed selected))
          (numericCycleProfileWeight rest)
          (fun l => previous pools selected l)
          (fun r => reachable (numericCycleProfileSum pools (inventoryExitPort pointed selected)) rest r)
          (fun l r => properInventoryMatch (numericCycleProfileWeight rest) output l r 1))).toNat

/-- Zero-seeded co-reaching rounds reuse the very same reachable table. -/
def inventoryCoRun (pointed : Bool) (fuel : Nat) :
    NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat :=
  Nat.rec (fun _ _ _ => 0) (fun _ previous => inventoryCoUpdate pointed previous
    (fun a p o => (inventoryTable (.reachable a p o)).toNat)) fuel

def inventoryCo (pointed : Bool) (a p o : NumericCycleProfile) : Nat :=
  inventoryCoRun pointed (cycleMass p+1) a p o

def inventoryCoSum (pointed : Bool) (a p : NumericCycleProfile) : Nat :=
  partitionNatSum (cycleMass (inventoryExitPort pointed p)) (inventoryCo pointed a p)

/-- The two-vertex boundary retains its forced edge; diagonal choices are explicit. -/
def inventoryEndpointFixed (pointed loops : Bool) (p : NumericCycleProfile) : Nat :=
  (if pointed then
    (inventoryTable (.header (numericRootPoolProfile p)) +
      cycleSplit p (fun selected rest => inventoryTable (.header selected) *
        (inventoryCoSum true (numericRootPoolProfile selected) rest : Int))).toNat
   else if cycleMass p=0 then 1 else 2*inventoryCoSum false unitPoolNumericProfile p) *
  (if loops then 2^(cycleCount p+(if pointed then 2 else 0)) else 1)

def inventoryEndpointNumerator (pointed loops : Bool) (n : Nat) : Nat :=
  cyclePartitionSum n (fun p => arithmeticCycleClassWeight p * inventoryEndpointFixed pointed loops p)

end ReducibleFlow.Statement
