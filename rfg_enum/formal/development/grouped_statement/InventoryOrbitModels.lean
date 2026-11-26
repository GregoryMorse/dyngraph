module
public import InventoryAlgebraPackages
public import OrbitPackages

/-! Burnside assembly using the same shared integer-partition algebra.
The canonical partition population is mathematical, not a second graph scan. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
attribute [local instance] cycle_partition_finite

/-- Sum once over each integer partition of the specified vertex mass. -/
def cyclePartitionSum (n : Nat) (weight : NumericCycleProfile → Nat) : Nat :=
  populationSum (fun parts : CyclePartition n => weight (cyclePartitionNumericProfile n parts))

/-- Reachability with unrestricted output inventory uses the same six-table result. -/
def inventoryReachSum (pools vertices : NumericCycleProfile) : Int :=
  partitionInventorySum (cycleMass vertices) (fun o => inventoryTable (.reachable pools vertices o))

/-- Select the root's strong region and then reach its complementary private cycles. -/
def inventoryRooted (p : NumericCycleProfile) : Int :=
  cycleSplit p (fun selected rest => inventoryTable (.header selected) *
    inventoryReachSum (numericRootPoolProfile selected) rest)

/-- Fixed graphs for the four entry-preserving families and their loop policies. -/
def inventoryFixed (kind : CycleFamily) (p : NumericCycleProfile) : Nat :=
  match kind with
  | .rooted loops => (inventoryRooted p).toNat * (if loops then 2^(cycleCount p+1) else 1)
  | .source => (inventoryReachSum unitPoolNumericProfile p).toNat
  | .strong => (inventoryTable (.header p)).toNat

/-- The partition-class Burnside numerator, with exact permutation-class weights. -/
def inventoryNumerator (kind : CycleFamily) (n : Nat) : Nat :=
  cyclePartitionSum n (fun p => arithmeticCycleClassWeight p * inventoryFixed kind p)

end ReducibleFlow.Statement
