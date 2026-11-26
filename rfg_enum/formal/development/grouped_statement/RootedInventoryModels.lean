module
public import InventoryAlgebraPackages
public import EndpointPackages

/-! Shared finite inventory algebra for all rooted Burnside families.
The six-table and two endpoint recurrences use the same convolution and
cycle-selection operators, rather than separate list/storage encodings. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
attribute [local instance] cycle_partition_finite

/-- The original mass/stage rank, via the primitive address eliminator.
Its definition has no source-file-local pattern-matcher identity. -/
def censusRank : CycleAddress → Nat :=
  CycleAddress.rec (motive := fun _ => Nat)
    (fun p _ => 6*cycleMass p) (fun p _ => 6*cycleMass p+1)
    (fun p q _ => 6*(cycleMass p+cycleMass q)+2)
    (fun _ p _ => 6*cycleMass p+3)
    (fun p q _ => 6*(cycleMass p+cycleMass q)+4) (fun p => 6*cycleMass p+5)

/-- Same zero-seeded finite evaluator, with the explicit stable rank. -/
def censusTable (address : CycleAddress) : Int := inventoryRun (censusRank address+1) address

/-- Complete reachable output inventory, from the closed six-table program. -/
def censusReach (pools vertices : NumericCycleProfile) : Int :=
  partitionInventorySum (cycleMass vertices) (fun output => censusTable (.reachable pools vertices output))

/-- Choose the root's strong region and reach the entire remaining carrier. -/
def censusRooted (p : NumericCycleProfile) : Int :=
  cycleSplit p (fun selected rest => censusTable (.header selected) *
    censusReach (numericRootPoolProfile selected) rest)

/-- All four entry-preserving fixed-graph families, with optional root loops. -/
def censusFixed (kind : CycleFamily) (p : NumericCycleProfile) : Nat :=
  match kind with
  | .rooted loops => (censusRooted p).toNat * (if loops then 2^(cycleCount p+1) else 1)
  | .source => (censusReach unitPoolNumericProfile p).toNat
  | .strong => (censusTable (.header p)).toNat

/-- Full integer-partition Burnside numerator with literal centralizer weight. -/
def censusNumerator (kind : CycleFamily) (n : Nat) : Nat :=
  populationSum (fun parts : CyclePartition n =>
    let profile := cyclePartitionNumericProfile n parts
    arithmeticCycleClassWeight profile * censusFixed kind profile)

def censusReachNat (a p o : NumericCycleProfile) : Nat :=
  (censusTable (.reachable a p o)).toNat

/-- Both co-reaching recurrences. The real exit is included in the output
pool precisely in the pointed case. Only proper complements contribute. -/
def censusCoStep (pointed : Bool)
    (previous : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (a p output : NumericCycleProfile) : Nat :=
  let initial : Int := if pointed then censusReachNat a (numericRootPoolProfile p) output
    else (2^numericCycleProfileCycleCount p : Nat) * (censusReachNat a p output : Int)
  (initial - cycleSplit p (fun selected rest =>
    if numericCycleProfileWeight rest=0 then 0 else
      let pool := if pointed then numericRootPoolProfile selected else selected
      inventoryConvolution (numericCycleProfileWeight pool) (numericCycleProfileWeight rest)
        (fun left => previous a selected left)
        (fun right => censusReachNat (numericCycleProfileSum a pool) rest right)
        (fun left right => inventoryMatch output left right 1))).toNat

/-- Both endpoint tables are closed zero-seeded finite iterations. -/
def censusCoRun (pointed : Bool) (fuel : Nat) :
    NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat :=
  Nat.rec (fun _ _ _ => 0) (fun _ previous => censusCoStep pointed previous) fuel

def censusCo (pointed : Bool) (a p o : NumericCycleProfile) : Nat :=
  censusCoRun pointed (cycleMass p+1) a p o

/-- The entire permitted output mass, including the retained real exit. -/
def censusCoSum (pointed : Bool) (a p : NumericCycleProfile) : Nat :=
  (partitionInventorySum (cycleMass (if pointed then numericRootPoolProfile p else p))
    (fun output => (censusCo pointed a p output : Int))).toNat

/-- Empty-middle source/sink has one forced edge; a nonempty middle has
two choices for the direct edge. The pointed exit is retained throughout. -/
def censusEndpointFixed (pointed loops : Bool) (p : NumericCycleProfile) : Nat :=
  (if pointed then
    (censusTable (.header (numericRootPoolProfile p)) +
      cycleSplit p (fun selected rest => censusTable (.header selected) *
        (censusCoSum true (numericRootPoolProfile selected) rest : Int))).toNat
   else if cycleMass p=0 then 1 else 2*censusCoSum false unitPoolNumericProfile p) *
    (if loops then 2^(cycleCount p+(if pointed then 2 else 0)) else 1)

/-- Both distinguished endpoints are omitted from the partition mass. -/
def censusEndpointNumerator (pointed loops : Bool) (n : Nat) : Nat :=
  populationSum (fun parts : CyclePartition n =>
    let profile := cyclePartitionNumericProfile n parts
    arithmeticCycleClassWeight profile * censusEndpointFixed pointed loops profile)

/-- The same physical graph and quotient counts as the full rooted
specification, now using one shared finite inventory algebra. -/
structure RootedInventorySpecification : Prop where
  fixed : ∀ address, inventoryTransition censusTable address=censusTable address
  unique : ∀ values : CycleAddress → Int,
    (∀ address, inventoryTransition values address=values address) → values=censusTable
  header : ∀ p, censusTable (.header p)=(cycleFixedStrong p : Int)
  classes : ∀ kind n (h : Fin n), cycleOrbitCount kind n h=censusNumerator kind (n-1)/(n-1).factorial
  divisible : ∀ kind n, n.factorial ∣ censusNumerator kind n
  endpoints : ∀ pointed loops n (h t : Fin n), t≠h →
    censusEndpointNumerator pointed loops (n-2)=endpointOrbitCount pointed loops n h t*(n-2).factorial
  endpointClasses : ∀ pointed loops n (h t : Fin n), t≠h →
    endpointOrbitCount pointed loops n h t=censusEndpointNumerator pointed loops (n-2)/(n-2).factorial

end ReducibleFlow.Statement
