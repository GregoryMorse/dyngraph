module
public import ProfileEnginePublication
public import OeisSourceStrongOrbitBurnside

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Entry-preserving families; only the rooted case permits diagonal edges. -/
inductive CycleFamily where
  | rooted (loops : Bool)
  | source
  | strong

/-- The ordinary graph predicates, not predicates defined by their counts. -/
def cycleFamilyPredicate {V : Type} (kind : CycleFamily) (h : V) : (V → V → Prop) → Prop
  | E => match kind with
    | .rooted false => Loopless E ∧ RootedReducible h E
    | .rooted true => RootedReducible h E
    | .source => Loopless E ∧ RootedSource h E
    | .strong => Strong E ∧ Loopless E ∧ T1T2Collapse E h

/-- Unlabeled means quotient by graph isomorphisms fixing the specified entry. -/
def cycleOrbitCount (kind : CycleFamily) (n : Nat) (h : Fin n) : Nat :=
  Nat.card (Quotient (rootedFamilySetoid h (cycleFamilyPredicate kind h)))

/-- Sum all permitted output inventories of the same compiled reachable table. -/
def compiledCycleReach (pools vertices : NumericCycleProfile) : Int :=
  arithmeticProfileInventorySum (cycleMass vertices)
    (fun output => compiledCycleTable (.reachable pools vertices output))

/-- The root's strong region is selected by a bounded cycle vector. Its
complement is reached from the root plus that selected region. -/
def compiledCycleRooted (p : NumericCycleProfile) : Int :=
  ((numericCycleVectorArithmeticListing p).elements.map (fun selected =>
    numericCycleSelectionBinomial p selected *
      compiledCycleTable (.header (numericCycleSelectedProfile p selected)) *
      compiledCycleReach (numericRootPoolProfile (numericCycleSelectedProfile p selected))
        (numericCycleRemainderProfile p selected))).sum

/-- Fixed-graph counts computed entirely from the six-table arithmetic core.
For rooted graphs the optional diagonal is constant on each permutation cycle. -/
def compiledCycleFixed (kind : CycleFamily) (p : NumericCycleProfile) : Nat :=
  match kind with
  | .rooted loops => (compiledCycleRooted p).toNat *
      (if loops then 2^(cycleCount p+1) else 1)
  | .source => (compiledCycleReach unitPoolNumericProfile p).toNat
  | .strong => (compiledCycleTable (.header p)).toNat

/-- Literal integer-partition Burnside numerator. Class weight is
mass! / product_i(m_i! i^m_i), with no permutation enumeration. -/
def compiledCycleNumerator (kind : CycleFamily) (n : Nat) : Nat :=
  ((arithmeticPartitionVectors n n).map (fun vector =>
    let p := arithmeticPartitionNumericProfile n vector
    arithmeticCycleClassWeight p * compiledCycleFixed kind p)).sum

end ReducibleFlow.Statement
