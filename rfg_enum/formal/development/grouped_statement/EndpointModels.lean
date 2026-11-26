module
public import OrbitPackages
public import NumericPointedCoReachNativeSum
public import OeisPointedExitOrbitBurnside
public import OeisLoopySourceSinkBurnside

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- The reachable callback is the same compiled table used by the rooted sum. -/
def compiledReachNat (a p o : NumericCycleProfile) : Nat :=
  (compiledCycleTable (.reachable a p o)).toNat

/-- The two exit updates differ only by whether the real exit is retained
inside the selected co-reaching part. Both finite convolution bodies are
expanded in the independent statement. -/
def coTransition (pointed : Bool)
    (previous : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (a p o : NumericCycleProfile) : Nat :=
  if pointed then pointedCoreachProfileTransitionCell previous compiledReachNat a p o
  else coreachSinkProfileTransitionCell previous compiledReachNat a p o

/-- Zero-seeded recursion in the number of private vertices, never the
potentially growing feeder pool. The exit is not a private vertex. -/
def coRun (pointed : Bool) (fuel : Nat) :
    NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat :=
  Nat.rec (fun _ _ _ => 0) (fun _ previous => coTransition pointed previous) fuel

def compiledCo (pointed : Bool) (a p o : NumericCycleProfile) : Nat :=
  coRun pointed (cycleMass p+1) a p o

/-- In the pointed table, the allowed output mass includes the fixed exit. -/
def compiledCoSum (pointed : Bool) (a p : NumericCycleProfile) : Nat :=
  ((arithmeticNumericInventoryProfiles (cycleMass (if pointed then numericRootPoolProfile p else p))).map
    (compiledCo pointed a p)).sum

/-- The empty middle has exactly one forced source-to-sink edge. For a
nonempty middle that direct edge is a free bit, giving the factor two. -/
def compiledEndpointFixed (pointed loops : Bool) (p : NumericCycleProfile) : Nat :=
  (if pointed then
    ((compiledCycleTable (.header (numericRootPoolProfile p)))+
      ((numericCycleVectorArithmeticListing p).elements.map (fun selected =>
        numericCycleSelectionBinomial p selected *
          (compiledCycleTable (.header (numericCycleSelectedProfile p selected)) *
            (compiledCoSum true (numericRootPoolProfile (numericCycleSelectedProfile p selected))
              (numericCycleRemainderProfile p selected) : Int)))).sum).toNat
   else if cycleMass p=0 then 1 else 2*compiledCoSum false unitPoolNumericProfile p) *
  (if loops then 2^(cycleCount p+(if pointed then 2 else 0)) else 1)

/-- Both distinguished endpoints are excluded from the partition mass. -/
def compiledEndpointNumerator (pointed loops : Bool) (n : Nat) : Nat :=
  ((arithmeticPartitionVectors n n).map (fun vector =>
    let p := arithmeticPartitionNumericProfile n vector
    arithmeticCycleClassWeight p * compiledEndpointFixed pointed loops p)).sum

/-- Endpoint-preserving isomorphism classes of the literal graph families. -/
def endpointPredicate {V : Type} (pointed loops : Bool) (h t : V) : (V → V → Prop) → Prop :=
  if pointed then
    if loops then RootedExit h t else fun E => Loopless E ∧ RootedExit h t E
  else if loops then RootedSourceSink h t else fun E => Loopless E ∧ RootedSourceSink h t E

def endpointOrbitCount (pointed loops : Bool) (n : Nat) (h t : Fin n) : Nat :=
  Nat.card (Quotient (rootExitFamilySetoid h t (endpointPredicate pointed loops h t)))

end ReducibleFlow.Statement
