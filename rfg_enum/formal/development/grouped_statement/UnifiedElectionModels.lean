module
public import RecurrencePortLinks

/-! One mode-indexed producer contract for the two election families.
The branch-specific Gamma and integrality conclusions remain explicit. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
attribute [local instance] cycle_partition_finite

def electionPrimitiveCompiler : ElectionMode → List Nat → Int
  | .some => compiledSomePrimitive
  | .every => bareEveryWordCount

def electionModeFixed (mode : ElectionMode) (word : List Nat) : Int :=
  electionFixedFunctional cOrdinaryPrimitive (electionPrimitiveCompiler mode) word

def electionModeNumerator (mode : ElectionMode) (loops : Bool) (n : Nat) : Int :=
  populationSum (fun parts : CyclePartition n =>
    let profile := cyclePartitionNumericProfile n parts
    ((arithmeticCycleClassWeight profile *
      2^(if loops then (unrestrictedCycleProfileWord profile).length else 0) : Nat) : Int) *
      electionModeFixed mode (unrestrictedCycleProfileWord profile))

structure UnifiedElectionProducerSpecification : Prop where
  gamma : ∀ word, GammaWordValid word → gammaCompiler word = gammaNumericCensus word
  integral : ∀ word, (bareEveryWordFraction word).den = 1
  primitive : ∀ mode word, electionPrimitiveCompiler mode word = electionValidPrimitive mode word
  ordinary : ∀ period word, cOrdinaryPrimitive period word = electionOrdinaryPrimitive period word
  fixed : ∀ mode (V : Type) [Finite V] (action : LabelIso V V),
    electionModeFixed mode (unrestrictedCycleProfileWord (orbitProfile action)) =
      (Nat.card (FixedElectionGraph mode action) : Int)
  classes : ∀ mode n loops, electionModeNumerator mode loops n =
    ((electionPhysicalOrbitNumber mode loops n * n.factorial : Nat) : Int)

end ReducibleFlow.Statement
