module
public import UnpointedFunctionalModels
public import OrdinaryPrimitiveModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
attribute [local instance] cycle_partition_finite

/-- All-word scalar adapter for the unpointed cycle index. The empty carrier
has one graph; a positive nonempty word uses the proved producer at its exact
mass and cancels the complete centralizer. Nonpositive lengths are rejected. -/
def cUnpointedWordFraction (word : List Nat) : Rat :=
  if positive : ∀ d ∈ word, 0 < d then
    let profile := standaloneUnlabeledWordProfile word positive
    if numericCycleProfileWeight profile = 0 then 1 else
      cUnpointedCoefficient (numericCycleProfileWeight profile) profile *
        (numericCycleCentralizerFactor profile : Rat)
  else 0

/-- Exact integer extraction, justified below by denominator one. This is
not a floating-point approximation or a rounded feasibility test. -/
def cUnpointedWordCount (word : List Nat) : Int := (cUnpointedWordFraction word).num

/-- The two-colour every-election assembly now consumes the actual closed
unpointed producer rather than a physical graph-count primitive. -/
def cEveryElectionFixed (word : List Nat) : Int :=
  electionFixedFunctional cOrdinaryPrimitive cUnpointedWordCount word

/-- Complete conjugacy-class sum for the chosen loop policy. Both
primitives are now concrete producers; the only graph populations occur
in the semantic conclusions, not in this arithmetic. -/
def cEveryElectionNumerator (loops : Bool) (n : Nat) : Int :=
  populationSum (fun parts : CyclePartition n =>
    let profile := cyclePartitionNumericProfile n parts
    ((arithmeticCycleClassWeight profile *
      2^(if loops then (unrestrictedCycleProfileWord profile).length else 0) : Nat) : Int) *
      cEveryElectionFixed (unrestrictedCycleProfileWord profile))

/-- Producer-to-population joins, with all input words, both loop policies
and the empty carrier retained. This does not assert a small-state bound. -/
structure CompiledEveryElectionSpecification : Prop where
  integral : ∀ word, (cUnpointedWordFraction word).den = 1
  primitive : ∀ word, cUnpointedWordCount word = electionValidPrimitive .every word
  ordinary : ∀ period word, cOrdinaryPrimitive period word = electionOrdinaryPrimitive period word
  fixed : ∀ (V : Type) [Finite V] (action : LabelIso V V),
    cEveryElectionFixed (unrestrictedCycleProfileWord (orbitProfile action)) =
      (Nat.card (FixedElectionGraph .every action) : Int)
  classes : ∀ n loops, cEveryElectionNumerator loops n =
    ((electionPhysicalOrbitNumber .every loops n * n.factorial : Nat) : Int)

end ReducibleFlow.Statement
