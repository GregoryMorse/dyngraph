module
public import CardinalCycleModels
public import OrdinaryPrimitiveModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
attribute [local instance] cycle_partition_finite

/-- The closed eleven-class block/tree producer at the exact word mass,
with full centralizer cancellation. The empty carrier has one graph;
nonpositive lengths have the original explicit zero extension. -/
def bareEveryWordFraction (word : List Nat) : Rat :=
  if positive : ∀ d ∈ word, 0<d then
    let profile := standaloneUnlabeledWordProfile word positive
    if numericCycleProfileWeight profile=0 then 1 else
      blockTreeIndex bareCompleteBlock (numericCycleProfileWeight profile)
        (fun key => if key=unrestrictedCycleProfileWord profile then 1 else 0) *
          (numericCycleCentralizerFactor profile : Rat)
  else 0

/-- Integer extraction is exact: the following contract proves denominator
one on every input, not just on the valid nonempty words. -/
def bareEveryWordCount (word : List Nat) : Int := (bareEveryWordFraction word).num

/-- Both arithmetic primitives are closed: the ordinary six-table producer
and the eleven-class unpointed producer. No graph count is an operand. -/
def bareEveryElectionFixed (word : List Nat) : Int :=
  electionFixedFunctional cOrdinaryPrimitive bareEveryWordCount word

/-- Exact conjugacy-class numerator, with one independent loop bit per
permutation cycle when requested, including the empty carrier. -/
def bareEveryElectionNumerator (loops : Bool) (n : Nat) : Int :=
  populationSum (fun parts : CyclePartition n =>
    let profile := cyclePartitionNumericProfile n parts
    ((arithmeticCycleClassWeight profile *
      2^(if loops then (unrestrictedCycleProfileWord profile).length else 0) : Nat) : Int) *
      bareEveryElectionFixed (unrestrictedCycleProfileWord profile))

/-- All-word exactness, both loop policies, and the actual fixed-graph and
isomorphism-class populations. Counts appear only as semantic conclusions. -/
structure BareEveryElectionSpecification : Prop where
  integral : ∀ word, (bareEveryWordFraction word).den=1
  primitive : ∀ word, bareEveryWordCount word=electionValidPrimitive .every word
  ordinary : ∀ period word, cOrdinaryPrimitive period word=electionOrdinaryPrimitive period word
  fixed : ∀ (V : Type) [Finite V] (action : LabelIso V V),
    bareEveryElectionFixed (unrestrictedCycleProfileWord (orbitProfile action))=
      (Nat.card (FixedElectionGraph .every action) : Int)
  classes : ∀ n loops, bareEveryElectionNumerator loops n=
    ((electionPhysicalOrbitNumber .every loops n*n.factorial : Nat) : Int)

end ReducibleFlow.Statement
