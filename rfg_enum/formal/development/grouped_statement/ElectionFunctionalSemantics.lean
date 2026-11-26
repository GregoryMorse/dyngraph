module
public import ElectionFunctionalModeBridges
public import InventoryFiniteSums

/-! Literal physical primitives and counted election populations. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
attribute [local instance] gamma_label_iso_finite
attribute [local instance] cycle_partition_finite

/-- Unpointed strong return graphs with some/every valid root, fixed by
the supplied action. The two cases retain their distinct graph predicates. -/
def electionStrongPhysical {V : Type} (mode : ElectionMode) (action : LabelIso V V) : Nat :=
  ElectionMode.casesOn (motive := fun _ => Nat) mode
    (Nat.card (GammaFixedGraph action))
    (Nat.card {graph : RootSubsetGraph V (fun _ => True) // PermutationInvariant action graph.val})

/-- Ordinary component-orbit content: phase times the actual graph/header
incidence population. A header must be fixed by the return permutation. -/
def electionOrdinaryPrimitive (period : Nat) (word : List Nat) : Int :=
  if positive : ∀ d ∈ word, 0 < d then
    ((period^(word.length-1) * Nat.card (PointedEquivariantRegion
      (numericCycleProfilePermutation (standaloneUnlabeledWordProfile word positive)))) : Nat)
  else 0

/-- Full unpointed physical return-graph count, with zero outside positive words. -/
def electionValidPrimitive (mode : ElectionMode) (word : List Nat) : Int :=
  if positive : ∀ d ∈ word, 0 < d then
    (electionStrongPhysical mode
      (numericCycleProfilePermutation (standaloneUnlabeledWordProfile word positive)) : Int)
  else 0

/-- The dictionary-free fixed evaluator uses these fixed physical primitives,
not free functions. Their separate header/Gamma/all-valid recurrence packages
give the arithmetic producers used when this assembly is closed. -/
def electionPhysicalFixed (mode : ElectionMode) (word : List Nat) : Int :=
  electionFixedFunctional electionOrdinaryPrimitive (electionValidPrimitive mode) word

/-- One term per integer partition, with its exact conjugacy-class weight.
Allowing loops adds one independent bit per permutation cycle. -/
def electionFunctionalNumerator (mode : ElectionMode) (loops : Bool) (n : Nat) : Int :=
  populationSum (fun partition : CyclePartition n =>
    let profile := cyclePartitionNumericProfile n partition
    ((arithmeticCycleClassWeight profile *
      2^(if loops then (unrestrictedCycleProfileWord profile).length else 0) : Nat) : Int) *
      electionPhysicalFixed mode (unrestrictedCycleProfileWord profile))

/-- Ordinary unlabelled graph-isomorphism classes for the chosen loop policy. -/
def electionPhysicalOrbitNumber (mode : ElectionMode) (loops : Bool) (n : Nat) : Nat :=
  if loops then Nat.card (ElectionModeOriginalUnlabeledLoopedGraphs mode (Fin n))
  else Nat.card (ElectionModeOriginalUnlabeledGraphs mode (Fin n))

/-- Exact fixed-graph and unlabelled orbit counts, including the empty carrier. -/
structure ElectionFunctionalSpecification : Prop where
  fixed : ∀ (V : Type) [Finite V] (vertices : FiniteListing V) (action : LabelIso V V) (mode : ElectionMode),
    electionPhysicalFixed mode (unrestrictedCycleProfileWord (actualPermutationNumericProfile vertices action)) =
      (Nat.card (FixedElectionGraph mode action) : Int)
  burnside : ∀ (n : Nat) (mode : ElectionMode),
    populationSum (fun action : LabelIso (Fin n) (Fin n) =>
      electionPhysicalFixed mode (unrestrictedCycleProfileWord
        (actualPermutationNumericProfile (finListing n) action))) =
      ((Nat.card (ElectionModeOriginalUnlabeledGraphs mode (Fin n)) * n.factorial : Nat) : Int)
  classes : ∀ (n : Nat) (mode : ElectionMode) (loops : Bool),
    electionFunctionalNumerator mode loops n =
      ((electionPhysicalOrbitNumber mode loops n * n.factorial : Nat) : Int)

end ReducibleFlow.Statement
