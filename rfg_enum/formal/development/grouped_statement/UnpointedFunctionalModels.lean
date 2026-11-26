module
public import RMTPartitionModels

/-! The complete unpointed construction in the shared cycle-functional
algebra. The RMT backend is an actual closed finite producer, not a supplied
block-count oracle. Its full statement dependency closure must be retained
or replaced by proved mathematical operators before release. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- The complete signed R/M/RM block index, using the same ordinary finite
partition sum for all components. No dictionary or physical graph census
occurs in this assembly operator. -/
def cRMTBlock (bound : Nat) : CycleFunctional := cPartitionRMTBlock bound

/-- Remove one fixed vertex, with its exact occurrence multiplicity and
private-degree cutoff. This is differentiation in the first power sum. -/
def cPoint (bound : Nat) (stock : CycleFunctional) : CycleFunctional := fun observe =>
  stock (fun word => if (word.erase 1).sum ≤ bound then
    (word.count 1 : Rat) * observe (sortedMassList (word.erase 1)) else 0)

/-- The ordinary column and its genuine one-fixed-vertex derivative come
from the same complete block producer, at the required containing order. -/
def cBlockBody (pointed : Bool) (bound : Nat) : CycleFunctional :=
  Bool.casesOn pointed (cRMTBlock bound) (cPoint bound (cRMTBlock (bound+1)))

/-- The uncompressed rooted block-tree step, not the eleven-state hypothesis. -/
def cUnpointedRootStep (bound : Nat) (rooted : CycleFunctional) : CycleFunctional :=
  cMul bound cX (cSet bound (cCompose bound (cBlockBody true bound) rooted))

/-- N+1 iterations from zero construct the whole rooted articulation stock. -/
def cUnpointedRoot (bound : Nat) : CycleFunctional :=
  cIterate (cUnpointedRootStep bound) (bound+1)

/-- Independent rooted articulation stock from the already proved eight
equations: the retained physical root contributes one unit power sum. -/
def cArticulation (bound : Nat) : CycleFunctional :=
  cMul bound cX (cOperands (bound-1)).rooted

/-- Block-tree dissymmetry, with both columns of the same RMT backend and
the actual finite rooted iteration: rooted + block - incidence. -/
def cUnpointedIndex (bound : Nat) : CycleFunctional :=
  let root := cUnpointedRoot bound
  let blocks := cCompose bound (cBlockBody false bound) root
  let pointed := cCompose bound (cBlockBody true bound) root
  cAdd bound [root, blocks, cScale bound (-1) (cMul bound root pointed)]

/-- Literal substitution p1=0, not deletion of every Adams input. -/
def cKillFirst (stock : CycleFunctional) : CycleFunctional := fun observe =>
  stock (fun word => if 1 ∈ word then 0 else observe word)

/-- One-pass B(0,X2,X3,...) with all genuine p_d psi_d(R) inputs retained. -/
def cDerangementIndex (bound : Nat) : CycleFunctional :=
  cCompose bound (cKillFirst (cRMTBlock bound)) (cArticulation bound)

/-- Extract one complete cycle type, including its repeated cycles. -/
def cUnpointedCoefficient (bound : Nat) (profile : NumericCycleProfile) : Rat :=
  cUnpointedIndex bound (fun word => if word = unrestrictedCycleProfileWord profile then 1 else 0)

/-- The literal physical all-root strong graph population fixed by the
canonical permutation, with no distinguished extra vertex. -/
def cUnpointedFixed (profile : NumericCycleProfile) : Nat :=
  Nat.card {graph : RootSubsetGraph (NumericCycleProfileVertex profile) (fun _ => True) //
    PermutationInvariant (numericCycleProfilePermutation profile) graph.val}

/-- Full producer, all positive cycle types, containing-cutoff invariance
and the one-pass fixed-point-free specialization. Empty order is not
silently identified with a nonempty strongly connected graph. -/
structure UnpointedFunctionalSpecification : Prop where
  convergence : ∀ bound, cUnpointedRoot bound = cArticulation bound
  coefficient : ∀ bound profile, 0 < numericCycleProfileWeight profile →
    numericCycleProfileWeight profile ≤ bound → cUnpointedCoefficient bound profile =
      mkRat (cUnpointedFixed profile : Int) (numericCycleCentralizerFactor profile)
  compatible : ∀ first last profile, 0 < numericCycleProfileWeight profile →
    numericCycleProfileWeight profile ≤ first → numericCycleProfileWeight profile ≤ last →
      cUnpointedCoefficient first profile = cUnpointedCoefficient last profile
  specialization : ∀ bound, cDerangementIndex bound = cKillFirst (cUnpointedIndex bound)
  derangement : ∀ bound profile, 0 < numericCycleProfileWeight profile →
    numericCycleProfileWeight profile ≤ bound → profile.multiplicity 1 = 0 →
      cDerangementIndex bound (fun word =>
        if word = unrestrictedCycleProfileWord profile then 1 else 0) =
      mkRat (cUnpointedFixed profile : Int) (numericCycleCentralizerFactor profile)

end ReducibleFlow.Statement
