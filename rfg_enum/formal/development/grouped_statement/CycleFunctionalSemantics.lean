module
public import CycleFunctionalIteration

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- The full eight-equation cycle-index system, including its signed
virtual species. Equality means equality of every rational observation. -/
def CycleFunctionalEquations (bound : Nat) (o : CycleFunctionalOperands) : Prop :=
  o.forest = cSet bound o.tree ∧
  o.cone = cMul bound cX (cAdd bound [cScale bound 2 o.forest, cScale bound (-1) cOne]) ∧
  o.child = cAdd bound [cScale bound 2 o.forest, cScale bound (-1) cOne, cScale bound (-1) o.tree] ∧
  o.tree = cMul bound o.cone o.child ∧
  o.marked = cAdd bound [o.cone,
    cScale bound 2 (cMul bound (cMul bound (cMul bound cX o.marked) o.child) o.forest)] ∧
  o.phi = cAdd bound [o.forest, cMul bound (cMul bound o.marked o.child) o.forest] ∧
  o.block = cMul bound cX (cCompose bound o.phi o.block) ∧
  o.rooted = cCompose bound o.forest o.block

/-- Extract one power-sum monomial from the completely specified producer. -/
def cRootedCoefficient (bound : Nat) (profile : NumericCycleProfile) : Rat :=
  (cOperands bound).rooted (fun word => if word = unrestrictedCycleProfileWord profile then 1 else 0)

/-- A fixed distinguished vertex lies outside the private permutation.
All original graph edges and every-root reducibility predicates are retained. -/
def cRootedPopulation {V : Type} (action : LabelIso V V) : Nat :=
  Nat.card {graph : RootSubsetGraph (Option V) (fun _ => True) //
    PermutationInvariant (protectedOptionLabels action) graph.val}

/-- Closed finite production, exact physical normalization and consistency
at every containing cutoff, not just a finite numerical prefix. -/
structure CycleFunctionalSpecification : Prop where
  equations : ∀ bound, CycleFunctionalEquations bound (cOperands bound)
  normalization : ∀ (V : Type) (vertices : FiniteListing V) (action : LabelIso V V)
    (profile : NumericCycleProfile), PermutationOrbitInventory vertices action = profile.multiplicity →
    ∀ bound, cRootedCoefficient bound profile =
      if numericCycleProfileWeight profile ≤ bound
      then mkRat (cRootedPopulation action : Int) (numericCycleCentralizerFactor profile) else 0
  compatible : ∀ first last profile, numericCycleProfileWeight profile ≤ first →
    numericCycleProfileWeight profile ≤ last →
    cRootedCoefficient first profile = cRootedCoefficient last profile

end ReducibleFlow.Statement
