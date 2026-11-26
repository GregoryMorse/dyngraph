module
public import CycleStockModels
public import CardinalCycleModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- The full eight-equation system in a finite coefficient space. -/
def CycleStockEquations (bound : Nat) (o : CycleStockOperands) : Prop :=
  o.forest=stockSet bound o.tree ∧
  o.cone=stockMul bound (stockAtom [1] 1) (stockAdd bound
    [stockScale bound 2 o.forest,stockScale bound (-1) (stockAtom [] 1)]) ∧
  o.child=stockAdd bound [stockScale bound 2 o.forest,
    stockScale bound (-1) (stockAtom [] 1),stockScale bound (-1) o.tree] ∧
  o.tree=stockMul bound o.cone o.child ∧
  o.marked=stockAdd bound [o.cone,stockScale bound 2
    (stockMul bound (stockMul bound (stockMul bound (stockAtom [1] 1) o.marked) o.child) o.forest)] ∧
  o.phi=stockAdd bound [o.forest,stockMul bound (stockMul bound o.marked o.child) o.forest] ∧
  o.block=stockMul bound (stockAtom [1] 1) (stockCompose bound o.phi o.block) ∧
  o.rooted=stockCompose bound o.forest o.block

def stockRootedCoefficient (bound : Nat) (profile : NumericCycleProfile) : Rat :=
  (stockOperands bound).rooted (unrestrictedCycleProfileWord profile)

/-- Every equation, every finite action and the original zero/overflow
coefficient law. The producer is the explicit finite stock computation. -/
structure StockCardinalCycleSpecification : Prop where
  equations : ∀ bound, CycleStockEquations bound (stockOperands bound)
  normalization : CardinalInventoryLaw (fun action profile => ∀ bound,
    stockRootedCoefficient bound profile=if numericCycleProfileWeight profile≤bound then
      mkRat (cRootedPopulation action : Int) (numericCycleCentralizerFactor profile) else 0)

end ReducibleFlow.Statement
