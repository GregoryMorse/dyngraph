module
public import CycleStockSpecificationModels

/-! An independent arithmetic characterization with no evaluator holes.
Every producer quantified below is constrained by the full explicit system;
existence and uniqueness are themselves part of the principal statement. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

def CompleteStockSystem (bound : Nat) (o : CycleStockOperands) : Prop :=
  CycleStockEquations bound o ∧
    o.product=stockMul bound (stockMul bound o.marked o.child) o.forest

structure CharacterizedCardinalCycleSpecification : Prop where
  uniqueSolution : ∀ bound, ∃! o : CycleStockOperands, CompleteStockSystem bound o
  normalization : ∀ producer : Nat → CycleStockOperands,
    (∀ bound, CompleteStockSystem bound (producer bound)) →
      CardinalInventoryLaw (fun action profile => ∀ bound,
        (producer bound).rooted (unrestrictedCycleProfileWord profile)=
          if numericCycleProfileWeight profile≤bound then
            mkRat (cRootedPopulation action : Int) (numericCycleCentralizerFactor profile) else 0)

end ReducibleFlow.Statement
