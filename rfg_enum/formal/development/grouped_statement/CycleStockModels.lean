module
public import Mathlib.Data.Finsupp.Basic
public import CycleFunctionalModels

/-! Explicit finite-support cycle stocks. The arithmetic has no graph-count
operand or unspecified evaluator. Observation is used only for the bridge
to the existing, independently verified functional presentation. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

/-- A finite rational linear combination of cycle words. Intermediate word
order is retained; multiplication applies the same canonical sorting as the
original producer. This is not an assertion about arbitrary nonlinear
observation functionals. -/
abbrev CycleStock := List Nat →₀ Rat

def stockObserve (stock : CycleStock) : CycleFunctional :=
  fun observe => stock.sum (fun word coefficient => coefficient*observe word)

def stockAtom (word : List Nat) (coefficient : Rat) : CycleStock :=
  Finsupp.single word coefficient

def stockCut (bound : Nat) (stock : CycleStock) : CycleStock :=
  stock.sum (fun word coefficient => if word.sum≤bound then stockAtom word coefficient else 0)

def stockAdd (bound : Nat) (stocks : List CycleStock) : CycleStock :=
  (stocks.map (stockCut bound)).sum

def stockRawScale (scalar : Rat) (stock : CycleStock) : CycleStock :=
  stock.sum (fun word coefficient => stockAtom word (scalar*coefficient))

def stockScale (bound : Nat) (scalar : Rat) (stock : CycleStock) : CycleStock :=
  stockRawScale scalar (stockCut bound stock)

def stockMul (bound : Nat) (left right : CycleStock) : CycleStock :=
  left.sum (fun p a => right.sum (fun q b => if p.sum+q.sum≤bound then
    stockAtom (sortedMassList (p++q)) (a*b) else 0))

def stockPower (bound : Nat) (stock : CycleStock) (power : Nat) : CycleStock :=
  Nat.rec (stockAtom [] 1) (fun _ previous => stockMul bound previous stock) power

def stockExp (bound : Nat) (stock : CycleStock) : CycleStock :=
  ((List.range (bound+1)).map (fun power =>
    stockRawScale (mkRat 1 power.factorial) (stockPower bound stock power))).sum

def stockAdams (bound period : Nat) (stock : CycleStock) : CycleStock :=
  stock.sum (fun word coefficient => if word.sum*period≤bound then
    stockAtom (word.map (fun d => d*period)) coefficient else 0)

def stockSetExponent (bound : Nat) (stock : CycleStock) (fuel : Nat) : CycleStock :=
  Nat.rec 0 (fun index previous => stockAdd bound [previous,
    stockScale bound (mkRat 1 (index+1)) (stockAdams bound (index+1) stock)]) fuel

def stockSet (bound : Nat) (stock : CycleStock) : CycleStock :=
  stockExp bound (stockSetExponent bound stock bound)

def stockPrefix (bound : Nat) (stock : CycleStock) (word : List Nat) : CycleStock :=
  word.foldl (fun previous period => stockMul bound previous (stockAdams bound period stock)) (stockAtom [] 1)

def stockCompose (bound : Nat) (outer inner : CycleStock) : CycleStock :=
  outer.sum (fun word coefficient => stockRawScale coefficient (stockPrefix bound inner word))

def stockIterate (step : CycleStock → CycleStock) (fuel : Nat) : CycleStock :=
  Nat.rec 0 (fun _ previous => step previous) fuel

/-- All nine operands of the original eight equations. -/
structure CycleStockOperands where
  tree : CycleStock
  forest : CycleStock
  cone : CycleStock
  child : CycleStock
  marked : CycleStock
  product : CycleStock
  phi : CycleStock
  block : CycleStock
  rooted : CycleStock

def stockTreeStep (bound : Nat) (tree : CycleStock) : CycleStock :=
  let forest := stockSet bound tree
  let cone := stockMul bound (stockAtom [1] 1)
    (stockAdd bound [stockScale bound 2 forest,stockScale bound (-1) (stockAtom [] 1)])
  let child := stockAdd bound [stockScale bound 2 forest,
    stockScale bound (-1) (stockAtom [] 1),stockScale bound (-1) tree]
  stockMul bound cone child

/-- A closed finite producer, with the exact predecessor schedule and all
three bound+1 iterations of the original construction. -/
def stockOperands (bound : Nat) : CycleStockOperands :=
  let tree := stockIterate (stockTreeStep bound) (bound+1)
  let forest := stockSet bound tree
  let cone := stockMul bound (stockAtom [1] 1)
    (stockAdd bound [stockScale bound 2 forest,stockScale bound (-1) (stockAtom [] 1)])
  let child := stockAdd bound [stockScale bound 2 forest,
    stockScale bound (-1) (stockAtom [] 1),stockScale bound (-1) tree]
  let marked := stockIterate (fun m => stockAdd bound [cone,
    stockScale bound 2 (stockMul bound (stockMul bound (stockMul bound (stockAtom [1] 1) m) child) forest)]) (bound+1)
  let product := stockMul bound (stockMul bound marked child) forest
  let phi := stockAdd bound [forest,product]
  let block := stockIterate (fun c => stockMul bound (stockAtom [1] 1) (stockCompose bound phi c)) (bound+1)
  ⟨tree,forest,cone,child,marked,product,phi,block,stockCompose bound forest block⟩

end ReducibleFlow.Statement
