module
public import ElectionFunctionalPackages

/-! Finite cycle-index algebra as linear observations, with no dictionary,
cache, graph enumeration or supplied coefficient oracle in its arithmetic. -/
@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- A finite rational cycle-index stock, represented by all its linear observations. -/
abbrev CycleFunctional := (List Nat → Rat) → Rat
/-- The empty stock. -/
def cZero : CycleFunctional := fun _ => 0
/-- The multiplicative unit, the empty cycle monomial. -/
def cOne : CycleFunctional := fun observe => observe []
/-- One distinguished label. -/
def cX : CycleFunctional := fun observe => observe [1]
/-- Sum of stocks, truncated by total degree. -/
def cAdd (bound : Nat) (stocks : List CycleFunctional) : CycleFunctional :=
  fun observe => (stocks.map (fun stock => stock (fun word =>
    if word.sum ≤ bound then observe word else 0))).sum
/-- Rational scalar multiplication with the same cutoff. -/
def cScale (bound : Nat) (scalar : Rat) (stock : CycleFunctional) : CycleFunctional :=
  fun observe => scalar * stock (fun word => if word.sum ≤ bound then observe word else 0)
/-- Cauchy product; concatenation adds the two cycle inventories. -/
def cMul (bound : Nat) (left right : CycleFunctional) : CycleFunctional :=
  fun observe => left (fun p => right (fun q =>
    if p.sum + q.sum ≤ bound then observe (sortedMassList (p ++ q)) else 0))
/-- Nonnegative integer power in the truncated algebra. -/
def cPower (bound : Nat) (stock : CycleFunctional) (k : Nat) : CycleFunctional :=
  Nat.rec cOne (fun _ previous => cMul bound previous stock) k
/-- The finite exponential series, including its constant term. -/
def cExp (bound : Nat) (stock : CycleFunctional) : CycleFunctional :=
  fun observe => ((List.range (bound+1)).map (fun k =>
    mkRat 1 k.factorial * cPower bound stock k observe)).sum
/-- Adams substitution multiplies every cycle length by the period. -/
def cAdams (bound period : Nat) (stock : CycleFunctional) : CycleFunctional :=
  fun observe => stock (fun word => if word.sum * period ≤ bound
    then observe (word.map (fun d => d*period)) else 0)
/-- The exponent in SET = exp(Sum_{d>=1} Adams_d/d). -/
def cSetExponent (bound : Nat) (stock : CycleFunctional) (k : Nat) : CycleFunctional :=
  Nat.rec cZero (fun index previous => cAdd bound [previous,
    cScale bound (mkRat 1 (index+1)) (cAdams bound (index+1) stock)]) k
/-- Unordered-set substitution, truncated at the specified degree. -/
def cSet (bound : Nat) (stock : CycleFunctional) : CycleFunctional :=
  cExp bound (cSetExponent bound stock bound)
/-- The product of the Adams factors for one outer cycle inventory. -/
def cPrefix (bound : Nat) (stock : CycleFunctional) (word : List Nat) : CycleFunctional :=
  word.foldl (fun accumulator period => cMul bound accumulator (cAdams bound period stock)) cOne
/-- Plethystic substitution of cycle indices. -/
def cCompose (bound : Nat) (outer inner : CycleFunctional) : CycleFunctional :=
  fun observe => outer (fun word => cPrefix bound inner word observe)
/-- Iteration from the empty stock; the caller supplies the finite schedule. -/
def cIterate (step : CycleFunctional → CycleFunctional) (n : Nat) : CycleFunctional :=
  Nat.rec cZero (fun _ previous => step previous) n
/-- The eight-equation system has nine operands because the marked product
is retained explicitly between M and Phi. -/
structure CycleFunctionalOperands where
  tree : CycleFunctional
  forest : CycleFunctional
  cone : CycleFunctional
  child : CycleFunctional
  marked : CycleFunctional
  product : CycleFunctional
  phi : CycleFunctional
  block : CycleFunctional
  rooted : CycleFunctional
/-- A cone and its signed child stock, computed from a tree stock. -/
def cTreeStep (bound : Nat) (tree : CycleFunctional) : CycleFunctional :=
  let forest := cSet bound tree
  let cone := cMul bound cX (cAdd bound [cScale bound 2 forest, cScale bound (-1) cOne])
  let child := cAdd bound [cScale bound 2 forest, cScale bound (-1) cOne, cScale bound (-1) tree]
  cMul bound cone child
/-- Complete finite producer: N+1 tree, marked and block iterations.
All nine returned operands share the same cutoff and predecessor stocks. -/
def cOperands (bound : Nat) : CycleFunctionalOperands :=
  let tree := cIterate (cTreeStep bound) (bound+1)
  let forest := cSet bound tree
  let cone := cMul bound cX (cAdd bound [cScale bound 2 forest, cScale bound (-1) cOne])
  let child := cAdd bound [cScale bound 2 forest, cScale bound (-1) cOne, cScale bound (-1) tree]
  let marked := cIterate (fun m => cAdd bound [cone,
    cScale bound 2 (cMul bound (cMul bound (cMul bound cX m) child) forest)]) (bound+1)
  let product := cMul bound (cMul bound marked child) forest
  let phi := cAdd bound [forest, product]
  let block := cIterate (fun c => cMul bound cX (cCompose bound phi c)) (bound+1)
  ⟨tree, forest, cone, child, marked, product, phi, block, cCompose bound forest block⟩

end ReducibleFlow.Statement
