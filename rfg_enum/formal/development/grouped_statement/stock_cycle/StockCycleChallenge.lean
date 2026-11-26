module
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Init.GrindInstances.Ring.Fin

/-! Independent mathematical interface under development; not a whole-paper release. -/
@[expose] public section
noncomputable section
universe u w

section NativeArithmeticInstances
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat
namespace ReducibleFlow.Formal
open Classical
section
variable {V : Type u}
inductive Reach (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c

def Strong (E : V → V → Prop) : Prop := ∀ a b, Reach E a b

def dropLoop (E : V → V → Prop) (x a b : V) : Prop :=
  E a b ∧ ¬ (a = x ∧ b = x)

abbrev Survivors (v : V) := {x : V // x ≠ v}

noncomputable def mergeMap (u v : V) (different : u ≠ v) : V → Survivors v := by
  classical
  exact fun x => if h : x = v then ⟨u, different⟩ else ⟨x, h⟩

def contractRelation (E : V → V → Prop) (u v : V) (different : u ≠ v)
    (a b : Survivors v) : Prop :=
  ∃ x y, E x y ∧ mergeMap u v different x = a ∧ mergeMap u v different y = b

inductive T1T2Collapse : {V : Type u} → (V → V → Prop) → V → Prop where
  | terminal {V : Type u} {E : V → V → Prop} {root : V}
      (single : ∀ v, v = root) (empty : ∀ a b, ¬ E a b) : T1T2Collapse E root
  | loop {V : Type u} {E : V → V → Prop} {root x : V}
      (edge : E x x) (rest : T1T2Collapse (dropLoop E x) root) : T1T2Collapse E root
  | merge {V : Type u} {E : V → V → Prop} {root u v : V}
      (edge : E u v) (different : u ≠ v) (notRoot : root ≠ v)
      (unique : ∀ x, E x v → x = u)
      (rest : T1T2Collapse (contractRelation E u v different) ⟨root, notRoot⟩) :
      T1T2Collapse E root

def Loopless (E : V → V → Prop) : Prop := ∀ v, ¬ E v v

def RootSubsetGraph (V : Type u) (selected : V → Prop) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ ∀ h, selected h → T1T2Collapse E h}

end

section
variable {V : Type u} {W : Type w}
structure LabelIso (V : Type u) (W : Type w) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w

def protectedOptionLabels (iso : LabelIso V W) : LabelIso (Option V) (Option W) where
  forward := Option.map iso.forward
  backward := Option.map iso.backward
  left_inverse v := by cases v with
    | none => rfl
    | some v => exact congrArg some (iso.left_inverse v)
  right_inverse v := by cases v with
    | none => rfl
    | some v => exact congrArg some (iso.right_inverse v)

end

section
variable {V : Type u}
def PermutationInvariant (permutation : LabelIso V V) (E : V → V → Prop) : Prop :=
  ∀ a b, E a b ↔ E (permutation.forward a) (permutation.forward b)


def PermutationStep (permutation : LabelIso V V) (a b : V) : Prop :=
  b = permutation.forward a ∨ a = permutation.forward b

def SamePermutationOrbit (permutation : LabelIso V V) (a b : V) : Prop :=
  Reach (PermutationStep permutation) a b

def permutationOrbitSetoid (permutation : LabelIso V V) : Setoid V where
  r := SamePermutationOrbit permutation
  iseqv := by sorry

def PermutationOrbit (permutation : LabelIso V V) := Quotient (permutationOrbitSetoid permutation)

def permutationOrbitOf (permutation : LabelIso V V) (v : V) : PermutationOrbit permutation :=
  Quotient.mk (permutationOrbitSetoid permutation) v

abbrev OrbitVertexFiber (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) :=
  {v : V // permutationOrbitOf permutation v = orbit}

end

structure NumericCycleProfile where
  bound : Nat
  multiplicity : Nat → Nat
  zero : multiplicity 0 = 0
  outside : ∀ length, bound < length → multiplicity length = 0

def Factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * Factorial n


def numericCycleCentralizerFactor (profile : NumericCycleProfile) : Nat :=
  ((List.finRange (profile.bound + 1)).map
    (fun length => Factorial (profile.multiplicity length.val))).prod *
  ((List.finRange (profile.bound + 1)).map
    (fun length => length.val ^ profile.multiplicity length.val)).prod

def sortedMassList (weights : List Nat) : List Nat :=
  weights.mergeSort (fun a b => decide (a ≤ b))

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by sorry

abbrev NumericCycleProfileIndex (profile : NumericCycleProfile) :=
  Sigma (fun length : Fin (profile.bound + 1) => Fin (profile.multiplicity length.val))

def numericCycleProfileIndexLength (profile : NumericCycleProfile) : NumericCycleProfileIndex profile → Nat :=
  fun index => index.fst.val

section
variable {A : Type u}
structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

end

def finListing (n : Nat) : FiniteListing (Fin n) :=
  ⟨List.finRange n, finRange_nodup n, fun _ => by simp⟩

def numericCycleProfileWeight (profile : NumericCycleProfile) : Nat :=
  ((finListing (profile.bound + 1)).elements.map (fun length => length.val * profile.multiplicity length.val)).sum

section
variable {A : Type u} {B : A → Type w}
def listSigma (xs : List A) (values : ∀ a, List (B a)) : List (Sigma B) :=
  xs.flatMap (fun a => (values a).map (fun b => ⟨a, b⟩))

def sigmaListing (first : FiniteListing A) (second : ∀ a, FiniteListing (B a)) :
    FiniteListing (Sigma B) where
  elements := listSigma first.elements (fun a => (second a).elements)
  nodup := by sorry
  complete := by sorry

end

def unrestrictedCycleProfileWord (profile : NumericCycleProfile) : List Nat :=
  ((sigmaListing (finListing (profile.bound + 1))
    (fun length => finListing (profile.multiplicity length.val))).elements.map
      (numericCycleProfileIndexLength profile))

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
def cRootedPopulation {V : Type} (action : LabelIso V V) : Nat :=
  Nat.card {graph : RootSubsetGraph (Option V) (fun _ => True) //
    PermutationInvariant (protectedOptionLabels action) graph.val}


def cardinalCycleInventory {V : Type} (action : LabelIso V V) (length : Nat) : Nat :=
  Nat.card {orbit : PermutationOrbit action //
    Nat.card (OrbitVertexFiber action orbit)=length}


def CardinalInventoryLaw
    (claim : {V : Type} → LabelIso V V → NumericCycleProfile → Prop) : Prop :=
  ∀ (V : Type) [Finite V] (action : LabelIso V V) (profile : NumericCycleProfile),
    cardinalCycleInventory action=profile.multiplicity → claim action profile

abbrev CycleStock := List Nat →₀ Rat

def stockIterate (step : CycleStock → CycleStock) (fuel : Nat) : CycleStock :=
  Nat.rec 0 (fun _ previous => step previous) fuel


def stockAtom (word : List Nat) (coefficient : Rat) : CycleStock :=
  Finsupp.single word coefficient

def stockCut (bound : Nat) (stock : CycleStock) : CycleStock :=
  stock.sum (fun word coefficient => if word.sum≤bound then stockAtom word coefficient else 0)

def stockAdd (bound : Nat) (stocks : List CycleStock) : CycleStock :=
  (stocks.map (stockCut bound)).sum

def stockRawScale (scalar : Rat) (stock : CycleStock) : CycleStock :=
  stock.sum (fun word coefficient => stockAtom word (scalar*coefficient))

def stockAdams (bound period : Nat) (stock : CycleStock) : CycleStock :=
  stock.sum (fun word coefficient => if word.sum*period≤bound then
    stockAtom (word.map (fun d => d*period)) coefficient else 0)

def stockMul (bound : Nat) (left right : CycleStock) : CycleStock :=
  left.sum (fun p a => right.sum (fun q b => if p.sum+q.sum≤bound then
    stockAtom (sortedMassList (p++q)) (a*b) else 0))

def stockPrefix (bound : Nat) (stock : CycleStock) (word : List Nat) : CycleStock :=
  word.foldl (fun previous period => stockMul bound previous (stockAdams bound period stock)) (stockAtom [] 1)

def stockCompose (bound : Nat) (outer inner : CycleStock) : CycleStock :=
  outer.sum (fun word coefficient => stockRawScale coefficient (stockPrefix bound inner word))

def stockScale (bound : Nat) (scalar : Rat) (stock : CycleStock) : CycleStock :=
  stockRawScale scalar (stockCut bound stock)

def stockSetExponent (bound : Nat) (stock : CycleStock) (fuel : Nat) : CycleStock :=
  Nat.rec 0 (fun index previous => stockAdd bound [previous,
    stockScale bound (mkRat 1 (index+1)) (stockAdams bound (index+1) stock)]) fuel

def stockPower (bound : Nat) (stock : CycleStock) (power : Nat) : CycleStock :=
  Nat.rec (stockAtom [] 1) (fun _ previous => stockMul bound previous stock) power

def stockExp (bound : Nat) (stock : CycleStock) : CycleStock :=
  ((List.range (bound+1)).map (fun power =>
    stockRawScale (mkRat 1 power.factorial) (stockPower bound stock power))).sum

def stockSet (bound : Nat) (stock : CycleStock) : CycleStock :=
  stockExp bound (stockSetExponent bound stock bound)

def stockTreeStep (bound : Nat) (tree : CycleStock) : CycleStock :=
  let forest := stockSet bound tree
  let cone := stockMul bound (stockAtom [1] 1)
    (stockAdd bound [stockScale bound 2 forest,stockScale bound (-1) (stockAtom [] 1)])
  let child := stockAdd bound [stockScale bound 2 forest,
    stockScale bound (-1) (stockAtom [] 1),stockScale bound (-1) tree]
  stockMul bound cone child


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


structure StockCardinalCycleSpecification : Prop where
  equations : ∀ bound, CycleStockEquations bound (stockOperands bound)
  normalization : CardinalInventoryLaw (fun action profile => ∀ bound,
    stockRootedCoefficient bound profile=if numericCycleProfileWeight profile≤bound then
      mkRat (cRootedPopulation action : Int) (numericCycleCentralizerFactor profile) else 0)

theorem stock_cardinal_cycle_package : StockCardinalCycleSpecification := by sorry

end ReducibleFlow.Statement
