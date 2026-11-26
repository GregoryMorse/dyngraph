module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Init.GrindInstances.Ring.Fin

/-! Independent mathematical interface under development; not a whole-paper release. -/
@[expose] public section
noncomputable section
universe u v

section NativeArithmeticInstances
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat
namespace ReducibleFlow.Formal
open Classical
inductive ElectionOriginalElevenResidual where
  | rap | ras0 | ras1 | ra1 | rbp | rbs0 | rbs1 | rb1 | c | d | e

def sortedMassList (weights : List Nat) : List Nat :=
  weights.mergeSort (fun a b => decide (a ≤ b))

abbrev ElectionRationalCycleTable := List (List Nat × Rat)

def electionRationalCycleObservation (table : ElectionRationalCycleTable)
    (observe : List Nat → Rat) : Rat :=
  (table.map (fun entry => entry.snd*observe entry.fst)).sum

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
abbrev CycleFunctional := (List Nat → Rat) → Rat

abbrev BareClass := ElectionOriginalElevenResidual

def bareClassIndex : BareClass → Nat :=
  ElectionOriginalElevenResidual.rec (motive := fun _ => Nat) 0 1 2 3 4 5 6 7 8 9 10


def cMul (bound : Nat) (left right : CycleFunctional) : CycleFunctional :=
  fun observe => left (fun p => right (fun q =>
    if p.sum + q.sum ≤ bound then observe (sortedMassList (p ++ q)) else 0))

def cAdd (bound : Nat) (stocks : List CycleFunctional) : CycleFunctional :=
  fun observe => (stocks.map (fun stock => stock (fun word =>
    if word.sum ≤ bound then observe word else 0))).sum

def cX : CycleFunctional := fun observe => observe [1]

abbrev BareCell := BareClass × BareClass × BareClass


def bareSeriesRun (bound : Nat) (promoted joined : BareClass → CycleFunctional)
    (cells : List BareCell) (initial : BareClass → CycleFunctional) : BareClass → CycleFunctional :=
  cells.foldl (fun stored cell q => if bareClassIndex q=bareClassIndex cell.2.2 then
    cAdd bound [stored q,cMul bound cX (cMul bound (promoted cell.1) (joined cell.2.1))]
    else stored q) initial


def cOne : CycleFunctional := fun observe => observe []

def barePromoted (bound : Nat) (primitive : BareClass → CycleFunctional) (q : BareClass) : CycleFunctional :=
  if 8≤bareClassIndex q then cAdd bound [primitive q,cOne] else primitive q


def cZero : CycleFunctional := fun _ => 0

def bareSeriesCells : List BareCell :=
  [(.c,.c,.c),(.c,.e,.ras1),(.c,.rap,.ras1),(.c,.ras0,.ras1),(.c,.ras1,.ras1),(.c,.ra1,.c),
   (.d,.d,.d),(.d,.e,.rbs1),(.d,.rbp,.rbs1),(.d,.rbs0,.rbs1),(.d,.rbs1,.rbs1),(.d,.rb1,.d),
   (.e,.c,.ra1),(.e,.d,.rb1),(.e,.ras1,.ras0),(.e,.rbs1,.rbs0),
   (.rap,.c,.ra1),(.rap,.ras1,.ras0),(.rbp,.d,.rb1),(.rbp,.rbs1,.rbs0)]


def cScale (bound : Nat) (scalar : Rat) (stock : CycleFunctional) : CycleFunctional :=
  fun observe => scalar * stock (fun word => if word.sum ≤ bound then observe word else 0)

def cPower (bound : Nat) (stock : CycleFunctional) (k : Nat) : CycleFunctional :=
  Nat.rec cOne (fun _ previous => cMul bound previous stock) k

def cExp (bound : Nat) (stock : CycleFunctional) : CycleFunctional :=
  fun observe => ((List.range (bound+1)).map (fun k =>
    mkRat 1 k.factorial * cPower bound stock k observe)).sum

def cAdams (bound period : Nat) (stock : CycleFunctional) : CycleFunctional :=
  fun observe => stock (fun word => if word.sum * period ≤ bound
    then observe (word.map (fun d => d*period)) else 0)

def cSetExponent (bound : Nat) (stock : CycleFunctional) (k : Nat) : CycleFunctional :=
  Nat.rec cZero (fun index previous => cAdd bound [previous,
    cScale bound (mkRat 1 (index+1)) (cAdams bound (index+1) stock)]) k

def cSet (bound : Nat) (stock : CycleFunctional) : CycleFunctional :=
  cExp bound (cSetExponent bound stock bound)

def barePrimitive (bound : Nat) (series : BareClass → CycleFunctional) : BareClass → CycleFunctional :=
  let mc := cSet bound (series .c)
  let md := cSet bound (series .d)
  let a := cAdd bound [series .ras0,series .ras1,series .ra1]
  let b := cAdd bound [series .rbs0,series .rbs1,series .rb1]
  ElectionOriginalElevenResidual.rec (motive := fun _ => CycleFunctional)
    (cMul bound a (cAdd bound [cScale bound 2 md,cScale bound (-1) cOne]))
    cZero cZero cZero
    (cMul bound b (cAdd bound [cScale bound 2 mc,cScale bound (-1) cOne]))
    cZero cZero cZero
    (cAdd bound [cScale bound 2 mc,cScale bound (-2) cOne,cScale bound (-1) (series .c)])
    (cAdd bound [cScale bound 2 md,cScale bound (-2) cOne,cScale bound (-1) (series .d)])
    (cAdd bound [cScale bound 4 (cMul bound mc md),cScale bound (-2) mc,cScale bound (-2) md])


def bareStep (bound : Nat) (series : BareClass → CycleFunctional) : BareClass → CycleFunctional :=
  let promoted := barePromoted bound (barePrimitive bound series)
  let joined := fun q => cAdd bound [promoted q,series q]
  bareSeriesRun bound promoted joined bareSeriesCells (fun _ => cZero)


def bareObservation (tables : BareClass → ElectionRationalCycleTable) : BareClass → CycleFunctional :=
  fun q => electionRationalCycleObservation (tables q)

def bareIteration (bound fuel : Nat) : BareClass → CycleFunctional :=
  Nat.rec (fun _ => cZero) (fun _ previous => bareStep bound previous) fuel

structure BareAlgebraSpecification : Prop where
  seed : ∀ bound, bareIteration bound 0=fun _=>cZero
  closed : ∀ bound, 0<bound → bareStep bound (bareIteration bound (bound+3))=bareIteration bound (bound+3)
  stable : ∀ bound, 0<bound → ∀ fuel, bound+3≤fuel → bareIteration bound fuel=bareIteration bound (bound+3)
  unique : ∀ bound, 0<bound → ∀ candidate : BareClass → ElectionRationalCycleTable,
    (∀ q, bareStep bound (bareObservation candidate) q=bareObservation candidate q) →
      bareObservation candidate=bareIteration bound (bound+3)

theorem bare_algebra_package : BareAlgebraSpecification := by sorry

end ReducibleFlow.Statement
