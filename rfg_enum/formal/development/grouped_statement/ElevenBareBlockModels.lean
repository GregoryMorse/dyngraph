module
public import ElevenBareGraphPackages

/-! Literal two-state ring and signed block arithmetic on the closed
bare-series system. Every numerical operand is constructed here; physical
counts are specifications of the outputs, never inputs to this program. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- The five fixed operations used by the literal generic block formulas. -/
def bareCycleOps (bound : Nat) : ElectionAVNetworkDualOps CycleFunctional where
  zero := cZero
  one := cOne
  add := fun first rest=>cAdd bound (first::rest)
  scale := fun stock scalar=>cScale bound scalar stock
  mul := cMul bound

/-- Four scalar entries, with no state enumeration or matrix oracle. -/
structure BareMatrix where
  aa : CycleFunctional
  ab : CycleFunctional
  ba : CycleFunctional
  bb : CycleFunctional

def bareMatrixOne : BareMatrix := ⟨cOne,cZero,cZero,cOne⟩

def bareMatrixMul (bound : Nat) (a b : BareMatrix) : BareMatrix :=
  ⟨cAdd bound [cMul bound a.aa b.aa,cMul bound a.ab b.ba],
   cAdd bound [cMul bound a.aa b.ab,cMul bound a.ab b.bb],
   cAdd bound [cMul bound a.ba b.aa,cMul bound a.bb b.ba],
   cAdd bound [cMul bound a.ba b.ab,cMul bound a.bb b.bb]⟩

/-- One power-sum letter before the containing product applies its cutoff. -/
def bareLetter (period : Nat) : CycleFunctional := fun observe=>observe [period]

/-- One boundary vertex in each transfer, with the complete Adams input. -/
def bareRingTransfer (bound period : Nat) (promoted : BareClass→CycleFunctional) : BareMatrix :=
  let boundary := bareLetter period
  let empty := cMul bound boundary (cAdams bound period (promoted .c))
  let occupied := cMul bound boundary (cAdd bound
    [cAdams bound period (promoted .rap),cAdams bound period (promoted .e)])
  ⟨empty,occupied,empty,cZero⟩

/-- The genuine power-first, then trace accumulation schedule. -/
def bareRingInner (bound period : Nat) (transfer : BareMatrix) (initial : CycleFunctional)
    (steps : Nat) : BareMatrix×CycleFunctional :=
  (List.range steps).foldl (fun stored index=>
    let power := bareMatrixMul bound stored.1 transfer
    let out := if 3≤period*(index+1) then cAdd bound [stored.2,
      cScale bound (mkRat (electionAVBlockPhi period : Int) (period*(index+1)))
        (cAdd bound [power.aa,power.bb])] else stored.2
    (power,out)) (bareMatrixOne,initial)

/-- All positive periods; the extra period-one position retains the
same harmless zero tail as the source's ordinary/pointed schedule. -/
def bareRingRun (bound : Nat) (promoted : BareClass→CycleFunctional)
    (fuel : Nat) (initial : CycleFunctional) : CycleFunctional :=
  Nat.rec initial (fun index previous=>
    (bareRingInner bound (index+1) (bareRingTransfer bound (index+1) promoted) previous
      (bound/(index+1)+(if index+1=1 then 1 else 0))).2) fuel

/-- The exchanged-pole packet, including both C and D in the subtraction. -/
def bareExchange (bound : Nat) (series : BareClass→CycleFunctional) : CycleFunctional :=
  let paired := cAdams bound 2 (series .c)
  let onepair := cAdd bound [paired,cAdams bound 2 (series .d)]
  cMul bound (bareLetter 2) (cAdd bound [cScale bound 2 (cSet bound paired),
    cScale bound (-2) cOne,cScale bound (mkRat (-1) 2) onepair])

/-- Closed ordinary L/R/M/RM packet. The generic formulas retain all
twelve incidence pairs, the degree-at-least-three M correction and signs. -/
def bareBlockTerms (bound : Nat) : ElectionAVBlockTermValues CycleFunctional :=
  let series := bareIteration bound (bound+3)
  let primitive := barePrimitive bound series
  let promoted := barePromoted bound primitive
  electionAVBlockLiteralTerms (bareCycleOps bound) cX (bareLetter 2)
    (bareExchange bound series) (cSet bound (series .c)) (cSet bound (series .d))
    series primitive (bareRingRun bound promoted bound cZero)

end ReducibleFlow.Statement
