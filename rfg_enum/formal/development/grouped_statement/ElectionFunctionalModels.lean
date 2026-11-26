module
public import GammaDeterminantCaller

/-! Finite weighted-functional election assembly. A stock maps a key
observation to its exact signed sum. Dictionary representations and their
update/filter algorithms are not part of this mathematical interface.
-/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

abbrev KeyObservation := List Nat → Int
abbrev ElectionStock := List Nat → KeyObservation → Int

/-- Complete two-colour source step: the ordinary branch adds one header
cycle; the marked branch keeps the key and uses phase*V_all minus ordinary.
All multiplicities, compatible subsets and period divisors are literal. -/
def electionSourceStep (ordinary : Nat → List Nat → Int) (valid : List Nat → Int)
    (children : ElectionStock) (word : List Nat) (observe : KeyObservation) : Int :=
  if word = [] then -observe [] else
    let largest := word.getLast?.getD 0
    let previous := standaloneUnlabeledMsSub word [largest];
    -((List.range' 1 largest).map (fun period => if largest % period = 0 then
      ((standaloneUnlabeledMsSubs (standaloneUnlabeledDivisibleWord period previous)).map (fun selected =>
        let gamma := standaloneUnlabeledGamma period largest selected
        let unmarked := ordinary period gamma
        let marked := (period^(gamma.length-1) : Nat)*valid gamma-unmarked
        (standaloneUnlabeledMsChoice previous selected : Int) *
          (unmarked * children (standaloneUnlabeledMsSub previous selected)
            (fun child => observe (sortedMassList (child++[period]))) +
          marked * children (standaloneUnlabeledMsSub previous selected) observe))).sum else 0)).sum

/-- Total well-founded source generator. The guard makes the value explicit
even outside the positive-word domain; on that domain every actual call
strictly decreases and the guard is proved redundant by the source library. -/
def electionSourceFunctional (ordinary : Nat → List Nat → Int) (valid : List Nat → Int)
    (word : List Nat) (observe : KeyObservation) : Int :=
  electionSourceStep ordinary valid
    (fun child observation => if smaller : child.sum < word.sum then
      electionSourceFunctional ordinary valid child observation else 0) word observe
termination_by word.sum

/-- Source peeling against the remaining stock, with the exact independent
cross-edge gcd kernel and full sorted output key. Empty input has weight one. -/
def electionAssemblyStep (blocks children : ElectionStock) (word : List Nat)
    (observe : KeyObservation) : Int :=
  if word = [] then observe [] else
    ((standaloneUnlabeledMsSubs word).map (fun selected => if selected = [] then 0 else
      (standaloneUnlabeledMsChoice word selected : Int) *
        blocks selected (fun left => children (standaloneUnlabeledMsSub word selected) (fun right =>
          (2^unrestrictedCycleCross selected right : Nat) * observe (sortedMassList (left++right)))))).sum

/-- Complete assembly generator over the independently constructed source
stock. No table, dictionary, graph scan or external coefficient is supplied. -/
def electionAssemblyFunctional (ordinary : Nat → List Nat → Int) (valid : List Nat → Int)
    (word : List Nat) (observe : KeyObservation) : Int :=
  electionAssemblyStep (electionSourceFunctional ordinary valid)
    (fun child observation => if smaller : child.sum < word.sum then
      electionAssemblyFunctional ordinary valid child observation else 0) word observe
termination_by word.sum

/-- Sum the complete output stock, preserving signed cancellation internally. -/
def electionFixedFunctional (ordinary : Nat → List Nat → Int) (valid : List Nat → Int)
    (word : List Nat) : Int := electionAssemblyFunctional ordinary valid word (fun _ => 1)

end ReducibleFlow.Statement
