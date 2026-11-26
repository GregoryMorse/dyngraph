module
/- Histogram-valued independent degree/return-shot population transfer. -/
public import PopulationKernelModels
public import DenseRefinedStateModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open Classical

/-- Attainable added-degree/optional-shot cells. A physical source that
already shot cannot shoot again, and an unavailable return cannot be used. -/
abbrev DenseDegreeCell (targets : Nat) (oldShot eligible : Bool) :=
  {cell : Fin (targets+1)×Bool // cell.snd=true → oldShot=false ∧ eligible=true}

/-- The complete physical histogram and number of newly taken shots.
The second coordinate is an increment, not a count of all stored shot flags. -/
abbrev DensePopulation := ((Nat×Bool) → Nat)×Nat

/-- Disjoint physical cohorts add pointwise; both new-shot increments add. -/
def densePopulationAdd (first second : DensePopulation) : DensePopulation :=
  (fun tag => first.fst tag+second.fst tag,first.snd+second.snd)

def densePopulationZero : DensePopulation := (fun _ => 0,0)

/-- Push one full population row to output degrees and accumulated shot
flags, retaining the separate new-shot increment. Multiple cells may land
in one output bin and are all counted. -/
def denseDegreePush (targets : Nat) (old : Nat×Bool) (eligible : Bool)
    (counts : DenseDegreeCell targets old.snd eligible → Nat) : DensePopulation :=
  (fun tag => populationSum (fun cell : DenseDegreeCell targets old.snd eligible =>
    if (old.fst+cell.val.fst.val,old.snd || cell.val.snd)=tag then counts cell else 0),
   populationSum (fun cell : DenseDegreeCell targets old.snd eligible =>
     (if cell.val.snd then 1 else 0)*counts cell))

/-- Independent choices of actual outgoing targets for one physical
class. The multinomial and all binomial weights are literal arithmetic. -/
def denseDegreeMass (targets : Nat) (eligible : Bool) (entry : (Nat×Bool)×Nat)
    (observe : DensePopulation → Int) : Int :=
  populationKernel entry.snd (fun cell : DenseDegreeCell targets entry.fst.snd eligible =>
    targets.choose cell.val.fst.val) (fun counts => observe (denseDegreePush targets entry.fst eligible counts))

/-- A joint histogram observation of every source class, not independent
marginal tests. The fold's order is proved irrelevant in the supporting
library; this auxiliary input list is not the refined evaluator's state. -/
def denseClassFold (targets : Nat) (eligible : Bool) :
    List ((Nat×Bool)×Nat) → (DensePopulation → Int) → Int
  | [],observe => observe densePopulationZero
  | entry::rest,observe => denseDegreeMass targets eligible entry (fun output =>
      denseClassFold targets eligible rest (fun tail => observe (densePopulationAdd output tail)))

/-- The fixed complete degree alphabet, independent of which histogram
bins happen to be nonzero. It contains both old-shot values at each degree. -/
def denseDegreeTags (cap : Nat) : List (Nat×Bool) :=
  (List.finRange (cap+1)).flatMap (fun degree => [(degree.val,false),(degree.val,true)])

/-- Histogram-based class transfer. Populations stay natural numbers;
zero bins contribute the unique empty row and do not restrict support. -/
def denseOutgoingMass (cap targets : Nat) (eligible : Bool) (histogram : (Nat×Bool) → Nat)
    (observe : DensePopulation → Int) : Int :=
  denseClassFold targets eligible ((denseDegreeTags cap).map (fun tag => (tag,histogram tag))) observe

/-- Previous and older physical cohorts have independent target sets and
return eligibility. Their FULL output histograms and new-shot increments
are joined before the two exact degree restrictions are applied. -/
def denseTwoCohortMass (cap jointCap childCap previousTargets olderTargets : Nat)
    (previousReturn olderReturn : Bool) (previous : Nat) (older : (Nat×Bool) → Nat)
    (observe : DensePopulation → Int) : Int :=
  denseOutgoingMass cap previousTargets previousReturn (fun tag => if tag=(0,false) then previous else 0)
    (fun first => denseOutgoingMass cap olderTargets olderReturn older (fun second =>
      let full := densePopulationAdd first second
      observe (denseDegreeClip (min childCap jointCap) full.fst,full.snd)))

end ReducibleFlow.Statement
