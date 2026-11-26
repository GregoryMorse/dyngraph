module
/- Closed refined recurrence on direct degree/shot histograms. -/
public import DenseHistogramTerminalModels
public import PopulationTransferModels
public import PlainTransferModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u

/-- Numerical child reads retain every output-key and full histogram. -/
abbrev DenseRefinedLookup (C : Type u) := DenseRefinedCache C →
  (Nat×Nat×Bool) → ((Nat×Bool) → Nat) → Int

/-- One selected cone/fresh/return record. The first layer has only root
edges; every later layer uses the signed incoming packet and joint outgoing
histograms. No source graph, sparse class decoder or future count is input. -/
def denseRefinedRecord {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (width : Nat) (cache : DenseRefinedCache C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (lookup : DenseRefinedLookup C) (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  if layerPlainProductionCacheFirstCheck cones (denseRefinedPlain width cache)=true then
    layerPlainProductionShiftLookup (layerPlainProductionSelectedSize cones chosen fresh pickedReturn,0,pickedReturn) key
      (fun leaf => lookup (denseRefinedNext cache chosen fresh (fun _ => 0) pickedReturn) leaf histogram)
  else populationIncomingMass cones focus (denseRefinedPlain width cache) chosen fresh pickedReturn (fun summary =>
    let cap := width-denseRefinedRemaining cones width cache
    let jointCap := cap+max summary.previousTargets summary.olderTargets
    let childCap := width-denseRefinedRemaining cones width
      (denseRefinedNext cache chosen fresh (fun _ => 0) pickedReturn)
    denseTwoCohortMass cap jointCap childCap summary.previousTargets summary.olderTargets
      summary.previousReturn summary.olderReturn cache.previousPhysical cache.olderPhysical (fun output =>
        layerPlainProductionShiftLookup (summary.direct,output.snd,summary.returnDirect != 0) key
          (fun leaf => lookup (denseRefinedNext cache chosen fresh output.fst pickedReturn) leaf histogram)))

/-- Sum all legal checked records once with the original fresh-label
binomial. The finite record population is a theorem, not a search oracle. -/
def denseRefinedStep {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (width : Nat) (cache : DenseRefinedCache C)
    (lookup : DenseRefinedLookup C) (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  letI := scalar_records_finite cones focus (denseRefinedPlain width cache)
  populationSum (fun record : LayerPlainProductionRecord cones focus (denseRefinedPlain width cache) =>
    (cache.unplacedPhysical.choose record.val.snd.val : Int)*
      denseRefinedRecord cones focus width cache record.val.fst.fst record.val.snd.val record.val.fst.snd
        lookup key histogram)

/-- Literal finite iteration. Every recursive child coefficient comes
from the preceding iteration, not a supplied value or graph-count function. -/
def denseRefinedFuel {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (width fuel : Nat) : DenseRefinedLookup C :=
  Nat.rec (fun cache key histogram => denseTerminalValue cones width cache key histogram)
    (fun _ prior cache key histogram => denseTerminalValue cones width cache key histogram+
      denseRefinedStep cones focus width cache prior key histogram) fuel

def denseRefinedValue {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (width : Nat) (cache : DenseRefinedCache C)
    (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  denseRefinedFuel cones focus width (denseRefinedRemaining cones width cache) cache key histogram

/-- Portal compatibility is checked before the empty placed state. -/
def denseRefinedRootValue {C : Type u} {F : Type} [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C)
    (allowed : C → Prop) (ret : Option F) (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  let cache := denseRefinedRoot C (frees.elements.length-bitValue ret.isSome) ret.isSome
  let width := denseRefinedRemaining cones 0 cache
  if ∀ c, ¬allowed c → ∃ a, forest.val a=some c then
    denseRefinedValue cones forest.val width cache key histogram else 0

end ReducibleFlow.Statement
