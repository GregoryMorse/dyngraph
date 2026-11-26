module
/- Degree/shot populations without list order or a population-size bound. -/
public import PopulationSums
public import LayerPlainProductionCacheData

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u

/-- A degree-bounded histogram has natural, not bounded, bin populations.
The support restriction bounds degrees only. In particular a class may
contain more vertices than the owner width used to index its degrees. -/
def DenseDegreeSupport (cap : Nat) (histogram : (Nat×Bool) → Nat) : Prop :=
  ∀ tag, cap<tag.fst → histogram tag=0

/-- Restrict the degree alphabet, without truncating any bin population. -/
def denseDegreeClip (cap : Nat) (histogram : (Nat×Bool) → Nat) : (Nat×Bool) → Nat :=
  fun tag => if tag.fst≤cap then histogram tag else 0

/-- The two plain populations obtained by forgetting exact degree and
shot. Both shot values are included and each physical source is counted
once; the virtual return is not a physical bin. -/
def densePlainCounts (cap : Nat) (histogram : (Nat×Bool) → Nat) (positive : Bool) : Nat :=
  populationSum (fun tag : Fin (cap+1)×Bool =>
    histogram (tag.fst.val,tag.snd) * if (tag.fst.val != 0)=positive then 1 else 0)

/-- The refined cache as an actual histogram. Only order and zero-bin
storage are forgotten; all masks, populations and virtual-return state
remain. No counting evaluator or continuation is stored in this state. -/
structure DenseRefinedCache (C : Type u) where
  previousCones : C → Bool
  olderCones : C → Bool
  previousPhysical : Nat
  olderPhysical : (Nat×Bool) → Nat
  unplacedPhysical : Nat
  returnStatus : Nat

/-- The actual next state, after a joint outgoing histogram is computed.
The newly selected physical vertices have no outgoing edges yet. -/
def denseRefinedNext {C : Type u} (cache : DenseRefinedCache C)
    (chosen : C → Bool) (fresh : Nat) (histogram : (Nat×Bool) → Nat)
    (pickedReturn : Bool) : DenseRefinedCache C where
  previousCones := chosen
  olderCones c := cache.previousCones c || cache.olderCones c
  previousPhysical := fresh
  olderPhysical := histogram
  unplacedPhysical := cache.unplacedPhysical-fresh
  returnStatus := if pickedReturn then 2 else cache.returnStatus

/-- The empty placed population, with an optional unplaced virtual return. -/
def denseRefinedRoot (C : Type u) (physical : Nat) (returnPresent : Bool) : DenseRefinedCache C where
  previousCones := fun _ => false
  olderCones := fun _ => false
  previousPhysical := 0
  olderPhysical := fun _ => 0
  unplacedPhysical := physical
  returnStatus := if returnPresent then 1 else 0

/-- Projection to the already established plain numerical state. The
degree alphabet is finite but its bin populations are unrestricted Nat. -/
def denseRefinedPlain {C : Type u} (width : Nat) (cache : DenseRefinedCache C) :
    LayerPlainProductionCacheData C where
  previousCones := cache.previousCones
  olderCones := cache.olderCones
  previousPhysical := cache.previousPhysical
  olderPhysical := densePlainCounts width cache.olderPhysical
  unplacedPhysical := cache.unplacedPhysical
  returnStatus := cache.returnStatus

/-- The unplaced budget is independent of the representation and counts
only unplaced cones, physical vertices and an unplaced virtual return. -/
def denseRefinedRemaining {C : Type u} (cones : FiniteListing C)
    (width : Nat) (cache : DenseRefinedCache C) : Nat :=
  layerPlainProductionCacheRemaining cones (denseRefinedPlain width cache)

/-- Direct validity of the histogram cache. Positivity and uniqueness of
stored entries are intrinsic to histograms, not extra hypotheses. Degree
support and the optional-return guard are otherwise unchanged. -/
structure DenseRefinedValid {C : Type u} (cones : FiniteListing C)
    (focus : C → Option C) (width : Nat) (cache : DenseRefinedCache C) : Prop where
  plain : LayerPlainProductionCacheValid focus (denseRefinedPlain width cache)
  returnSupport : ∀ tag, 0<cache.olderPhysical tag → tag.snd=true → cache.returnStatus=2
  remainingBound : denseRefinedRemaining cones width cache≤width
  degreeBound : DenseDegreeSupport (width-denseRefinedRemaining cones width cache) cache.olderPhysical

end ReducibleFlow.Statement
