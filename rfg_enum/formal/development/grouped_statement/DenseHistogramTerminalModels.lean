module
/- Closed terminal coefficient for the direct histogram cache. -/
public import DenseHistogramEscapeModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u

/-- An optional placed/unplaced virtual return contributes one degree-one
nonshooting output, not an independently selected physical exit bit. -/
def denseReturnBin (status : Nat) (tag : Nat×Bool) : Nat :=
  if status=1 ∨ status=2 then if tag=(1,false) then 1 else 0 else 0

/-- The complete terminal coefficient, including forced degree-zero exits,
every other independent physical exit choice and the optional return. The
output histogram is NOT clipped at width: degree width+1 is retained. -/
def denseTerminalValue {C : Type u} (cones : FiniteListing C) (width : Nat)
    (cache : DenseRefinedCache C) (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  if layerPlainProductionCacheTerminalCheck cones (denseRefinedPlain width cache)=true then
    denseTerminalEscapeMass width cache.previousPhysical cache.olderPhysical (fun output =>
      if (0,0,false)=key then
        if (fun tag => output.fst tag+denseReturnBin cache.returnStatus tag)=histogram then 1 else 0
      else 0)
  else 0

end ReducibleFlow.Statement
