module
public import CompactTowerLevel

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u

/-- The compact scalar transition accepts the original proof-indexed
continuation. Invalid child caches have explicit zero extension; the
transition correctness theorem proves every used child valid. -/
def towerCheckedStep {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (_valid : LayerPlainProductionCacheValid focus cache)
    (lookup : LayerPlainProductionLookup focus) (key : Nat×Nat×Bool) : Int :=
  towerScalarStep cones focus cache (fun child leaf =>
    if valid : LayerPlainProductionCacheValid focus child then lookup child valid leaf else 0) key

/-- The same portal guard and initial numeric cache as the original plain
engine, evaluated by the scalar producer already used by closed towers. -/
def towerPlainRoot {C : Type u} {F : Type} [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C)
    (allowed : C → Prop) (ret : Option F) (key : Nat×Nat×Bool) : Int :=
  if ∀ c, ¬allowed c → ∃ a, forest.val a=some c then
    towerScalarValue cones forest.val
      (layerPlainProductionRootCache C (frees.elements.length-bitValue ret.isSome) ret.isSome) key
  else 0

/-- Every valid numeric cache, all sufficient fuel, strict child dependence,
and the complete physical root output law of the original plain engine. -/
structure TowerPlainSpecification : Prop where
  recurrence : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C),
    Acyclic (fun a b => focus a=some b) →
    ∀ (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) key,
      towerScalarValue cones focus cache key=scalarTerminalValue cones cache key +
        towerCheckedStep cones focus cache valid (fun child _ leaf => towerScalarValue cones focus child leaf) key
  fuel : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C),
    Acyclic (fun a b => focus a=some b) →
    ∀ fuel (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) key,
      layerPlainProductionCacheRemaining cones cache≤fuel →
        towerScalarFuel cones focus fuel cache key=towerScalarValue cones focus cache key
  smaller : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (first second : LayerPlainProductionLookup focus),
    (∀ child childValid leaf, layerPlainProductionCacheRemaining cones child<layerPlainProductionCacheRemaining cones cache →
      first child childValid leaf=second child childValid leaf) →
    ∀ key, towerCheckedStep cones focus cache valid first key=towerCheckedStep cones focus cache valid second key
  root : ∀ {C : Type u} {F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) key,
    towerPlainRoot cones frees forest allowed ret key=
      layerAssemblyMass cones frees forest allowed ret (plainOutputWeight cones frees ret key)

end ReducibleFlow.Statement
