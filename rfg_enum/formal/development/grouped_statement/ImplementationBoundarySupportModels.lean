module
public import StandardStatisticsModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u v w

/-- Exact separated implementation fields; not assumptions of the public theorem. -/
structure LayerImplementationLaws : Prop where
  sourceRows : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int),
    factoredLayerRowPrefix cones frees plan weight=factoredLayerPrefix cones frees plan weight

/-- Exact separated implementation fields; not assumptions of the public theorem. -/
structure PlainImplementationLaws : Prop where
  recurrence : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C),
    Acyclic (fun a b => focus a=some b) →
    ∀ (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) key,
      populationTowerScalarValue cones focus cache key=scalarTerminalValue cones cache key +
        populationTowerCheckedStep cones focus cache valid (fun child _ leaf => populationTowerScalarValue cones focus child leaf) key
  fuel : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C),
    Acyclic (fun a b => focus a=some b) →
    ∀ fuel (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) key,
      layerPlainProductionCacheRemaining cones cache≤fuel →
        populationTowerScalarFuel cones focus fuel cache key=populationTowerScalarValue cones focus cache key
  smaller : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (first second : LayerPlainProductionLookup focus),
    (∀ child childValid leaf, layerPlainProductionCacheRemaining cones child<layerPlainProductionCacheRemaining cones cache →
      first child childValid leaf=second child childValid leaf) →
    ∀ key, populationTowerCheckedStep cones focus cache valid first key=populationTowerCheckedStep cones focus cache valid second key

/-- Exact separated implementation fields; not assumptions of the public theorem. -/
structure RefinedImplementationLaws : Prop where
  recurrence : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C),
    Acyclic (fun a b => focus a=some b) → ∀ width (cache : DenseRefinedCache C)
    (valid : DenseRefinedValid cones focus width cache) key histogram,
    denseRefinedValue cones focus width cache key histogram=denseTerminalValue cones width cache key histogram+
      denseRefinedStep cones focus width cache (denseRefinedValue cones focus width) key histogram
  fuel : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C),
    Acyclic (fun a b => focus a=some b) → ∀ width fuel (cache : DenseRefinedCache C)
    (valid : DenseRefinedValid cones focus width cache) key histogram,
    denseRefinedRemaining cones width cache≤fuel →
      denseRefinedFuel cones focus width fuel cache key histogram=denseRefinedValue cones focus width cache key histogram
  smaller : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) width
    (cache : DenseRefinedCache C) (valid : DenseRefinedValid cones focus width cache)
    (first second : DenseRefinedLookup C),
    (∀ child (childValid : DenseRefinedValid cones focus width child),
      denseRefinedRemaining cones width child<denseRefinedRemaining cones width cache →
      ∀ key histogram, first child key histogram=second child key histogram) →
    ∀ key histogram, denseRefinedStep cones focus width cache first key histogram=
      denseRefinedStep cones focus width cache second key histogram

/-- Exact separated implementation fields; not assumptions of the public theorem. -/
structure RecursiveImplementationLaws : Prop where
  fuel : ∀ fuel dimension, dimension<fuel → ∀ marks children returned target,
    populationTowerLevelFuel fuel dimension marks children returned target=
      populationTowerLevelValue dimension marks children returned target

/-- Exact separated implementation fields; not assumptions of the public theorem. -/
structure ClosedTowerImplementationLaws : Prop where
  fuel : ∀ fuel size marks entry depth hist, size≤fuel →
    populationClosedTowerFuel fuel size marks entry depth hist=populationClosedTowerW size marks entry depth hist

/-- The nine separated laws, preserving the complete original proof interface. -/
structure StatisticsImplementationLaws : Prop where
  layerSieve : LayerImplementationLaws.{u,v}
  plainTransfer : PlainImplementationLaws.{u}
  refinedTransfer : RefinedImplementationLaws.{u}
  recursiveLevels : RecursiveImplementationLaws
  closedTowers : ClosedTowerImplementationLaws

end ReducibleFlow.Statement
