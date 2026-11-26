module
public import RefinedTransferModels
public import CompactTowerLevel

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u

/-- Full degree/return-shot record, using the same signed incoming scalar
packet as plain transfer and towers. Outgoing refined class correlations,
both canonicalization bounds and the exact shifted child read are retained. -/
def sharedRefinedRecord {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (width : Nat) (cache : LayerRefinedProductionCacheData C)
    (record : LayerPlainProductionRecord cones focus (layerRefinedProductionCachePlain cache))
    (lookup : RefinedRawLookup C) (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  let chosen := record.val.fst.fst
  let fresh := record.val.snd.val
  let pickedReturn := record.val.fst.snd
  if layerPlainProductionCacheFirstCheck cones (layerRefinedProductionCachePlain cache)=true then
    refinedRawObservation lookup key histogram
      (layerRefinedProductionInitialTransition cones cache chosen fresh pickedReturn)
  else scalarIncomingMass cones focus (layerRefinedProductionCachePlain cache) chosen fresh pickedReturn
    (fun summary => refinedFixedClassMass cones width cache chosen fresh pickedReturn summary
      (fun outcome => refinedRawObservation lookup key histogram
        (layerRefinedProductionClassTransition cache chosen fresh pickedReturn summary outcome)))

/-- Sum every legal numeric record exactly once, with its original fresh-
label binomial. Finiteness is a proof, not an enumeration/count input. -/
def sharedRefinedStep {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (width : Nat) (cache : LayerRefinedProductionCacheData C)
    (lookup : RefinedRawLookup C) (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  letI := scalar_records_finite cones focus (layerRefinedProductionCachePlain cache)
  populationSum (fun record : LayerPlainProductionRecord cones focus (layerRefinedProductionCachePlain cache) =>
    (Binomial cache.unplacedPhysical record.val.snd.val : Int) *
      sharedRefinedRecord cones focus width cache record lookup key histogram)

/-- Closed finite iteration, with the unchanged complete terminal escape
and optional-return coefficient. No future count is a supplied parameter. -/
def sharedRefinedFuel {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (width fuel : Nat) : RefinedRawLookup C :=
  Nat.rec (fun cache key histogram => refinedTransferZero cones cache key histogram)
    (fun _ prior cache key histogram => refinedTransferZero cones cache key histogram +
      sharedRefinedStep cones focus width cache prior key histogram) fuel

def sharedRefinedValue {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (width : Nat) (cache : LayerRefinedProductionCacheData C)
    (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  sharedRefinedFuel cones focus width (layerRefinedProductionCacheRemaining cones cache) cache key histogram

def sharedRefinedRoot {C : Type u} {F : Type} [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C)
    (allowed : C → Prop) (ret : Option F) (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  let cache := layerRefinedProductionRootCache C (frees.elements.length-bitValue ret.isSome) ret.isSome
  if ∀ c, ¬allowed c → ∃ a, forest.val a=some c then
    sharedRefinedValue cones forest.val (layerRefinedProductionCacheRemaining cones cache) cache key histogram else 0

/-- All four original refined-transfer clauses, for arbitrary valid
internal states and full physical histograms, not just a marginal count. -/
structure SharedRefinedSpecification : Prop where
  recurrence : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C),
    Acyclic (fun a b => focus a=some b) → ∀ width (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus width cache) key histogram,
    sharedRefinedValue cones focus width cache key histogram=refinedTransferZero cones cache key histogram +
      sharedRefinedStep cones focus width cache (sharedRefinedValue cones focus width) key histogram
  fuel : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C),
    Acyclic (fun a b => focus a=some b) → ∀ width fuel (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus width cache) key histogram,
    layerRefinedProductionCacheRemaining cones cache≤fuel →
      sharedRefinedFuel cones focus width fuel cache key histogram=sharedRefinedValue cones focus width cache key histogram
  smaller : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) width
    (cache : LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus width cache)
    (first second : RefinedRawLookup C),
    (∀ child (childValid : LayerRefinedProductionCacheValid cones focus width child),
      layerRefinedProductionCacheRemaining cones child<layerRefinedProductionCacheRemaining cones cache →
      ∀ key histogram, first child key histogram=second child key histogram) →
    ∀ key histogram, sharedRefinedStep cones focus width cache first key histogram=
      sharedRefinedStep cones focus width cache second key histogram
  root : ∀ {C : Type u} {F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) key histogram,
    sharedRefinedRoot cones frees forest allowed ret key histogram=
      layerAssemblyMass cones frees forest allowed ret (refinedGraphWeight cones frees ret key histogram)

end ReducibleFlow.Statement
