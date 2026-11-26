module
public import RefinedTransferArithmetic
public import RefinedTransferTerminal

/-! Complete degree/return-shot numeric transfer, without enumerating graph
histories. The mathematical output includes each independent escape bit. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u

theorem refined_escapes_finite {C : Type u} {F : Type} (cones : FiniteListing C)
    (frees : FiniteListing F) (data : LevelAssemblyData C F) (ret : Option F) :
    Finite (LevelFreeEscapeBits cones frees data ret) := by
  let listing := levelFreeEscapeBitsListing cones frees data ret
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

/-- Full degrees are internal non-return degree plus the selected exit bit;
the independent return-shot flag is read directly from the optional return. -/
def refinedGraphHistogram {C : Type u} {F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (escape : LevelFreeEscapeBits cones frees data ret) : (Nat×Bool) → Nat :=
  fun tag => selectionSize frees.elements (fun f =>
    (levelNonReturnDegree cones frees data ret f+bitValue (escape.val f),
      Option.rec false (fun r => decide (data.freeEdges f (.inr r))) ret)=tag)

/-- Exact full-histogram fiber of the original graph assembly, with all
physical escape bits and the optional virtual return accounted for once. -/
def refinedGraphWeight {C : Type u} {F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (ret : Option F) (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) (data : LevelAssemblyData C F) : Int :=
  letI := refined_escapes_finite cones frees data ret
  if plainOutputKey cones frees data ret=key then
    populationSum (fun escape : LevelFreeEscapeBits cones frees data ret =>
      if refinedGraphHistogram cones frees data ret escape=histogram then (1 : Int) else 0)
  else 0

/-- Literal numerical terminal output, including the full degree histogram. -/
def refinedTransferZero {C : Type u} (cones : FiniteListing C) (cache : LayerRefinedProductionCacheData C)
    (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  refinedTerminalValue cones cache key histogram

/-- Closed finite iteration. No semantic future-count function is an input. -/
def refinedTransferFuel {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (width : Nat) (fuel : Nat) : RefinedRawLookup C :=
  Nat.rec (fun cache key histogram => refinedTransferZero cones cache key histogram)
    (fun _ prior cache key histogram => refinedTransferZero cones cache key histogram +
      refinedRawStep cones focus width cache prior key histogram) fuel

def refinedTransferValue {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (width : Nat) (cache : LayerRefinedProductionCacheData C)
    (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  refinedTransferFuel cones focus width (layerRefinedProductionCacheRemaining cones cache) cache key histogram

/-- Guard portal compatibility before entering the actual zero-prefix cache. -/
def refinedTransferRoot {C : Type u} {F : Type} [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C)
    (allowed : C → Prop) (ret : Option F) (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  let cache := layerRefinedProductionRootCache C (frees.elements.length-bitValue ret.isSome) ret.isSome
  if ∀ c, ¬ allowed c → ∃ a, forest.val a=some c then
    refinedTransferValue cones forest.val (layerRefinedProductionCacheRemaining cones cache) cache key histogram else 0

structure RefinedTransferSpecification : Prop where
  recurrence : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C),
    Acyclic (fun a b => focus a=some b) → ∀ width (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus width cache) key histogram,
    refinedTransferValue cones focus width cache key histogram=refinedTransferZero cones cache key histogram +
      refinedRawStep cones focus width cache (refinedTransferValue cones focus width) key histogram
  fuel : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C),
    Acyclic (fun a b => focus a=some b) → ∀ width fuel (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus width cache) key histogram,
    layerRefinedProductionCacheRemaining cones cache≤fuel →
      refinedTransferFuel cones focus width fuel cache key histogram=
        refinedTransferValue cones focus width cache key histogram
  smaller : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) width
    (cache : LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus width cache)
    (first second : RefinedRawLookup C),
    (∀ child (childValid : LayerRefinedProductionCacheValid cones focus width child),
      layerRefinedProductionCacheRemaining cones child<layerRefinedProductionCacheRemaining cones cache →
      ∀ key histogram, first child key histogram=second child key histogram) →
    ∀ key histogram, refinedRawStep cones focus width cache first key histogram=
      refinedRawStep cones focus width cache second key histogram
  root : ∀ {C : Type u} {F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) key histogram,
    refinedTransferRoot cones frees forest allowed ret key histogram=
      layerAssemblyMass cones frees forest allowed ret (refinedGraphWeight cones frees ret key histogram)

end ReducibleFlow.Statement
