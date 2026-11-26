module
public import LayerPlainProductionMemoEvaluate
public import LayerProductionFixedFocusQuery
public import LayerSieveModels

/-! The actual six-field compressed plain evaluator. Its checked numeric
transition and terminal function are concrete source computations. The
mathematical recurrence does not reconstruct labeled histories or futures. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u

/-- One shared transition dictionary drives both scalar iteration and memo
evaluation; equal child states and offsets are coalesced before use. -/
def compressedPlainStep {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache)
    (lookup : LayerPlainProductionLookup focus) (key : Nat×Nat×Bool) : Int :=
  weightedTableObservation (layerPlainProductionCompactChildTable cones focus cache valid)
    (layerPlainProductionChildObservation cones focus cache lookup key)

/-- Cumulative iteration of the literal terminal plus checked numeric step. -/
def compressedPlainFuel {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (fuel : Nat) : LayerPlainProductionLookup focus :=
  Nat.rec (fun cache _ key => layerPlainProductionZeroLookup cones cache key)
    (fun _ prior cache valid key => layerPlainProductionZeroLookup cones cache key +
      compressedPlainStep cones focus cache valid prior key) fuel

/-- The number of unplaced nodes supplies sufficient iteration depth. -/
def compressedPlainValue {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (key : Nat×Nat×Bool) : Int :=
  compressedPlainFuel cones focus (layerPlainProductionCacheRemaining cones cache) cache valid key

/-- A warm memo is valid exactly when every stored key equals the closed
numeric evaluator, not an unspecified semantic future-count function. -/
def CompressedPlainMemoValid {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (memo : LayerPlainProductionMemo focus) : Prop :=
  ∀ entry, entry ∈ memo → ∀ key, weightedTableLookup entry.table key=
    compressedPlainValue cones focus entry.cache entry.valid key

/-- Guard the genuine portal obstruction before constructing the numeric
initial state. The virtual return is not counted as a physical free. -/
def compressedPlainRoot {C : Type u} {F : Type} [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C)
    (allowed : C → Prop) (ret : Option F) (key : Nat×Nat×Bool) : Int :=
  if ∀ c, ¬ allowed c → ∃ a, forest.val a=some c then
    compressedPlainValue cones forest.val
      (layerPlainProductionRootCache C (frees.elements.length-bitValue ret.isSome) ret.isSome)
      (layer_plain_raw_root_cache_valid forest.val _ _) key else 0

/-- All valid caches, arbitrary histories, adequate fuel, strictly smaller
queries and every independent fixed-focus assembly output are retained. -/
structure PlainCompressedSpecification : Prop where
  recurrence : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C),
    Acyclic (fun a b => focus a=some b) →
    ∀ (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) key,
      compressedPlainValue cones focus cache valid key=layerPlainProductionZeroLookup cones cache key +
        compressedPlainStep cones focus cache valid (compressedPlainValue cones focus) key
  fuel : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C),
    Acyclic (fun a b => focus a=some b) →
    ∀ fuel (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) key,
      layerPlainProductionCacheRemaining cones cache≤fuel →
        compressedPlainFuel cones focus fuel cache valid key=compressedPlainValue cones focus cache valid key
  smaller : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (first second : LayerPlainProductionLookup focus),
    (∀ child childValid leaf, layerPlainProductionCacheRemaining cones child<layerPlainProductionCacheRemaining cones cache →
      first child childValid leaf=second child childValid leaf) →
    ∀ key, compressedPlainStep cones focus cache valid first key=
      compressedPlainStep cones focus cache valid second key
  root : ∀ {C : Type u} {F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) key,
    compressedPlainRoot cones frees forest allowed ret key=
      layerAssemblyMass cones frees forest allowed ret (levelPlainDataWeight cones frees ret key)
  memo : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a=some b))
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (memo : LayerPlainProductionMemo focus), CompressedPlainMemoValid cones focus memo →
    (∀ key, weightedTableLookup (layerPlainProductionMemoEvaluate cones focus cache valid memo).fst key=
      compressedPlainValue cones focus cache valid key) ∧
      CompressedPlainMemoValid cones focus (layerPlainProductionMemoEvaluate cones focus cache valid memo).snd

end ReducibleFlow.Statement
