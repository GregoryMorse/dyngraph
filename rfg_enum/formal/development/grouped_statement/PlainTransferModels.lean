module
public import PlainTransferArithmetic

/-! Mathematical compressed-layer recurrence. Memo storage and threading
remain in the supporting program theorem, not in this scalar specification. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u

/-- Direct count, return indegree and return-direct bit, with an explicit
Option eliminator so no unrelated tracked-degree coordinate is imported. -/
def plainOutputKey {C : Type u} {F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) : Nat×Nat×Bool :=
  (selectionSize cones.elements (fun c => data.direct (.inl c)) +
      selectionSize frees.elements (fun f => data.direct (.inr f)),
    Option.rec 0 (fun r => selectionSize frees.elements (fun f => data.freeEdges f (.inr r))) ret,
    Option.rec false (fun r => decide (data.direct (.inr r))) ret)

/-- The complete output fiber with the physical zero/positive terminal weight. -/
def plainOutputWeight {C : Type u} {F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (ret : Option F) (key : Nat×Nat×Bool) (data : LevelAssemblyData C F) : Int :=
  if plainOutputKey cones frees data ret=key then (levelPlainTerminalWeight frees data ret : Int) else 0

/-- Literal checked record sum, including all numeric incoming and outgoing
cell choices, with no supplied semantic count or continuation oracle. -/
def plainTransferFuel {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (fuel : Nat) : LayerPlainProductionLookup focus :=
  Nat.rec (fun cache _ key => layerPlainProductionZeroLookup cones cache key)
    (fun _ prior cache valid key => layerPlainProductionZeroLookup cones cache key +
      plainCheckedStep cones focus cache valid prior key) fuel

/-- The number of remaining vertices suffices for the complete count. -/
def plainTransferValue {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (cache : LayerPlainProductionCacheData C)
    (valid : LayerPlainProductionCacheValid focus cache) (key : Nat×Nat×Bool) : Int :=
  plainTransferFuel cones focus (layerPlainProductionCacheRemaining cones cache) cache valid key

/-- Reject an impossible portal configuration before invoking the recurrence. -/
def plainTransferRoot {C : Type u} {F : Type} [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C)
    (allowed : C → Prop) (ret : Option F) (key : Nat×Nat×Bool) : Int :=
  if ∀ c, ¬ allowed c → ∃ a, forest.val a=some c then
    plainTransferValue cones forest.val
      (layerPlainProductionRootCache C (frees.elements.length-bitValue ret.isSome) ret.isSome)
      (layer_plain_raw_root_cache_valid forest.val _ _) key else 0

/-- All valid numeric states, adequate iteration depths, strictly decreasing
dependencies, and equality to every actual assembly output coefficient. -/
structure PlainTransferSpecification : Prop where
  recurrence : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C),
    Acyclic (fun a b => focus a=some b) →
    ∀ (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) key,
      plainTransferValue cones focus cache valid key=layerPlainProductionZeroLookup cones cache key +
        plainCheckedStep cones focus cache valid (plainTransferValue cones focus) key
  fuel : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C),
    Acyclic (fun a b => focus a=some b) →
    ∀ fuel (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache) key,
      layerPlainProductionCacheRemaining cones cache≤fuel →
        plainTransferFuel cones focus fuel cache valid key=plainTransferValue cones focus cache valid key
  smaller : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) (valid : LayerPlainProductionCacheValid focus cache)
    (first second : LayerPlainProductionLookup focus),
    (∀ child childValid leaf, layerPlainProductionCacheRemaining cones child<layerPlainProductionCacheRemaining cones cache →
      first child childValid leaf=second child childValid leaf) →
    ∀ key, plainCheckedStep cones focus cache valid first key=
      plainCheckedStep cones focus cache valid second key
  root : ∀ {C : Type u} {F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) key,
    plainTransferRoot cones frees forest allowed ret key=
      layerAssemblyMass cones frees forest allowed ret (plainOutputWeight cones frees ret key)

end ReducibleFlow.Statement
