module
/- Closed evaluator correspondence for every valid internal state. -/
public import DenseHistogramRecordPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u

/-- Every finite iteration, before the saturation bound, agrees exactly
with the original evaluator. The proof uses only valid smaller child reads,
not an assumption that arbitrary histograms have graph realizations. -/
theorem dense_refined_fuel_encode {C : Type u} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (width fuel : Nat)
    (cache : LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus width cache)
    key histogram :
    denseRefinedFuel cones focus width fuel (denseRefinedEncode cache) key histogram=
      populationSharedRefinedFuel cones focus width fuel cache key histogram := by
  induction fuel generalizing cache key histogram with
  | zero => exact dense_terminal_value_native cones focus width cache valid key histogram
  | succ fuel ih =>
    change denseTerminalValue cones width (denseRefinedEncode cache) key histogram+
      denseRefinedStep cones focus width (denseRefinedEncode cache) (denseRefinedFuel cones focus width fuel) key histogram=
      refinedTransferZero cones cache key histogram+
        populationSharedRefinedStep cones focus width cache (populationSharedRefinedFuel cones focus width fuel) key histogram
    rw [dense_terminal_value_native cones focus width cache valid,
      dense_refined_step_encode cones focus width cache valid]
    apply congrArg (fun value => refinedTransferZero cones cache key histogram+value)
    apply population_shared_refined_package.smaller cones focus width cache valid
    intro child childValid _ leaf full
    exact ih child childValid leaf full

theorem dense_refined_value_encode {C : Type u} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (width : Nat)
    (cache : LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus width cache)
    key histogram :
    denseRefinedValue cones focus width (denseRefinedEncode cache) key histogram=
      populationSharedRefinedValue cones focus width cache key histogram := by
  unfold denseRefinedValue populationSharedRefinedValue
  rw [dense_refined_remaining_encode]
  exact dense_refined_fuel_encode cones focus width _ cache valid key histogram

theorem dense_refined_root_native {C : Type u} {F : Type} [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C)
    (allowed : C → Prop) (ret : Option F) key histogram :
    denseRefinedRootValue cones frees forest allowed ret key histogram=
      populationSharedRefinedRoot cones frees forest allowed ret key histogram := by
  unfold denseRefinedRootValue populationSharedRefinedRoot
  dsimp only
  rw [←dense_refined_root_encode C (frees.elements.length-bitValue ret.isSome) ret.isSome]
  simp only [dense_refined_remaining_encode]
  split
  · exact dense_refined_value_encode cones forest.val _ _
      (layer_refined_production_raw_root_valid cones forest.val _ _) key histogram
  · rfl

/-- Exact physical root counts at every size and every complete output
histogram, including rejected portal choices and the optional return. -/
theorem dense_refined_root_physical {C : Type u} {F : Type} [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C)
    (allowed : C → Prop) (ret : Option F) key histogram :
    denseRefinedRootValue cones frees forest allowed ret key histogram=
      layerAssemblyMass cones frees forest allowed ret (refinedGraphWeight cones frees ret key histogram) :=
  (dense_refined_root_native cones frees forest allowed ret key histogram).trans
    (population_shared_refined_package.root cones frees forest allowed ret key histogram)

end ReducibleFlow.Statement
