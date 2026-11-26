module
public import RefinedClassSums

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u
set_option maxHeartbeats 0

/-- The virtual return contributes exactly one degree-one, nonshooting tag
when present, never a physical source class or an independent escape bit. -/
def refinedReturnBin {C : Type u} (cache : LayerRefinedProductionCacheData C) (tag : Nat×Bool) : Nat :=
  if cache.returnStatus=1 ∨ cache.returnStatus=2 then if tag=(1,false) then 1 else 0 else 0

def refinedTerminalHistogram {C : Type u} (cache : LayerRefinedProductionCacheData C)
    (physical : LayerRefinedProductionClasses) : (Nat×Bool) → Nat :=
  fun tag => layerRefinedProductionClassHistogram physical tag + refinedReturnBin cache tag

/-- Complete terminal coefficient, with literal binomial escape splits. -/
def refinedTerminalValue {C : Type u} (cones : FiniteListing C) (cache : LayerRefinedProductionCacheData C)
    (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) : Int :=
  if layerPlainProductionCacheTerminalCheck cones (layerRefinedProductionCachePlain cache)=true then
    refinedEscapeMass (layerRefinedProductionCacheClasses cache) (fun physical =>
      if (0,0,false)=key then if refinedTerminalHistogram cache physical=histogram then 1 else 0 else 0)
  else 0

theorem refined_return_bin_native {C : Type u} (cache : LayerRefinedProductionCacheData C) :
    refinedReturnBin cache=levelReturnHistogram (layerRefinedCanonicalReturn cache) := by
  funext tag
  by_cases present : cache.returnStatus=1 ∨ cache.returnStatus=2 <;>
    simp [refinedReturnBin,layerRefinedCanonicalReturn,levelReturnHistogram,present]

theorem refined_terminal_body_native {C : Type u} (cache : LayerRefinedProductionCacheData C)
    (key : Nat×Nat×Bool) (histogram : (Nat×Bool) → Nat) :
    refinedEscapeMass (layerRefinedProductionCacheClasses cache) (fun physical =>
      if (0,0,false)=key then if refinedTerminalHistogram cache physical=histogram then 1 else 0 else 0)=
      weightedTableObservation (layerRefinedProductionFullTerminalTable cache) (layerRefinedProductionOutputTest key histogram) := by
  let test := fun full : (Nat×Bool) → Nat =>
    if (0,0,false)=key then if (fun tag => full tag+refinedReturnBin cache tag)=histogram then (1 : Int) else 0 else 0
  unfold layerRefinedProductionFullTerminalTable
  rw [weighted_table_compact_observation,weighted_table_pushforward_observation]
  have observations : (fun output : LayerRefinedProductionOutputKey =>
      layerRefinedProductionOutputTest key histogram
        (output.fst,layerRefinedProductionFullTerminalClasses cache output.snd))=
      (fun output => if output.fst=key then
        if refinedTerminalHistogram cache output.snd=histogram then 1 else 0 else 0) := by
    funext output
    unfold layerRefinedProductionOutputTest refinedTerminalHistogram
    rw [layer_refined_production_full_terminal_histogram,← refined_return_bin_native]
  rw [observations]
  unfold layerRefinedProductionCacheTerminalTable layerRefinedProductionCacheTerminalDictionary
  rw [weighted_table_pushforward_observation]
  change refinedEscapeMass (layerRefinedProductionCacheClasses cache)
      (fun physical => test (layerRefinedProductionClassHistogram physical))=
    weightedTableObservation (layerRefinedProductionEscapeDictionary
      (layerRefinedProductionClassDegreeCap (layerRefinedProductionCacheClasses cache))
      (layerRefinedProductionCacheClasses cache)) (fun physical => test (layerRefinedProductionClassHistogram physical))
  rw [layer_refined_production_escape_dictionary_observation _ _
    (layer_refined_production_class_degree_cap_bound _)]
  exact refined_escape_mass_native _ _

theorem refined_terminal_native {C : Type u} (cones : FiniteListing C)
    (cache : LayerRefinedProductionCacheData C) key histogram :
    refinedTerminalValue cones cache key histogram=
      weightedTableObservation (layerRefinedProductionZeroTable cones cache) (layerRefinedProductionOutputTest key histogram) := by
  unfold refinedTerminalValue layerRefinedProductionZeroTable
  split
  · rw [refined_terminal_body_native]
  · rfl

end ReducibleFlow.Statement
