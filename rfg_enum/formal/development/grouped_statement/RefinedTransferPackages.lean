module
public import RefinedTransferModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u
set_option maxHeartbeats 0

theorem refined_transfer_zero_complete {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a=some b)) width
    (cache : LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus width cache)
    key histogram : refinedTransferZero cones cache key histogram=
      weightedTableLookup (layerRefinedProductionCacheRelativeSpec cones focus acyclic width cache 0 histogram) key :=
  (refined_terminal_native cones cache key histogram).trans
    (layer_refined_production_zero_table_spec cones focus acyclic width cache valid key histogram)

theorem refined_transfer_fuel_complete {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a=some b)) (width fuel : Nat)
    (cache : LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus width cache)
    key histogram (enough : layerRefinedProductionCacheRemaining cones cache≤fuel) :
    refinedTransferFuel cones focus width fuel cache key histogram=
      layerRefinedProductionCacheCompleteSpec cones focus acyclic width cache key histogram := by
  induction fuel generalizing cache key histogram with
  | zero =>
    have empty : layerRefinedProductionCacheRemaining cones cache=0 := Nat.eq_zero_of_le_zero enough
    rw [layer_refined_production_complete_numeric_recurrence cones focus acyclic width cache valid key histogram,
      layer_refined_production_empty_lookup_step cones focus width cache valid empty,Int.add_zero]
    exact refined_transfer_zero_complete cones focus acyclic width cache valid key histogram
  | succ fuel ih =>
    change refinedTransferZero cones cache key histogram +
      refinedRawStep cones focus width cache (refinedTransferFuel cones focus width fuel) key histogram=_
    rw [refined_raw_step_native cones focus width cache valid,
      layer_refined_production_complete_numeric_recurrence cones focus acyclic width cache valid key histogram,
      ← refined_transfer_zero_complete cones focus acyclic width cache valid key histogram]
    apply congrArg (fun term => refinedTransferZero cones cache key histogram+term)
    apply layer_refined_production_lookup_step_smaller_congr
    intro child childValid smaller leaf full
    exact ih child childValid leaf full (by omega)

theorem refined_transfer_value_complete {C : Type u} [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (acyclic : Acyclic (fun a b => focus a=some b)) width
    (cache : LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus width cache)
    key histogram : refinedTransferValue cones focus width cache key histogram=
      layerRefinedProductionCacheCompleteSpec cones focus acyclic width cache key histogram :=
  refined_transfer_fuel_complete cones focus acyclic width _ cache valid key histogram (Nat.le_refl _)

theorem refined_graph_weight_native {C : Type u} {F : Type} (cones : FiniteListing C) (frees : FiniteListing F)
    (ret : Option F) key histogram (data : LevelAssemblyData C F) :
    refinedGraphWeight cones frees ret key histogram data=
      if levelAssemblyPlainKey cones frees data ret=key then levelAssemblyFullRefinedWeight cones frees data ret histogram else 0 := by
  have keys : plainOutputKey cones frees data ret=levelAssemblyPlainKey cones frees data ret := by
    have splitDirect := layer_plain_selection_size_split cones frees data.direct
    cases ret <;> apply Prod.ext
    · exact splitDirect.symm
    · rfl
    · exact splitDirect.symm
    · rfl
  unfold refinedGraphWeight
  letI := refined_escapes_finite cones frees data ret
  rw [keys,listing_sum (levelFreeEscapeBitsListing cones frees data ret)]
  have histograms : ∀ escape : LevelFreeEscapeBits cones frees data ret,
      refinedGraphHistogram cones frees data ret escape=levelAssemblyFullHistogram cones frees data ret escape := by
    intro escape
    funext tag
    unfold refinedGraphHistogram levelAssemblyFullHistogram
    apply congrArg (selectionSize frees.elements)
    funext f
    rw [levelFreeRefinedKey,level_free_base_degree]
    cases ret <;> rfl
  simp only [histograms]
  rfl

theorem refined_transfer_root_native {C : Type u} {F : Type} [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C)
    (allowed : C → Prop) (ret : Option F) key histogram :
    refinedTransferRoot cones frees forest allowed ret key histogram=
      fixedFocusAssemblyFullRefinedTable cones frees forest allowed ret key histogram := by
  unfold refinedTransferRoot
  dsimp only
  split
  · rename_i portals
    rw [refined_transfer_value_complete cones forest.val forest.property _ _
      (layer_refined_production_raw_root_valid cones forest.val _ _)]
    exact (layer_refined_production_recursive_table_spec cones forest.val forest.property _ _ _ key histogram).symm.trans
      (layer_refined_production_root_fixed_focus_full_table cones frees forest allowed ret portals key histogram)
  · rename_i rejected
    exact (fixed_focus_assembly_full_refined_table_rejected cones frees forest allowed ret rejected key histogram).symm

theorem refined_transfer_package : RefinedTransferSpecification.{u} := by
  constructor
  · intro C inst cones focus acyclic width cache valid key histogram
    rw [refined_transfer_value_complete cones focus acyclic width cache valid,
      refined_raw_step_native cones focus width cache valid]
    have callbacks : layerRefinedProductionLookupStep cones focus width cache valid
        (fun child _ leaf full => refinedTransferValue cones focus width child leaf full) key histogram=
      layerRefinedProductionLookupStep cones focus width cache valid
        (fun child _ leaf full => layerRefinedProductionCacheCompleteSpec cones focus acyclic width child leaf full) key histogram := by
      apply layer_refined_production_lookup_step_smaller_congr
      intro child childValid _ leaf full
      exact refined_transfer_value_complete cones focus acyclic width child childValid leaf full
    rw [callbacks]
    exact (layer_refined_production_complete_numeric_recurrence cones focus acyclic width cache valid key histogram).trans
      (congrArg (fun term => term+_) (refined_transfer_zero_complete cones focus acyclic width cache valid key histogram).symm)
  · intro C inst cones focus acyclic width fuel cache valid key histogram enough
    exact (refined_transfer_fuel_complete cones focus acyclic width fuel cache valid key histogram enough).trans
      (refined_transfer_value_complete cones focus acyclic width cache valid key histogram).symm
  · intro C inst cones focus width cache valid first second same key histogram
    rw [refined_raw_step_native cones focus width cache valid,refined_raw_step_native cones focus width cache valid]
    exact layer_refined_production_lookup_step_smaller_congr cones focus width cache valid
      (fun child _ leaf full => first child leaf full) (fun child _ leaf full => second child leaf full) same key histogram
  · intro C F inst cones frees forest allowed ret key histogram
    rw [refined_transfer_root_native,layer_assembly_mass_native]
    unfold fixedFocusAssemblyFullRefinedTable fixedFocusAssemblyFullRefinedWeight
    apply congrArg List.sum
    apply List.map_congr_left
    intro assembly _
    exact (refined_graph_weight_native cones frees ret key histogram assembly.val.val).symm

end ReducibleFlow.Statement
