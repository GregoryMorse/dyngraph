module
public import LayerSieveModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u v w

theorem layer_kernel_native {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) (weight : LayerIncomingConfiguration profiles → Int) :
    layerKernel vertices frees profiles weight =
      ((layerEnabledRegimeAssignmentListing vertices profiles).elements.map (fun regimes =>
        layerRegimeAssignmentSign vertices regimes.val *
          ((layerRegimeConfigurationListing vertices frees profiles regimes.val).elements.map
            (fun config => weight config.val)).sum)).sum := by
  letI := layer_assignments_finite vertices profiles
  unfold layerKernel
  rw [listing_sum (layerEnabledRegimeAssignmentListing vertices profiles)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro regimes _
  letI := layer_configurations_finite vertices frees profiles regimes.val
  rw [listing_sum (layerRegimeConfigurationListing vertices frees profiles regimes.val)]

theorem layer_good_mass_native {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) (weight : LayerIncomingConfiguration profiles → Int) :
    layerGoodMass vertices frees profiles weight =
      ((layerGoodConfigurationListing vertices frees profiles).elements.map (fun config => weight config.val)).sum := by
  letI := layer_good_finite vertices frees profiles
  unfold layerGoodMass
  rw [listing_sum (layerGoodConfigurationListing vertices frees profiles)]

theorem layer_assembly_mass_native {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int) :
    layerAssemblyMass cones frees forest allowed ret weight =
      ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map (fun assembly => weight assembly.val.val)).sum := by
  letI := layer_assemblies_finite cones frees forest allowed ret
  unfold layerAssemblyMass
  rw [listing_sum (fixedFocusLevelAssemblyListing cones frees forest allowed ret)]

theorem layer_allowed_native {C : Type u} {F : Type v} {V : Type w}
    (profiles : V → LayerIncomingProfile C F) (regimes : V → LayerIncomingRegime) (f : F) (target : V) :
    layerRowAllowed (profiles target) (regimes target) f ↔ LayerRegimeFreeAllowed profiles regimes f target := by
  cases shape : regimes target <;> simp [layerRowAllowed, LayerRegimeFreeAllowed, shape]

theorem layer_direct_bit_native (regime : LayerIncomingRegime) :
    layerDirectBit regime = layerRegimeDirectBit regime := by
  cases regime <;> rfl

def layer_source_row_equiv {C : Type u} {F : Type v} {V : Type w}
    (profiles : V → LayerIncomingProfile C F) (regimes : V → LayerIncomingRegime) :
    LayerSourceRows profiles regimes ≃ LayerRegimeSourceRows profiles regimes where
  toFun rows f target := rows f ⟨target.val, (layer_allowed_native profiles regimes f target.val).mpr target.property⟩
  invFun rows f target := rows f ⟨target.val, (layer_allowed_native profiles regimes f target.val).mp target.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem layer_source_columns_native {C : Type u} {F : Type v} {V : Type w}
    (profiles : V → LayerIncomingProfile C F) (regimes : V → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled profiles regimes)
    (firstEmpty : ∀ target, regimes target = .first → ∀ c, ¬ (profiles target).forced c)
    (rows : LayerSourceRows profiles regimes) :
    layerSourceColumns profiles regimes rows =
      (freeMatrixToRegimeConfiguration profiles regimes enabled firstEmpty
        (regimeSourceRowsToMatrix profiles regimes (layer_source_row_equiv profiles regimes rows))).val := by
  funext target
  apply Subtype.ext
  apply layer_incoming_bits_ext
  · exact layer_direct_bit_native (regimes target)
  · funext f
    apply propext
    constructor
    · rintro ⟨member, edge⟩
      exact ⟨(layer_allowed_native profiles regimes f target).mp member, edge⟩
    · rintro ⟨member, edge⟩
      exact ⟨(layer_allowed_native profiles regimes f target).mpr member, edge⟩

theorem layer_row_kernel_native {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int) :
    layerRowKernel cones frees plan weight =
      ((layerEnabledRegimeAssignmentListing (layerPlacedNodeListing cones frees plan) (layerPrefixProfile plan)).elements.map
        (fun regimes => layerRegimeAssignmentSign (layerPlacedNodeListing cones frees plan) regimes.val *
          ((layerRegimeSourceRowsListing frees (layerPlacedNodeListing cones frees plan) (layerPrefixProfile plan) regimes.val).elements.map
            (fun rows => weight (layerPrefixGraphFromOptional plan
              ((layerIncomingOptionalEdgeLabels (layerPrefixProfile plan)).forward
                (freeMatrixToRegimeConfiguration (layerPrefixProfile plan) regimes.val regimes.property
                  (layer_prefix_first_regime_no_forced plan regimes.val regimes.property)
                  (regimeSourceRowsToMatrix (layerPrefixProfile plan) regimes.val rows)).val)))).sum)).sum := by
  letI := layer_assignments_finite (layerPlacedNodeListing cones frees plan) (layerPrefixProfile plan)
  unfold layerRowKernel
  rw [listing_sum (layerEnabledRegimeAssignmentListing (layerPlacedNodeListing cones frees plan) (layerPrefixProfile plan))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro regimes _
  letI := layer_rows_finite (layerPlacedNodeListing cones frees plan) frees (layerPrefixProfile plan) regimes.val
  letI : Fintype (LayerSourceRows (layerPrefixProfile plan) regimes.val) := Fintype.ofFinite _
  let nativeListing := layerRegimeSourceRowsListing frees (layerPlacedNodeListing cones frees plan) (layerPrefixProfile plan) regimes.val
  letI : Finite (LayerRegimeSourceRows (layerPrefixProfile plan) regimes.val) := by
    letI := Fintype.ofList nativeListing.elements nativeListing.complete
    infer_instance
  letI : Fintype (LayerRegimeSourceRows (layerPrefixProfile plan) regimes.val) := Fintype.ofFinite _
  apply congrArg (fun total => layerRegimeAssignmentSign (layerPlacedNodeListing cones frees plan) regimes.val * total)
  rw [← listing_sum nativeListing]
  unfold populationSum
  let sourceWeight := fun rows : LayerSourceRows (layerPrefixProfile plan) regimes.val =>
    weight (layerPrefixGraphFromOptional plan ((layerIncomingOptionalEdgeLabels (layerPrefixProfile plan)).forward
      (layerSourceColumns (layerPrefixProfile plan) regimes.val rows)))
  let targetWeight := fun rows : LayerRegimeSourceRows (layerPrefixProfile plan) regimes.val =>
    weight (layerPrefixGraphFromOptional plan ((layerIncomingOptionalEdgeLabels (layerPrefixProfile plan)).forward
      (freeMatrixToRegimeConfiguration (layerPrefixProfile plan) regimes.val regimes.property
        (layer_prefix_first_regime_no_forced plan regimes.val regimes.property)
        (regimeSourceRowsToMatrix (layerPrefixProfile plan) regimes.val rows)).val))
  exact Fintype.sum_equiv (layer_source_row_equiv (layerPrefixProfile plan) regimes.val) sourceWeight targetWeight (fun rows => by
    dsimp only [sourceWeight, targetWeight]
    rw [layer_source_columns_native (layerPrefixProfile plan) regimes.val regimes.property
      (layer_prefix_first_regime_no_forced plan regimes.val regimes.property)])

theorem layer_whole_kernel_correct {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c) :
    layerWholeKernel cones frees forest ret weight = layerAssemblyMass cones frees forest allowed ret weight := by
  letI := layer_positions_finite cones frees forest
  unfold layerWholeKernel
  rw [listing_sum (fullLayerPositionListing cones frees forest), layer_assembly_mass_native]
  simp_rw [layerPrefixKernel, layer_kernel_native]
  exact full_layer_enabled_sieve_weighted_sum cones frees forest allowed ret portals weight

theorem layer_evaluator_correct {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int) :
    layerEvaluator cones frees forest allowed ret weight = layerAssemblyMass cones frees forest allowed ret weight := by
  unfold layerEvaluator
  split
  · exact layer_whole_kernel_correct cones frees forest allowed ret weight (by assumption)
  · rw [layer_assembly_mass_native, invalid_portal_fixed_focus_weighted_sum cones frees forest allowed ret (by assumption) weight]

theorem layer_sieve_package : LayerSieveSpecification.{u, v, w} := by
  constructor
  · intro C F profile bits
    letI := layer_regimes_finite
    rw [listing_sum layerIncomingRegimeListing]
    exact layer_incoming_regime_indicator profile bits
  · intro C F V vertices frees profiles weight
    rw [layer_kernel_native, layer_good_mass_native]
    exact layer_enabled_regime_weighted_sieve vertices frees profiles weight
  · intro C F cones frees plan weight
    letI := layer_prefix_finite cones frees plan
    unfold layerPrefixKernel layerPrefixMass
    rw [layer_kernel_native, listing_sum (layerGoodPrefixGraphListing cones frees plan)]
    exact layer_prefix_enabled_regime_weighted_sieve cones frees plan weight
  · intro C F cones frees plan weight
    rw [layer_row_kernel_native]
    unfold layerPrefixKernel
    rw [layer_kernel_native]
    let observe : LayerIncomingConfiguration (layerPrefixProfile plan) → Int := fun config =>
      weight (layerPrefixGraphFromOptional plan ((layerIncomingOptionalEdgeLabels (layerPrefixProfile plan)).forward config))
    exact (layer_prefix_enabled_source_row_sieve cones frees plan observe).trans
      (layer_enabled_regime_weighted_sieve (layerPlacedNodeListing cones frees plan) frees (layerPrefixProfile plan) observe).symm
  · intro C F cones frees forest allowed ret weight portals
    exact layer_whole_kernel_correct cones frees forest allowed ret weight portals
  · intro C F cones frees forest allowed ret weight invalid
    rw [layer_assembly_mass_native]
    exact invalid_portal_fixed_focus_weighted_sum cones frees forest allowed ret invalid weight
  · exact layer_evaluator_correct
  · intro C F cones frees forest allowed ret
    rw [layer_evaluator_correct, layer_assembly_mass_native, finite_listing_ones_integer, native_card_eq_nat_card]

#print axioms layer_sieve_package
end ReducibleFlow.Statement
