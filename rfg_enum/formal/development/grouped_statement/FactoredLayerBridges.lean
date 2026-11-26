module
public import FactoredLayerModels
public import LayerSievePackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u v w

theorem layer_boolean_factor_indicator {C : Type u} {F : Type v}
    (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) :
    layerBooleanFactor profile bits=if LayerColumnGood profile bits then 1 else 0 := by
  cases first : profile.first <;>
    by_cases forced : LayerForcedPrevious profile <;>
    by_cases chosen : LayerChosenPrevious profile bits <;>
    by_cases only : LayerOnlyConeIncoming profile bits <;>
    simp [layerBooleanFactor,LayerColumnGood,first,forced,chosen,only]

theorem factored_layer_mass {C : Type u} {F : Type v} {V : Type w}
    (vertices : FiniteListing V) (frees : FiniteListing F) (profiles : V → LayerIncomingProfile C F)
    (weight : LayerIncomingConfiguration profiles → Int) :
    factoredLayerKernel vertices frees profiles weight=layerGoodMass vertices frees profiles weight := by
  letI := layer_all_columns_finite vertices frees profiles
  unfold factoredLayerKernel
  rw [listing_sum (layerIncomingConfigurationListing vertices frees profiles),layer_good_mass_native]
  simp_rw [layer_boolean_factor_indicator,layer_indicator_product]
  change ((layerIncomingConfigurationListing vertices frees profiles).elements.map
    (fun config => (if LayerConfigurationGood profiles config then (1 : Int) else 0)*weight config)).sum=_
  have simplified : (fun config => (if LayerConfigurationGood profiles config then (1 : Int) else 0)*weight config)=
      (fun config => if LayerConfigurationGood profiles config then weight config else 0) := by
    funext config
    by_cases good : LayerConfigurationGood profiles config <;> simp [good]
  rw [simplified]
  exact (weighted_subtype_sum_integer (layerIncomingConfigurationListing vertices frees profiles)
    (LayerConfigurationGood profiles) weight).symm

theorem factored_layer_kernel_bridge {C : Type u} {F : Type v} {V : Type w}
    (vertices : FiniteListing V) (frees : FiniteListing F) (profiles : V → LayerIncomingProfile C F)
    (weight : LayerIncomingConfiguration profiles → Int) :
    factoredLayerKernel vertices frees profiles weight=layerKernel vertices frees profiles weight :=
  (factored_layer_mass vertices frees profiles weight).trans
    (layer_sieve_package.configurations vertices frees profiles weight).symm

theorem factored_layer_rows_bridge {C : Type u} {F : Type v} {V : Type w}
    (vertices : FiniteListing V) (frees : FiniteListing F) (profiles : V → LayerIncomingProfile C F)
    (weight : LayerIncomingConfiguration profiles → Int) :
    factoredLayerRows vertices frees profiles weight=factoredLayerKernel vertices frees profiles weight := by
  letI := layer_all_columns_finite vertices frees profiles
  letI := layer_all_rows_finite vertices frees profiles
  letI : Fintype (LayerIncomingConfiguration profiles) := Fintype.ofFinite _
  letI : Fintype (LayerEligibleOptionalEdges profiles) := Fintype.ofFinite _
  let labels := layerIncomingOptionalEdgeLabels profiles
  let bijection : LayerIncomingConfiguration profiles ≃ LayerEligibleOptionalEdges profiles :=
    ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse⟩
  let columnsWeight := fun config : LayerIncomingConfiguration profiles =>
    (vertices.elements.map (fun target => layerBooleanFactor (profiles target) (config target).val)).prod*weight config
  let rowsWeight := fun rows : LayerEligibleOptionalEdges profiles => columnsWeight (labels.backward rows)
  change populationSum rowsWeight=populationSum columnsWeight
  unfold populationSum
  exact (Fintype.sum_equiv bijection columnsWeight rowsWeight (fun config => by
    dsimp only [rowsWeight,bijection,Equiv.coe_fn_mk]
    rw [labels.left_inverse])).symm

theorem factored_layer_prefix_bridge {C : Type u} {F : Type v}
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int) :
    factoredLayerPrefix cones frees plan weight=layerPrefixKernel cones frees plan weight :=
  factored_layer_kernel_bridge _ _ _ _

theorem factored_layer_row_prefix_bridge {C : Type u} {F : Type v}
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int) :
    factoredLayerRowPrefix cones frees plan weight=layerRowKernel cones frees plan weight :=
  (factored_layer_rows_bridge _ _ _ _).trans ((factored_layer_prefix_bridge cones frees plan weight).trans
    (layer_sieve_package.{u,v,0}.sourceRows cones frees plan weight).symm)

theorem factored_layer_whole_bridge {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F) (weight : LevelAssemblyData C F → Int) :
    factoredLayerWhole cones frees forest ret weight=layerWholeKernel cones frees forest ret weight := by
  unfold factoredLayerWhole layerWholeKernel
  simp_rw [factored_layer_prefix_bridge]

theorem factored_layer_evaluator_bridge {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int) :
    factoredLayerEvaluator cones frees forest allowed ret weight=layerEvaluator cones frees forest allowed ret weight := by
  unfold factoredLayerEvaluator layerEvaluator
  rw [factored_layer_whole_bridge]

theorem factored_layer_column_bridge {C : Type u} {F : Type v}
    (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) :
    (letI := layer_regimes_finite; populationSum (layerIncomingRegimeWeight profile bits))=
      layerBooleanFactor profile bits :=
  (layer_sieve_package.{u,v,0}.column profile bits).trans (layer_boolean_factor_indicator profile bits).symm

end ReducibleFlow.Statement
