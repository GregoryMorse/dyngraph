module
public import CompleteLayerScheduleBijection
public import RetainedForestSieve

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

/-- Decode a raw edge configuration only for weighting. This operation
does not presume that a negatively signed regime is already a valid assembly. -/
def fullLayerRawAssemblyData (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F)
    (position : FullLayerPosition cones frees forest)
    (E : Option (LayerPlacedNode (fullLayerPositionPlan cones frees forest ret position)) →
      Option (LayerPlacedNode (fullLayerPositionPlan cones frees forest ret position)) → Prop) :
    LevelAssemblyData C F where
  focus := forest.val
  freeEdges := fun f v => E (some ⟨.inr f, position.property.1 (.inr f)⟩)
    (some ⟨v, position.property.1 v⟩)
  direct := fun v => E none (some ⟨v, position.property.1 v⟩)

/-- Exact sum over complete rank functions, for every weight on the
actual focus, free matrix, and direct set. -/
theorem full_layer_position_weighted_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (weight : LevelAssemblyData C F → Int) :
    ((fullLayerPositionListing cones frees forest).elements.map (fun position =>
      ((layerGoodPrefixGraphListing cones frees (fullLayerPositionPlan cones frees forest ret position)).elements.map
        (fun graph => weight (fullLayerRawAssemblyData cones frees forest ret position graph.val.val))).sum)).sum =
      ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map
        (fun assembly => weight assembly.val.val)).sum := by
  have expand := weighted_sigma_sum_integer (fullLayerPositionListing cones frees forest)
    (fun position => layerGoodPrefixGraphListing cones frees (fullLayerPositionPlan cones frees forest ret position))
    (fun schedule => weight (scheduleToFixedFocusAssembly cones frees forest allowed ret portals schedule).val.val)
  have actual := full_layer_schedule_weighted_sum cones frees forest allowed ret portals
    (fun assembly => weight assembly.val.val)
  exact expand.symm.trans actual

/-- The all-schedule enabled-regime sieve is the actual fixed-focus
assembly sum. The weight can be a single key indicator, a refined degree
weight, or the precise free-escape-bit multiplicity. -/
theorem full_layer_enabled_sieve_weighted_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (weight : LevelAssemblyData C F → Int) :
    ((fullLayerPositionListing cones frees forest).elements.map (fun position =>
      let plan := fullLayerPositionPlan cones frees forest ret position
      ((layerEnabledRegimeAssignmentListing (layerPlacedNodeListing cones frees plan)
        (layerPrefixProfile plan)).elements.map (fun regimes =>
          layerRegimeAssignmentSign (layerPlacedNodeListing cones frees plan) regimes.val *
            ((layerRegimeConfigurationListing (layerPlacedNodeListing cones frees plan)
              frees (layerPrefixProfile plan) regimes.val).elements.map (fun config =>
                weight (fullLayerRawAssemblyData cones frees forest ret position
                  (layerPrefixGraphFromOptional plan
                    ((layerIncomingOptionalEdgeLabels (layerPrefixProfile plan)).forward config.val))))).sum)).sum)).sum =
      ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map
        (fun assembly => weight assembly.val.val)).sum := by
  have each : ∀ position : FullLayerPosition cones frees forest,
      (let plan := fullLayerPositionPlan cones frees forest ret position
      ((layerEnabledRegimeAssignmentListing (layerPlacedNodeListing cones frees plan)
        (layerPrefixProfile plan)).elements.map (fun regimes =>
          layerRegimeAssignmentSign (layerPlacedNodeListing cones frees plan) regimes.val *
            ((layerRegimeConfigurationListing (layerPlacedNodeListing cones frees plan)
              frees (layerPrefixProfile plan) regimes.val).elements.map (fun config =>
                weight (fullLayerRawAssemblyData cones frees forest ret position
                  (layerPrefixGraphFromOptional plan
                    ((layerIncomingOptionalEdgeLabels (layerPrefixProfile plan)).forward config.val))))).sum)).sum) =
        ((layerGoodPrefixGraphListing cones frees
          (fullLayerPositionPlan cones frees forest ret position)).elements.map
            (fun graph => weight (fullLayerRawAssemblyData cones frees forest ret position graph.val.val))).sum := by
    intro position
    exact layer_prefix_enabled_regime_weighted_sieve cones frees
      (fullLayerPositionPlan cones frees forest ret position)
      (fun E => weight (fullLayerRawAssemblyData cones frees forest ret position E))
  refine (congrArg List.sum (List.map_congr_left (fun position _ => each position))).trans ?_
  exact full_layer_position_weighted_sum cones frees forest allowed ret portals weight

/-- A forbidden cone without a focus predecessor admits no level
assembly, so the outer focus-map guard is exactly zero. -/
theorem invalid_portal_fixed_focus_empty (forest : RootedFocusForest C)
    (allowed : C → Prop) (ret : Option F)
    (invalid : ¬ (∀ c, ¬ allowed c → ∃ a, forest.val a = some c)) :
    ∀ _assembly : FixedFocusLevelAssembly forest allowed ret, False := by
  intro assembly
  apply invalid
  intro c forbidden
  obtain ⟨a, edge⟩ := assembly.val.property.2.2.2.1 c forbidden
  refine ⟨a, ?_⟩
  rw [← assembly.property]
  exact edge

theorem invalid_portal_fixed_focus_weighted_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (invalid : ¬ (∀ c, ¬ allowed c → ∃ a, forest.val a = some c))
    (weight : LevelAssemblyData C F → Int) :
    ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map
      (fun assembly => weight assembly.val.val)).sum = 0 := by
  have empty : (fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements = [] := by
    cases listingEq : (fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements with
    | nil => rfl
    | cons assembly tail => exact False.elim (invalid_portal_fixed_focus_empty forest allowed ret invalid assembly)
  rw [empty]
  rfl

end ReducibleFlow.Formal

