module
public import LayerRefinedEscapePopulations
public import CompleteFocusAssemblyTables
public import FiniteImageWeightedGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {C : Type u} {F : Type w} {X : Type u} {I : Type q}

open Classical

noncomputable local instance (tag : X → I) : DecidableEq (FiniteTagImage tag) := Classical.typeDecidableEq _

theorem finite_image_indicator_total_integer (source : FiniteListing X) (tag : X → I) :
    ((finiteTagImageListing source tag).elements.map (fun image =>
      (source.elements.map (fun x => if tag x = image.val then (1 : Int) else 0)).sum)).sum =
      (finiteCardinality ⟨source⟩ : Int) := by
  have grouped := weighted_tag_grouping_integer source.elements (finiteTagImageListing source tag)
    (finiteTagImageTag tag) (fun _ => (1 : Int)) (fun _ => (1 : Int))
  simp only [Int.mul_one] at grouped
  have each : ∀ image : FiniteTagImage tag,
      (source.elements.map (fun x => if finiteTagImageTag tag x = image then (1 : Int) else 0)).sum =
      (source.elements.map (fun x => if tag x = image.val then (1 : Int) else 0)).sum := by
    intro image
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    by_cases same : tag x = image.val
    · have equal : finiteTagImageTag tag x = image := Subtype.ext same
      simp [same, equal]
    · have different : finiteTagImageTag tag x ≠ image := fun equal => same (congrArg Subtype.val equal)
      simp [same, different]
  have sums := congrArg List.sum (List.map_congr_left
    (l := (finiteTagImageListing source tag).elements) (fun image _ => each image))
  have constant := finite_listing_constant_integer source 1
  simp only [Int.one_mul] at constant
  exact sums.symm.trans (grouped.symm.trans constant)

noncomputable def layerTrackedHistogramSupportListing (frees : FiniteListing F) (value : LayerTrackedValues F) :
    FiniteListing (FiniteTagImage (layerTrackedRefinedHistogram frees value)) :=
  finiteTagImageListing (layerTrackedEscapeListing frees value) (layerTrackedRefinedHistogram frees value)

/-- Marginalizing the distinct refined output histograms, rather than
count vectors that can collide, recovers the plain terminal weight. -/
theorem layer_tracked_refined_terminal_marginal (frees : FiniteListing F) (value : LayerTrackedValues F) :
    ((layerTrackedHistogramSupportListing frees value).elements.map (fun histogram =>
      layerTrackedRefinedTerminalWeight frees value histogram.val)).sum =
      (layerTrackedPlainTerminalWeight frees value : Int) := by
  have marginal := finite_image_indicator_total_integer (layerTrackedEscapeListing frees value)
    (layerTrackedRefinedHistogram frees value)
  rw [layer_tracked_escape_count] at marginal
  exact marginal

theorem layer_refined_escape_population_marginal (frees : FiniteListing F) (value : LayerTrackedValues F)
    (cap : Nat) (bounded : ∀ f, value.degree f ≤ cap) :
    ((layerTrackedHistogramSupportListing frees value).elements.map (fun histogram =>
      layerRefinedEscapePopulationWeight frees value cap bounded histogram.val)).sum =
      (layerTrackedPlainTerminalWeight frees value : Int) := by
  have same := congrArg List.sum (List.map_congr_left
    (l := (layerTrackedHistogramSupportListing frees value).elements) (fun histogram _ =>
      (layer_tracked_refined_terminal_population frees value cap bounded histogram.val).symm))
  exact same.trans (layer_tracked_refined_terminal_marginal frees value)

theorem level_assembly_physical_refined_terminal_marginal (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) :
    ((finiteTagImageListing (levelFreeEscapeBitsListing cones frees data ret)
      (levelAssemblyPhysicalHistogram cones frees data ret)).elements.map (fun histogram =>
        levelAssemblyPhysicalRefinedWeight cones frees data ret histogram.val)).sum =
      (levelPlainTerminalWeight frees data ret : Int) := by
  have marginal := finite_image_indicator_total_integer (levelFreeEscapeBitsListing cones frees data ret)
    (levelAssemblyPhysicalHistogram cones frees data ret)
  rw [level_plain_terminal_escape_count] at marginal
  exact marginal

noncomputable def layerFutureRefinedPopulationPathWeight (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) (path : LayerFuturePath plan layers) : Int :=
  let finalValue := layerFutureAccumulate cones frees layers plan value path
  if layerTrackedPlainKey frees finalValue = key then
    layerRefinedEscapePopulationWeight frees finalValue (layerTrackedDegreeCap frees finalValue)
      (layer_tracked_degree_cap_bound frees finalValue) histogram
  else 0

theorem layer_future_refined_population_path_weight (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) (path : LayerFuturePath plan layers) :
    layerFutureRefinedPopulationPathWeight cones frees layers plan value key histogram path =
      layerFutureRefinedPathWeight cones frees layers plan value key histogram path := by
  unfold layerFutureRefinedPopulationPathWeight layerFutureRefinedPathWeight
  dsimp only
  rw [layer_tracked_refined_terminal_population frees
    (layerFutureAccumulate cones frees layers plan value path)
    (layerTrackedDegreeCap frees (layerFutureAccumulate cones frees layers plan value path))
    (layer_tracked_degree_cap_bound frees (layerFutureAccumulate cones frees layers plan value path))]

noncomputable def layerFutureRefinedPopulationTable (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : Int :=
  ((layerFuturePathListing cones frees plan layers).elements.map
    (layerFutureRefinedPopulationPathWeight cones frees layers plan value key histogram)).sum

theorem layer_future_refined_population_table (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedPopulationTable cones frees layers plan value key histogram =
      layerFutureRefinedTable cones frees layers plan value key histogram := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro path _
  exact layer_future_refined_population_path_weight cones frees layers plan value key histogram path

noncomputable def layerFutureRefinedPopulationEvaluation (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : Int :=
  ((finListing (layerPlacementRemaining (sumListing cones frees) plan.position + 1)).elements.map
    (fun layers => layerFutureRefinedPopulationTable cones frees layers.val plan value key histogram)).sum

theorem layer_future_refined_population_evaluation (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedPopulationEvaluation cones frees plan value key histogram =
      layerFutureRefinedEvaluation cones frees plan value key histogram := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro layers _
  exact layer_future_refined_population_table cones frees layers.val plan value key histogram

theorem layer_empty_future_population_physical_assembly_table (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedPopulationEvaluation cones frees (layerEmptyPrefixPlan forest ret) (layerZeroTrackedValues F)
      key (fun tag => histogram tag + levelReturnHistogram ret tag) =
      fixedFocusAssemblyPhysicalRefinedTable cones frees forest allowed ret key histogram := by
  rw [layer_future_refined_population_evaluation]
  exact layer_empty_future_physical_refined_evaluation_assembly_table cones frees forest allowed ret portals key histogram

end ReducibleFlow.Formal

