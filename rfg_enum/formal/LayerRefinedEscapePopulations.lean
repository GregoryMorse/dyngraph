module
public import LayerOptionalEscapes

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

noncomputable local instance : DecidableEq (Nat × Bool) := Classical.typeDecidableEq _

noncomputable def layerTrackedForcedHistogram (frees : FiniteListing F) (value : LayerTrackedValues F) :
    (Nat × Bool) → Nat := fun output => selectionSize frees.elements
      (fun f => value.degree f = 0 ∧ (1, decide (value.returnShots f ≠ 0)) = output)

noncomputable def layerTrackedOptionalHistogram (frees : FiniteListing F) (value : LayerTrackedValues F)
    (escape : LayerTrackedEscapeBits value) : (Nat × Bool) → Nat := fun output =>
  selectionSize (layerOptionalEscapeSourceListing frees value).elements
    (fun f => layerTrackedFreeKey value escape f.val = output)

theorem layer_tracked_refined_histogram_forced_optional (frees : FiniteListing F)
    (value : LayerTrackedValues F) (escape : LayerTrackedEscapeBits value) :
    layerTrackedRefinedHistogram frees value escape = (fun output =>
      layerTrackedForcedHistogram frees value output + layerTrackedOptionalHistogram frees value escape output) := by
  funext output
  have split := selection_size_test_partition frees.elements
    (fun f => layerTrackedFreeKey value escape f = output) (fun f => value.degree f ≠ 0)
  have forcedKey : ∀ f, value.degree f = 0 →
      layerTrackedFreeKey value escape f = (1, decide (value.returnShots f ≠ 0)) := by
    intro f zero
    change (value.degree f + bitValue (escape.val f), decide (value.returnShots f ≠ 0)) = _
    rw [zero, escape.property f zero]
    rfl
  have forced : (fun f => ¬ value.degree f ≠ 0 ∧ layerTrackedFreeKey value escape f = output) =
      (fun f => value.degree f = 0 ∧ (1, decide (value.returnShots f ≠ 0)) = output) := by
    funext f
    apply propext
    constructor
    · intro hit
      have zero : value.degree f = 0 := Classical.byContradiction hit.1
      exact ⟨zero, (forcedKey f zero).symm.trans hit.2⟩
    · intro hit
      exact ⟨fun nonzero => nonzero hit.1, (forcedKey f hit.1).trans hit.2⟩
  have contained := contained_selection_size frees
    (S := fun f => value.degree f ≠ 0)
    (P := fun f => value.degree f ≠ 0 ∧ layerTrackedFreeKey value escape f = output)
    (fun _ hit => hit.1)
  have restricted : subsetRestriction (fun f => value.degree f ≠ 0)
      (fun f => value.degree f ≠ 0 ∧ layerTrackedFreeKey value escape f = output) =
      (fun f : LayerOptionalEscapeSource value => layerTrackedFreeKey value escape f.val = output) := by
    funext f
    exact propext ⟨fun hit => hit.2, fun hit => ⟨f.property, hit⟩⟩
  rw [forced] at split
  rw [restricted] at contained
  exact split.trans (congrArg (fun n => layerTrackedForcedHistogram frees value output + n) contained.symm)

abbrev LayerEscapeSelectionVector (frees : FiniteListing F) (value : LayerTrackedValues F)
    (cap : Nat) (bounded : ∀ f, value.degree f ≤ cap) :=
  FiberSelectionVector (layerOptionalEscapeSourceListing frees value) (layerOptionalEscapeTag value cap bounded)

noncomputable def layerEscapeSelectionVectorListing (frees : FiniteListing F) (value : LayerTrackedValues F)
    (cap : Nat) (bounded : ∀ f, value.degree f ≤ cap) :
    FiniteListing (LayerEscapeSelectionVector frees value cap bounded) :=
  fiberSelectionVectorListing (layerOptionalEscapeSourceListing frees value) (layerEscapeClassListing cap)
    (layerOptionalEscapeTag value cap bounded)

/-- All degree-zero sources take the exit. In a positive-degree class,
the selected count moves from degree j to j+1 and the remainder stays j. -/
noncomputable def layerEscapePopulationHistogram (frees : FiniteListing F) (value : LayerTrackedValues F)
    (cap : Nat) (bounded : ∀ f, value.degree f ≤ cap)
    (counts : LayerEscapeSelectionVector frees value cap bounded) : (Nat × Bool) → Nat :=
  fun output => layerTrackedForcedHistogram frees value output +
    ((layerEscapeClassListing cap).elements.map (fun tag =>
      (if layerEscapeTagBefore tag = output then
        (tagFiberListing (layerOptionalEscapeSourceListing frees value)
          (layerOptionalEscapeTag value cap bounded) tag).elements.length - (counts tag).val else 0) +
      (if layerEscapeTagAfter tag = output then (counts tag).val else 0))).sum

theorem layer_tracked_refined_histogram_population (frees : FiniteListing F) (value : LayerTrackedValues F)
    (cap : Nat) (bounded : ∀ f, value.degree f ≤ cap) (escape : LayerTrackedEscapeBits value) :
    layerTrackedRefinedHistogram frees value escape =
      layerEscapePopulationHistogram frees value cap bounded
        (fiberSelectionVector (layerOptionalEscapeSourceListing frees value)
          (layerOptionalEscapeTag value cap bounded) (layerOptionalEscapePredicate value escape)) := by
  rw [layer_tracked_refined_histogram_forced_optional]
  funext output
  have keys : (fun f : LayerOptionalEscapeSource value => layerTrackedFreeKey value escape f.val = output) =
      (fun f => (if layerOptionalEscapePredicate value escape f then
        layerEscapeTagAfter (layerOptionalEscapeTag value cap bounded f)
        else layerEscapeTagBefore (layerOptionalEscapeTag value cap bounded f)) = output) := by
    funext f
    rw [layer_optional_escape_refined_key value cap bounded escape f]
  change layerTrackedForcedHistogram frees value output +
    selectionSize (layerOptionalEscapeSourceListing frees value).elements _ = _
  rw [keys]
  exact congrArg (fun n => layerTrackedForcedHistogram frees value output + n)
    (tagged_boolean_choice_histogram (layerOptionalEscapeSourceListing frees value) (layerEscapeClassListing cap)
      (layerOptionalEscapeTag value cap bounded) (layerOptionalEscapePredicate value escape)
      layerEscapeTagBefore layerEscapeTagAfter output)

noncomputable def layerEscapePopulationCoefficient (frees : FiniteListing F) (value : LayerTrackedValues F)
    (cap : Nat) (bounded : ∀ f, value.degree f ≤ cap)
    (counts : LayerEscapeSelectionVector frees value cap bounded) : Int :=
  ((layerEscapeClassListing cap).elements.map (fun tag =>
    (Binomial (tagFiberListing (layerOptionalEscapeSourceListing frees value)
      (layerOptionalEscapeTag value cap bounded) tag).elements.length (counts tag).val : Int))).prod

/-- Exact population aggregation for arbitrary histogram-sensitive
integer weights. The coefficient is the product of class binomials,
not a postulated multiplicity of a chosen state representative. -/
theorem layer_tracked_escape_population_weighted_sum (frees : FiniteListing F) (value : LayerTrackedValues F)
    (cap : Nat) (bounded : ∀ f, value.degree f ≤ cap) (weight : ((Nat × Bool) → Nat) → Int) :
    ((layerTrackedEscapeListing frees value).elements.map (fun escape =>
      weight (layerTrackedRefinedHistogram frees value escape))).sum =
      ((layerEscapeSelectionVectorListing frees value cap bounded).elements.map (fun counts =>
        layerEscapePopulationCoefficient frees value cap bounded counts *
          weight (layerEscapePopulationHistogram frees value cap bounded counts))).sum := by
  have reindexed := weighted_sum_relabel_integer (layerTrackedEscapeListing frees value)
    (predicateListing (layerOptionalEscapeSourceListing frees value).elements
      (layerOptionalEscapeSourceListing frees value).complete)
    (layerOptionalEscapeLabels value)
    (fun escape => weight (layerTrackedRefinedHistogram frees value escape))
    (fun chosen => weight (layerEscapePopulationHistogram frees value cap bounded
      (fiberSelectionVector (layerOptionalEscapeSourceListing frees value)
        (layerOptionalEscapeTag value cap bounded) chosen)))
    (fun escape => congrArg weight (layer_tracked_refined_histogram_population frees value cap bounded escape))
  exact reindexed.trans (subset_fiber_binomial_grouping (layerOptionalEscapeSourceListing frees value)
    (layerEscapeClassListing cap) (layerOptionalEscapeTag value cap bounded)
    (fun counts => weight (layerEscapePopulationHistogram frees value cap bounded counts)))

noncomputable def layerRefinedEscapePopulationWeight (frees : FiniteListing F) (value : LayerTrackedValues F)
    (cap : Nat) (bounded : ∀ f, value.degree f ≤ cap) (histogram : (Nat × Bool) → Nat) : Int :=
  ((layerEscapeSelectionVectorListing frees value cap bounded).elements.map (fun counts =>
    layerEscapePopulationCoefficient frees value cap bounded counts *
      (if layerEscapePopulationHistogram frees value cap bounded counts = histogram then (1 : Int) else 0))).sum

theorem layer_tracked_refined_terminal_population (frees : FiniteListing F) (value : LayerTrackedValues F)
    (cap : Nat) (bounded : ∀ f, value.degree f ≤ cap) (histogram : (Nat × Bool) → Nat) :
    layerTrackedRefinedTerminalWeight frees value histogram =
      layerRefinedEscapePopulationWeight frees value cap bounded histogram :=
  layer_tracked_escape_population_weighted_sum frees value cap bounded
    (fun output => if output = histogram then (1 : Int) else 0)

theorem layer_escape_population_total (frees : FiniteListing F) (value : LayerTrackedValues F)
    (cap : Nat) (bounded : ∀ f, value.degree f ≤ cap) :
    ((layerEscapeSelectionVectorListing frees value cap bounded).elements.map
      (layerEscapePopulationCoefficient frees value cap bounded)).sum =
      (layerTrackedPlainTerminalWeight frees value : Int) := by
  have grouped := layer_tracked_escape_population_weighted_sum frees value cap bounded (fun _ => 1)
  simp only [Int.mul_one] at grouped
  have constant := finite_listing_constant_integer (layerTrackedEscapeListing frees value) 1
  rw [layer_tracked_escape_count, Int.one_mul] at constant
  exact grouped.symm.trans constant

/-- The graph-defined physical-free table has exactly the same binomial
terminal formula, after the already-proved virtual-return projection. -/
theorem level_assembly_physical_refined_terminal_population (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (assembly : LevelAssembly C F allowed ret)
    (histogram : (Nat × Bool) → Nat) :
    levelAssemblyPhysicalRefinedWeight cones frees assembly.val ret histogram =
      layerRefinedEscapePopulationWeight frees (layerAssemblyTrackedValues cones frees assembly.val ret)
        (layerTrackedDegreeCap frees (layerAssemblyTrackedValues cones frees assembly.val ret))
        (layer_tracked_degree_cap_bound frees (layerAssemblyTrackedValues cones frees assembly.val ret))
        (fun tag => histogram tag + levelReturnHistogram ret tag) := by
  calc
    _ = levelAssemblyFullRefinedWeight cones frees assembly.val ret
        (fun tag => histogram tag + levelReturnHistogram ret tag) :=
      (level_assembly_refined_weight_return_projection cones frees allowed ret assembly histogram).symm
    _ = layerTrackedRefinedTerminalWeight frees (layerAssemblyTrackedValues cones frees assembly.val ret)
        (fun tag => histogram tag + levelReturnHistogram ret tag) :=
      (layer_assembly_tracked_refined_terminal cones frees assembly.val ret _).symm
    _ = _ := layer_tracked_refined_terminal_population frees _ _ _ _

end ReducibleFlow.Formal

