module
public import CompleteFutureAssemblyTables

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

noncomputable def layerBoundedFutureRecap (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (first second : Nat)
    (sufficient : layerPlacementRemaining (sumListing cones frees) plan.position ≤ second)
    (path : LayerBoundedFuturePath plan first) : LayerBoundedFuturePath plan second :=
  ⟨⟨path.fst.val, by
      have actual := layer_future_path_length_bound cones frees path.fst.val plan path.snd
      omega⟩, path.snd⟩

noncomputable def layerBoundedFutureCapLabels (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (first second : Nat)
    (firstEnough : layerPlacementRemaining (sumListing cones frees) plan.position ≤ first)
    (secondEnough : layerPlacementRemaining (sumListing cones frees) plan.position ≤ second) :
    LabelIso (LayerBoundedFuturePath plan first) (LayerBoundedFuturePath plan second) where
  forward := layerBoundedFutureRecap cones frees plan first second secondEnough
  backward := layerBoundedFutureRecap cones frees plan second first firstEnough
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem layer_future_plain_bounded_cap_invariant (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (key : Nat × Nat × Bool)
    (first second : Nat)
    (firstEnough : layerPlacementRemaining (sumListing cones frees) plan.position ≤ first)
    (secondEnough : layerPlacementRemaining (sumListing cones frees) plan.position ≤ second) :
    layerFuturePlainBoundedTable cones frees first plan value key =
      layerFuturePlainBoundedTable cones frees second plan value key := by
  have firstSum := weighted_sigma_sum_integer (finListing (first + 1))
    (fun layers => layerFuturePathListing cones frees plan layers.val)
    (fun path => layerFuturePlainPathWeight cones frees path.fst.val plan value key path.snd)
  have secondSum := weighted_sigma_sum_integer (finListing (second + 1))
    (fun layers => layerFuturePathListing cones frees plan layers.val)
    (fun path => layerFuturePlainPathWeight cones frees path.fst.val plan value key path.snd)
  change ((layerBoundedFuturePathListing cones frees plan first).elements.map _).sum =
    layerFuturePlainBoundedTable cones frees first plan value key at firstSum
  change ((layerBoundedFuturePathListing cones frees plan second).elements.map _).sum =
    layerFuturePlainBoundedTable cones frees second plan value key at secondSum
  rw [← firstSum, ← secondSum]
  exact weighted_sum_relabel_integer _ _
    (layerBoundedFutureCapLabels cones frees plan first second firstEnough secondEnough) _ _ (fun _ => rfl)

theorem layer_future_refined_bounded_cap_invariant (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (key : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat) (first second : Nat)
    (firstEnough : layerPlacementRemaining (sumListing cones frees) plan.position ≤ first)
    (secondEnough : layerPlacementRemaining (sumListing cones frees) plan.position ≤ second) :
    layerFutureRefinedBoundedTable cones frees first plan value key histogram =
      layerFutureRefinedBoundedTable cones frees second plan value key histogram := by
  have firstSum := weighted_sigma_sum_integer (finListing (first + 1))
    (fun layers => layerFuturePathListing cones frees plan layers.val)
    (fun path => layerFutureRefinedPathWeight cones frees path.fst.val plan value key histogram path.snd)
  have secondSum := weighted_sigma_sum_integer (finListing (second + 1))
    (fun layers => layerFuturePathListing cones frees plan layers.val)
    (fun path => layerFutureRefinedPathWeight cones frees path.fst.val plan value key histogram path.snd)
  change ((layerBoundedFuturePathListing cones frees plan first).elements.map _).sum =
    layerFutureRefinedBoundedTable cones frees first plan value key histogram at firstSum
  change ((layerBoundedFuturePathListing cones frees plan second).elements.map _).sum =
    layerFutureRefinedBoundedTable cones frees second plan value key histogram at secondSum
  rw [← firstSum, ← secondSum]
  exact weighted_sum_relabel_integer _ _
    (layerBoundedFutureCapLabels cones frees plan first second firstEnough secondEnough) _ _ (fun _ => rfl)

theorem layer_empty_prefix_remaining_count (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F) :
    layerPlacementRemaining (sumListing cones frees) (layerEmptyPrefixPlan forest ret).position =
      (sumListing cones frees).elements.length := by
  simp [layerPlacementRemaining, layerEmptyPrefixPlan, selectionSize]

theorem layer_empty_prefix_full_depth_sufficient (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F) :
    layerPlacementRemaining (sumListing cones frees) (layerEmptyPrefixPlan forest ret).position ≤
      fullLayerDepth cones frees := by
  rw [layer_empty_prefix_remaining_count]
  unfold fullLayerDepth
  rw [option_listing_size]
  omega

/-- The finite executable-style cap emits the literal independent plain
assembly table; padding a sufficient cap changes no key or multiplicity. -/
theorem layer_empty_future_plain_evaluation_assembly_table (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c) (key : Nat × Nat × Bool) :
    layerFuturePlainEvaluation cones frees (layerEmptyPrefixPlan forest ret) (layerZeroTrackedValues F) key =
      fixedFocusAssemblyPlainTable cones frees forest allowed ret key := by
  unfold layerFuturePlainEvaluation
  rw [layer_future_plain_bounded_cap_invariant cones frees (layerEmptyPrefixPlan forest ret)
    (layerZeroTrackedValues F) key _ (fullLayerDepth cones frees) (Nat.le_refl _)
    (layer_empty_prefix_full_depth_sufficient cones frees forest ret)]
  exact layer_complete_future_plain_assembly_table cones frees forest allowed ret portals key

theorem layer_empty_future_full_refined_evaluation_assembly_table
    (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedEvaluation cones frees (layerEmptyPrefixPlan forest ret) (layerZeroTrackedValues F)
      key histogram = fixedFocusAssemblyFullRefinedTable cones frees forest allowed ret key histogram := by
  unfold layerFutureRefinedEvaluation
  rw [layer_future_refined_bounded_cap_invariant cones frees (layerEmptyPrefixPlan forest ret)
    (layerZeroTrackedValues F) key histogram _ (fullLayerDepth cones frees) (Nat.le_refl _)
    (layer_empty_prefix_full_depth_sufficient cones frees forest ret)]
  exact layer_complete_future_full_refined_assembly_table cones frees forest allowed ret portals key histogram

theorem layer_empty_future_physical_refined_evaluation_assembly_table
    (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedEvaluation cones frees (layerEmptyPrefixPlan forest ret) (layerZeroTrackedValues F) key
      (fun tag => histogram tag + levelReturnHistogram ret tag) =
      fixedFocusAssemblyPhysicalRefinedTable cones frees forest allowed ret key histogram := by
  rw [layer_empty_future_full_refined_evaluation_assembly_table cones frees forest allowed ret portals,
    fixed_focus_refined_table_return_projection]

end ReducibleFlow.Formal

