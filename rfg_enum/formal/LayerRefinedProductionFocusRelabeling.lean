module
public import LayerRefinedProductionEncodedQuery
public import AdmissibleFocusAssemblyRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

theorem layer_refined_production_transport_plain_key
    (cones : FiniteListing C) (frees : FiniteListing F) (labels : LabelIso C C)
    (data : LevelAssemblyData C F) (ret : Option F) :
    levelAssemblyPlainKey cones frees (transportLevelAssemblyData labels data) ret =
      levelAssemblyPlainKey cones frees data ret := by
  unfold levelAssemblyPlainKey
  rw [level_transport_direct_count cones cones frees labels data]
  cases ret <;> rfl

/-- Cone relabeling keeps each literal free escape bit, with the exact
transported escape rule in both directions. -/
def layerRefinedProductionTransportEscapeLabels
    (cones : FiniteListing C) (frees : FiniteListing F) (labels : LabelIso C C)
    (data : LevelAssemblyData C F) (ret : Option F) :
    LabelIso (LevelFreeEscapeBits cones frees data ret)
      (LevelFreeEscapeBits cones frees (transportLevelAssemblyData labels data) ret) where
  forward escape := ⟨escape.val,
    (level_transport_escape_rule cones cones frees labels data ret escape.val).mpr escape.property⟩
  backward escape := ⟨escape.val,
    (level_transport_escape_rule cones cones frees labels data ret escape.val).mp escape.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem layer_refined_production_transport_full_histogram
    (cones : FiniteListing C) (frees : FiniteListing F) (labels : LabelIso C C)
    (data : LevelAssemblyData C F) (ret : Option F)
    (escape : LevelFreeEscapeBits cones frees data ret) :
    levelAssemblyFullHistogram cones frees (transportLevelAssemblyData labels data) ret
      ((layerRefinedProductionTransportEscapeLabels cones frees labels data ret).forward escape) =
      levelAssemblyFullHistogram cones frees data ret escape := by
  funext tag
  unfold levelAssemblyFullHistogram
  have same : (fun f => levelFreeRefinedKey cones frees
      (transportLevelAssemblyData labels data) escape.val ret f = tag) =
      (fun f => levelFreeRefinedKey cones frees data escape.val ret f = tag) := by
    funext f
    rw [level_transport_free_key cones cones frees labels data escape.val ret f]
  change selectionSize frees.elements (fun f => levelFreeRefinedKey cones frees
    (transportLevelAssemblyData labels data) escape.val ret f = tag) =
    selectionSize frees.elements (fun f => levelFreeRefinedKey cones frees data escape.val ret f = tag)
  rw [same]

theorem layer_refined_production_transport_full_weight
    (cones : FiniteListing C) (frees : FiniteListing F) (labels : LabelIso C C)
    (data : LevelAssemblyData C F) (ret : Option F) (histogram : (Nat × Bool) → Nat) :
    levelAssemblyFullRefinedWeight cones frees data ret histogram =
      levelAssemblyFullRefinedWeight cones frees (transportLevelAssemblyData labels data) ret histogram := by
  apply weighted_sum_relabel_integer _ _
    (layerRefinedProductionTransportEscapeLabels cones frees labels data ret)
  intro escape
  rw [layer_refined_production_transport_full_histogram]

/-- This relabeling requires both portal filters, but permits different
literal targeted sets. The plain key and histogram query have no UP coordinate. -/
theorem layer_refined_production_full_table_relabel
    (cones : FiniteListing C) (frees : FiniteListing F) (labels : LabelIso C C)
    (first second : RootedFocusForest C) (carried : transportForest labels first = second)
    (allowed : C → Prop) (ret : Option F)
    (sourcePortals : ∀ c, ¬ allowed c → FocusHasChild first c)
    (targetPortals : ∀ c, ¬ allowed c → FocusHasChild second c)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    fixedFocusAssemblyFullRefinedTable cones frees first allowed ret key histogram =
      fixedFocusAssemblyFullRefinedTable cones frees second allowed ret key histogram := by
  apply weighted_sum_relabel_integer _ _
    (admissibleFocusAssemblyLabels labels first second carried allowed ret sourcePortals targetPortals)
  intro assembly
  change (if levelAssemblyPlainKey cones frees assembly.val.val ret = key then
      levelAssemblyFullRefinedWeight cones frees assembly.val.val ret histogram else 0) =
    (if levelAssemblyPlainKey cones frees (transportLevelAssemblyData labels assembly.val.val) ret = key then
      levelAssemblyFullRefinedWeight cones frees
        (transportLevelAssemblyData labels assembly.val.val) ret histogram else 0)
  rw [layer_refined_production_transport_plain_key cones frees labels assembly.val.val ret,
    layer_refined_production_transport_full_weight cones frees labels assembly.val.val ret histogram]

theorem layer_refined_production_physical_table_relabel
    (cones : FiniteListing C) (frees : FiniteListing F) (labels : LabelIso C C)
    (first second : RootedFocusForest C) (carried : transportForest labels first = second)
    (allowed : C → Prop) (ret : Option F)
    (sourcePortals : ∀ c, ¬ allowed c → FocusHasChild first c)
    (targetPortals : ∀ c, ¬ allowed c → FocusHasChild second c)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    fixedFocusAssemblyPhysicalRefinedTable cones frees first allowed ret key histogram =
      fixedFocusAssemblyPhysicalRefinedTable cones frees second allowed ret key histogram := by
  rw [← fixed_focus_refined_table_return_projection, ← fixed_focus_refined_table_return_projection]
  exact layer_refined_production_full_table_relabel cones frees labels first second carried allowed ret
    sourcePortals targetPortals key _

/-- Uniformity of the actual native pruned, memoized physical query is
derived from the literal assembly bijection, not assumed for the evaluator. -/
theorem layer_refined_production_encoded_query_relabel [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (labels : LabelIso C C)
    (first second : RootedFocusForest C) (carried : transportForest labels first = second)
    (allowed : C → Prop) (ret : Option F)
    (sourcePortals : ∀ c, ¬ allowed c → FocusHasChild first c)
    (targetPortals : ∀ c, ¬ allowed c → FocusHasChild second c)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    layerRefinedProductionPrunedMemoRootPhysicalQuery cones first.val
      (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram =
    layerRefinedProductionPrunedMemoRootPhysicalQuery cones second.val
      (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram := by
  rw [layer_refined_production_encoded_physical_fixed_focus cones frees first allowed ret sourcePortals,
    layer_refined_production_encoded_physical_fixed_focus cones frees second allowed ret targetPortals]
  exact layer_refined_production_physical_table_relabel cones frees labels first second carried allowed ret
    sourcePortals targetPortals key _

end ReducibleFlow.Formal

