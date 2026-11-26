module
public import LayerFutureCapInvariance
public import CompleteLayerWeightedSieve

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

def levelAssemblyFocusLabels (allowed : C → Prop) (ret : Option F) :
    LabelIso (LevelAssembly C F allowed ret)
      (Sigma (fun forest : RootedFocusForest C => FixedFocusLevelAssembly forest allowed ret)) where
  forward assembly := ⟨⟨assembly.val.focus, assembly.property.1⟩, ⟨assembly, rfl⟩⟩
  backward focused := focused.snd.val
  left_inverse := fun _ => rfl
  right_inverse := by
    intro ⟨⟨focus, acyclic⟩, assembly, fixed⟩
    cases fixed
    rfl

theorem level_assembly_focus_integer_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int) :
    ((levelAssemblyListing cones frees allowed ret).elements.map (fun assembly => weight assembly.val)).sum =
      ((forestListing cones).elements.map (fun forest =>
        ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map
          (fun assembly => weight assembly.val.val)).sum)).sum := by
  have relabeled := weighted_sum_relabel_integer (levelAssemblyListing cones frees allowed ret)
    (sigmaListing (forestListing cones) (fun forest => fixedFocusLevelAssemblyListing cones frees forest allowed ret))
    (levelAssemblyFocusLabels allowed ret) (fun assembly => weight assembly.val)
    (fun focused => weight focused.snd.val.val) (fun _ => rfl)
  exact relabeled.trans (weighted_sigma_sum_integer _ _ _)

noncomputable def levelAssemblyExitMaskedTable (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (up : C → Prop) (weight : LevelAssemblyData C F → Int) : Int :=
  ((levelAssemblyListing cones frees allowed ret).elements.map (fun assembly =>
    if (fun c => assembly.val.focus c = none) = up then weight assembly.val else 0)).sum

theorem level_assembly_focus_exit_masked_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (up : C → Prop) (weight : LevelAssemblyData C F → Int) :
    levelAssemblyExitMaskedTable cones frees allowed ret up weight =
      ((forestListing cones).elements.map (fun forest =>
        if (fun c => forest.val c = none) = up then
          ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map
            (fun assembly => weight assembly.val.val)).sum else 0)).sum := by
  unfold levelAssemblyExitMaskedTable
  have regroup := level_assembly_focus_integer_sum cones frees allowed ret
    (fun data => if (fun c => data.focus c = none) = up then weight data else 0)
  refine regroup.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro forest _
  have actual : ∀ assembly : FixedFocusLevelAssembly forest allowed ret,
      (fun c => assembly.val.val.focus c = none) = (fun c => forest.val c = none) := by
    intro assembly
    rw [assembly.property]
  by_cases selected : (fun c => forest.val c = none) = up
  · rw [if_pos selected]
    apply congrArg List.sum
    apply List.map_congr_left
    intro assembly _
    rw [actual assembly, if_pos selected]
  · rw [if_neg selected]
    have zero := congrArg List.sum (List.map_congr_left
      (l := (fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements)
      (fun (assembly : FixedFocusLevelAssembly forest allowed ret) _ =>
      show (if (fun c => assembly.val.val.focus c = none) = up then weight assembly.val.val else 0) = 0 by
        rw [actual assembly, if_neg selected]))
    exact zero.trans (sum_map_zero_integer _)

noncomputable def levelPlainDataWeight (cones : FiniteListing C) (frees : FiniteListing F)
    (ret : Option F) (key : Nat × Nat × Bool) (data : LevelAssemblyData C F) : Int :=
  if levelAssemblyPlainKey cones frees data ret = key then (levelPlainTerminalWeight frees data ret : Int) else 0

noncomputable def levelPhysicalRefinedDataWeight (cones : FiniteListing C) (frees : FiniteListing F)
    (ret : Option F) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat)
    (data : LevelAssemblyData C F) : Int :=
  if levelAssemblyPlainKey cones frees data ret = key then
    levelAssemblyPhysicalRefinedWeight cones frees data ret histogram else 0

/-- The outer forest filter preserves both the literal portal condition
and the full labeled exit set. No invalid focus family contributes. -/
noncomputable def levelFuturePlainRootTable (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (up : C → Prop) (key : Nat × Nat × Bool) : Int :=
  ((forestListing cones).elements.map (fun forest =>
    if (∀ c, ¬ allowed c → ∃ a, forest.val a = some c) then
      if (fun c => forest.val c = none) = up then
        layerFuturePlainEvaluation cones frees (layerEmptyPrefixPlan forest ret) (layerZeroTrackedValues F) key
      else 0
    else 0)).sum

noncomputable def levelFuturePhysicalRefinedRootTable (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (up : C → Prop)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : Int :=
  ((forestListing cones).elements.map (fun forest =>
    if (∀ c, ¬ allowed c → ∃ a, forest.val a = some c) then
      if (fun c => forest.val c = none) = up then
        layerFutureRefinedEvaluation cones frees (layerEmptyPrefixPlan forest ret) (layerZeroTrackedValues F)
          key (fun tag => histogram tag + levelReturnHistogram ret tag)
      else 0
    else 0)).sum

theorem level_future_plain_root_table_exact (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (up : C → Prop) (key : Nat × Nat × Bool) :
    levelFuturePlainRootTable cones frees allowed ret up key =
      levelAssemblyExitMaskedTable cones frees allowed ret up (levelPlainDataWeight cones frees ret key) := by
  rw [level_assembly_focus_exit_masked_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro forest _
  by_cases portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c
  · simp only [if_pos portals]
    rw [layer_empty_future_plain_evaluation_assembly_table cones frees forest allowed ret portals]
    rfl
  · rw [if_neg portals, invalid_portal_fixed_focus_weighted_sum cones frees forest allowed ret portals]
    by_cases selected : (fun c => forest.val c = none) = up <;> simp [selected]

theorem level_future_physical_refined_root_table_exact (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (up : C → Prop)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    levelFuturePhysicalRefinedRootTable cones frees allowed ret up key histogram =
      levelAssemblyExitMaskedTable cones frees allowed ret up
        (levelPhysicalRefinedDataWeight cones frees ret key histogram) := by
  rw [level_assembly_focus_exit_masked_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro forest _
  by_cases portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c
  · simp only [if_pos portals]
    rw [layer_empty_future_physical_refined_evaluation_assembly_table cones frees forest allowed ret portals]
    rfl
  · rw [if_neg portals, invalid_portal_fixed_focus_weighted_sum cones frees forest allowed ret portals]
    by_cases selected : (fun c => forest.val c = none) = up <;> simp [selected]

end ReducibleFlow.Formal

