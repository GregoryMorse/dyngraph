module
public import FixedFocusAssemblyRejection
public import LayerPlainProductionMemoRoot
public import LayerRefinedProductionFocusQuery

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

def layerProductionFocusUpMask [DecidableEq C] (focus : C → Option C) (vertex : C) : Bool :=
  decide (focus vertex = none)

theorem layer_production_focus_up_mask [DecidableEq C] (focus : C → Option C) :
    (fun vertex => focus vertex = none) = (fun vertex => layerProductionFocusUpMask focus vertex = true) := by
  funext vertex
  exact (decide_eq_true_eq).symm

/-- Native plain key query with both complete literal masks checked. -/
def layerPlainProductionMaskedRootQuery [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (allowed up : C → Bool) (physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) : Int :=
  if layerRefinedProductionPortalCheck cones focus allowed = true then
    if layerRefinedProductionExitCheck cones focus up = true then
      weightedTableLookup (layerPlainProductionMemoRootTable cones focus physical returnPresent) key
    else 0
  else 0

def layerPlainProductionFixedFocusQuery [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (allowed : C → Bool) (physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) : Int :=
  layerPlainProductionMaskedRootQuery cones focus allowed (layerProductionFocusUpMask focus) physical returnPresent key

def layerRefinedProductionFixedFocusFullQuery [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (allowed : C → Bool) (physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : Int :=
  if layerRefinedProductionPortalCheck cones focus allowed = true then
    layerRefinedProductionPrunedMemoRootQuery cones focus physical returnPresent key histogram
  else 0

def layerRefinedProductionFixedFocusPhysicalQuery [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (allowed : C → Bool) (physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : Int :=
  layerRefinedProductionMaskedRootQuery cones focus allowed (layerProductionFocusUpMask focus)
    physical returnPresent key histogram

open Classical

theorem layer_plain_production_masked_query_spec [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (allowed up : C → Bool) (physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) :
    layerPlainProductionMaskedRootQuery cones focus allowed up physical returnPresent key =
      if (∀ vertex, ¬ allowed vertex = true → ∃ child, focus child = some vertex) then
        if (fun vertex => focus vertex = none) = (fun vertex => up vertex = true) then
          weightedTableLookup (layerPlainProductionMemoRootTable cones focus physical returnPresent) key
        else 0
      else 0 := by
  classical
  simp only [layerPlainProductionMaskedRootQuery,
    layer_refined_production_portal_check_iff, layer_refined_production_exit_check_iff]

/-- Exact plain source entry point for every acyclic focus input and
every exit-allowed mask, including the genuinely empty rejected families. -/
theorem layer_plain_production_fixed_focus_query [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C)
    (allowed : C → Bool) (ret : Option F) (key : Nat × Nat × Bool) :
    layerPlainProductionFixedFocusQuery cones forest.val allowed
      (frees.elements.length - bitValue ret.isSome) ret.isSome key =
      fixedFocusAssemblyPlainTable cones frees forest (fun vertex => allowed vertex = true) ret key := by
  unfold layerPlainProductionFixedFocusQuery
  rw [layer_plain_production_masked_query_spec]
  by_cases portals : ∀ vertex, ¬ allowed vertex = true → ∃ child, forest.val child = some vertex
  · rw [ite_eq_left portals, ite_eq_left (layer_production_focus_up_mask forest.val)]
    exact layer_plain_memo_root_fixed_focus_table cones frees forest (fun vertex => allowed vertex = true) ret portals key
  · rw [ite_eq_right portals]
    exact (fixed_focus_assembly_plain_table_rejected cones frees forest _ ret portals key).symm

theorem layer_refined_production_fixed_focus_full_query [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C)
    (allowed : C → Bool) (ret : Option F) (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    layerRefinedProductionFixedFocusFullQuery cones forest.val allowed
      (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram =
      fixedFocusAssemblyFullRefinedTable cones frees forest (fun vertex => allowed vertex = true) ret key
        (layerRefinedProductionClassHistogram histogram) := by
  unfold layerRefinedProductionFixedFocusFullQuery
  by_cases portals : ∀ vertex, ¬ allowed vertex = true → ∃ child, forest.val child = some vertex
  · rw [ite_eq_left ((layer_refined_production_portal_check_iff cones forest.val allowed).mpr portals)]
    exact layer_refined_production_encoded_full_fixed_focus cones frees forest _ ret portals key histogram
  · have rejected : layerRefinedProductionPortalCheck cones forest.val allowed ≠ true :=
      fun checked => portals ((layer_refined_production_portal_check_iff cones forest.val allowed).mp checked)
    rw [ite_eq_right rejected]
    exact (fixed_focus_assembly_full_refined_table_rejected cones frees forest _ ret portals key _).symm

theorem layer_refined_production_fixed_focus_physical_query [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C)
    (allowed : C → Bool) (ret : Option F) (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    layerRefinedProductionFixedFocusPhysicalQuery cones forest.val allowed
      (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram =
      fixedFocusAssemblyPhysicalRefinedTable cones frees forest (fun vertex => allowed vertex = true) ret key
        (layerRefinedProductionClassHistogram histogram) := by
  unfold layerRefinedProductionFixedFocusPhysicalQuery
  rw [layer_refined_production_masked_query_spec]
  by_cases portals : ∀ vertex, ¬ allowed vertex = true → ∃ child, forest.val child = some vertex
  · rw [ite_eq_left portals, ite_eq_left (layer_production_focus_up_mask forest.val)]
    exact layer_refined_production_encoded_physical_fixed_focus cones frees forest _ ret portals key histogram
  · rw [ite_eq_right portals]
    exact (fixed_focus_assembly_physical_refined_table_rejected cones frees forest _ ret portals key _).symm

end ReducibleFlow.Formal

