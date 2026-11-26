module
public import LayerRefinedProductionFocusRelabeling
public import FocusCompleteOrbitCompression
public import PortalFocusOrbitCompression

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

/-- Every forbidden portal must be an actual focus target. -/
def layerRefinedProductionPortalCheck [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (allowed : C → Bool) : Bool :=
  cones.elements.all (fun c => allowed c ||
    cones.elements.any (fun a => decide (focus a = some c)))

/-- Check the complete labeled UP mask on the finite carrier. -/
def layerRefinedProductionExitCheck [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (up : C → Bool) : Bool :=
  cones.elements.all (fun c => decide (focus c = none ↔ up c = true))

def layerRefinedProductionMaskedRootQuery [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (allowed up : C → Bool)
    (physical : Nat) (returnPresent : Bool) (key : Nat × Nat × Bool)
    (histogram : LayerRefinedProductionClasses) : Int :=
  if layerRefinedProductionPortalCheck cones focus allowed = true then
    if layerRefinedProductionExitCheck cones focus up = true then
      layerRefinedProductionPrunedMemoRootPhysicalQuery cones focus physical returnPresent key histogram
    else 0
  else 0

theorem layer_refined_production_portal_check_iff [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (allowed : C → Bool) :
    layerRefinedProductionPortalCheck cones focus allowed = true ↔
      ∀ c, ¬ allowed c = true → ∃ a, focus a = some c := by
  simp only [layerRefinedProductionPortalCheck, List.all_eq_true, Bool.or_eq_true,
    List.any_eq_true, decide_eq_true_eq]
  constructor
  · intro checked c forbidden
    obtain yes | ⟨a, _, edge⟩ := checked c (cones.complete c)
    · exact (forbidden yes).elim
    · exact ⟨a, edge⟩
  · intro portals c _
    by_cases yes : allowed c = true
    · exact Or.inl yes
    · obtain ⟨a, edge⟩ := portals c yes
      exact Or.inr ⟨a, cones.complete a, edge⟩

theorem layer_refined_production_exit_check_iff [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (up : C → Bool) :
    layerRefinedProductionExitCheck cones focus up = true ↔
      (fun c => focus c = none) = (fun c => up c = true) := by
  simp only [layerRefinedProductionExitCheck, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro checked
    exact funext (fun c => propext (checked c (cones.complete c)))
  · intro same c _
    exact Iff.of_eq (congrFun same c)

open Classical

theorem layer_refined_production_masked_query_spec [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (allowed up : C → Bool)
    (physical : Nat) (returnPresent : Bool) (key : Nat × Nat × Bool)
    (histogram : LayerRefinedProductionClasses) :
    layerRefinedProductionMaskedRootQuery cones focus allowed up physical returnPresent key histogram =
      if (∀ c, ¬ allowed c = true → ∃ a, focus a = some c) then
        if (fun c => focus c = none) = (fun c => up c = true) then
          layerRefinedProductionPrunedMemoRootPhysicalQuery cones focus physical returnPresent key histogram
        else 0
      else 0 := by
  simp only [layerRefinedProductionMaskedRootQuery,
    layer_refined_production_portal_check_iff, layer_refined_production_exit_check_iff]

theorem layer_refined_production_masked_all_focus [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (allowed up : C → Bool) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    ((forestListing cones).elements.map (fun forest =>
      layerRefinedProductionMaskedRootQuery cones forest.val allowed up
        (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram)).sum =
    levelAssemblyExitMaskedTable cones frees (fun c => allowed c = true) ret (fun c => up c = true)
      (levelPhysicalRefinedDataWeight cones frees ret key
        (layerRefinedProductionClassHistogram histogram)) := by
  refine Eq.trans ?_ (layer_refined_production_pruned_memo_root_all_focus_physical_table cones frees
    (fun c => allowed c = true) ret (fun c => up c = true) key _)
  apply congrArg List.sum
  apply List.map_congr_left
  intro forest _
  rw [layer_refined_production_masked_query_spec]
  by_cases portals : ∀ c, ¬ allowed c = true → ∃ a, forest.val a = some c
  · rw [ite_eq_left portals, ite_eq_left portals]
    by_cases exits : (fun c => forest.val c = none) = (fun c => up c = true)
    · rw [ite_eq_left exits, ite_eq_left exits]
      unfold layerRefinedProductionPrunedMemoRootPhysicalQuery
      rw [layer_refined_production_encoded_root_query,
        layer_refined_production_full_terminal_histogram,
        layer_refined_production_root_return_histogram]
    · rw [ite_eq_right exits, ite_eq_right exits]
  · rw [ite_eq_right portals, ite_eq_right portals]

/-- The executable mask and native query are constant on precisely the
actual rooted shape with fixed labeled UP and targeted classes. -/
theorem layer_refined_production_focus_orbit_query_constant [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F)
    (first second : RootedFocusForest C) (same : focusOrbitTag first = focusOrbitTag second)
    (allowed up : C → Bool) (ret : Option F)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    layerRefinedProductionMaskedRootQuery cones first.val allowed up
      (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram =
    layerRefinedProductionMaskedRootQuery cones second.val allowed up
      (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram := by
  obtain ⟨labels, carried⟩ := Quotient.exact (congrArg Prod.fst same)
  have tags : focusChartTag first = focusChartTag second := congrArg Prod.snd same
  have targeted : ∀ c, FocusHasChild first c ↔ FocusHasChild second c :=
    fun c => focus_equal_chart_tag_child first second c (congrFun tags c)
  have exits : (fun c => first.val c = none) = (fun c => second.val c = none) :=
    funext (fun c => propext (focus_equal_chart_tag_up first second c (congrFun tags c)))
  rw [layer_refined_production_masked_query_spec, layer_refined_production_masked_query_spec]
  by_cases portals : ∀ c, ¬ allowed c = true → ∃ a, first.val a = some c
  · have otherPortals : ∀ c, ¬ allowed c = true → ∃ a, second.val a = some c :=
      fun c forbidden => (targeted c).mp (portals c forbidden)
    rw [ite_eq_left portals, ite_eq_left otherPortals, exits]
    by_cases selected : (fun c => second.val c = none) = (fun c => up c = true)
    · rw [ite_eq_left selected, ite_eq_left selected]
      exact layer_refined_production_encoded_query_relabel cones frees labels first second carried
        (fun c => allowed c = true) ret portals otherPortals key histogram
    · rw [ite_eq_right selected, ite_eq_right selected]
  · have otherMissing : ¬ ∀ c, ¬ allowed c = true → ∃ a, second.val a = some c :=
      fun otherPortals => portals (fun c forbidden => (targeted c).mpr (otherPortals c forbidden))
    rw [ite_eq_right portals, ite_eq_right otherMissing]

end ReducibleFlow.Formal

