module
public import LayerRefinedProductionPrunedMemoRoot

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

/-- Complete histogram equality is decided on the union of both finite
supports. Duplicate tags and zero populations are permitted in the input. -/
def layerRefinedProductionHistogramEqual (first second : LayerRefinedProductionClasses) : Bool :=
  (first ++ second).all (fun entry =>
    decide (layerRefinedProductionClassHistogram first entry.fst =
      layerRefinedProductionClassHistogram second entry.fst))

def layerRefinedProductionEncodedOutputTest (key : Nat × Nat × Bool)
    (histogram : LayerRefinedProductionClasses) (output : LayerRefinedProductionOutputKey) : Int :=
  if output.fst = key then
    if layerRefinedProductionHistogramEqual output.snd histogram = true then 1 else 0
  else 0

/-- Executable full-histogram query of the genuinely pruned memo root. -/
def layerRefinedProductionPrunedMemoRootQuery [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : Int :=
  weightedTableObservation (layerRefinedProductionPrunedMemoRootTable cones focus physical returnPresent)
    (layerRefinedProductionEncodedOutputTest key histogram)

/-- Physical histograms are encoded independently of the optional
virtual return; its fixed contribution is restored exactly once. -/
def layerRefinedProductionPrunedMemoRootPhysicalQuery [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) : Int :=
  layerRefinedProductionPrunedMemoRootQuery cones focus physical returnPresent key
    (layerRefinedProductionFullTerminalClasses (layerRefinedProductionRootCache C physical returnPresent) histogram)

theorem layer_refined_production_histogram_absent (classes : LayerRefinedProductionClasses)
    (tag : Nat × Bool) (absent : ∀ entry, entry ∈ classes → entry.fst ≠ tag) :
    layerRefinedProductionClassHistogram classes tag = 0 := by
  unfold layerRefinedProductionClassHistogram
  have terms : classes.map (fun entry => if entry.fst = tag then entry.snd else 0) =
      classes.map (fun _ => 0) := by
    apply List.map_congr_left
    intro entry member
    exact ite_eq_right (absent entry member)
  exact (congrArg List.sum terms).trans (sum_map_zero_weights classes)

theorem layer_refined_production_histogram_equal_iff (first second : LayerRefinedProductionClasses) :
    layerRefinedProductionHistogramEqual first second = true ↔
      layerRefinedProductionClassHistogram first = layerRefinedProductionClassHistogram second := by
  simp only [layerRefinedProductionHistogramEqual, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro same
    funext tag
    by_cases present : ∃ entry, entry ∈ first ++ second ∧ entry.fst = tag
    · obtain ⟨entry, member, tagged⟩ := present
      exact tagged ▸ same entry member
    · have firstAbsent : ∀ entry, entry ∈ first → entry.fst ≠ tag :=
        fun entry member tagged => present ⟨entry, List.mem_append_left _ member, tagged⟩
      have secondAbsent : ∀ entry, entry ∈ second → entry.fst ≠ tag :=
        fun entry member tagged => present ⟨entry, List.mem_append_right _ member, tagged⟩
      rw [layer_refined_production_histogram_absent first tag firstAbsent,
        layer_refined_production_histogram_absent second tag secondAbsent]
  · intro same entry _
    exact congrFun same entry.fst

open Classical

/-- The finite executable test is the exact infinite-domain histogram
predicate used by the complete counting specification. -/
theorem layer_refined_production_encoded_output_test (key : Nat × Nat × Bool)
    (histogram : LayerRefinedProductionClasses) (output : LayerRefinedProductionOutputKey) :
    layerRefinedProductionEncodedOutputTest key histogram output =
      layerRefinedProductionOutputTest key (layerRefinedProductionClassHistogram histogram) output := by
  simp only [layerRefinedProductionEncodedOutputTest, layerRefinedProductionOutputTest,
    layer_refined_production_histogram_equal_iff]

theorem layer_refined_production_encoded_root_query [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (physical : Nat) (returnPresent : Bool)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    layerRefinedProductionPrunedMemoRootQuery cones focus physical returnPresent key histogram =
    weightedTableObservation (layerRefinedProductionPrunedMemoRootTable cones focus physical returnPresent)
      (layerRefinedProductionOutputTest key (layerRefinedProductionClassHistogram histogram)) := by
  unfold layerRefinedProductionPrunedMemoRootQuery
  apply weighted_table_observation_congr
  intro output
  exact layer_refined_production_encoded_output_test key histogram output

theorem layer_refined_production_encoded_full_fixed_focus [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C)
    (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    layerRefinedProductionPrunedMemoRootQuery cones forest.val
      (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram =
      fixedFocusAssemblyFullRefinedTable cones frees forest allowed ret key
        (layerRefinedProductionClassHistogram histogram) :=
  (layer_refined_production_encoded_root_query cones forest.val _ _ key histogram).trans
    (layer_refined_production_pruned_memo_root_fixed_focus_full_table cones frees forest allowed ret portals key _)

theorem layer_refined_production_root_return_histogram (physical : Nat) (ret : Option F) :
    levelReturnHistogram (layerRefinedCanonicalReturn (layerRefinedProductionRootCache C physical ret.isSome)) =
      levelReturnHistogram ret := by
  funext tag
  cases ret <;> simp [layerRefinedCanonicalReturn, layerRefinedProductionRootCache, levelReturnHistogram]

theorem layer_refined_production_encoded_physical_fixed_focus [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (forest : RootedFocusForest C)
    (allowed : C → Prop) (ret : Option F)
    (portals : ∀ c, ¬ allowed c → ∃ a, forest.val a = some c)
    (key : Nat × Nat × Bool) (histogram : LayerRefinedProductionClasses) :
    layerRefinedProductionPrunedMemoRootPhysicalQuery cones forest.val
      (frees.elements.length - bitValue ret.isSome) ret.isSome key histogram =
      fixedFocusAssemblyPhysicalRefinedTable cones frees forest allowed ret key
        (layerRefinedProductionClassHistogram histogram) := by
  unfold layerRefinedProductionPrunedMemoRootPhysicalQuery
  rw [layer_refined_production_encoded_root_query, layer_refined_production_full_terminal_histogram,
    layer_refined_production_root_return_histogram]
  exact layer_refined_production_pruned_memo_root_fixed_focus_physical_table cones frees forest allowed ret
    portals key _

end ReducibleFlow.Formal

