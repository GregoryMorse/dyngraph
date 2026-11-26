module
public import FixedFocusAssemblyOutputTable
public import FiniteWeightedObservationExt
public import LayerRefinedProductionPrunedMemoRoot
public import LayerPlainProductionMemoRoot

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

/-- Native complete-table marginal: all emitted histogram rows contribute
to the plain key, rather than querying a bounded list of histograms. -/
def layerRefinedProductionPlainMarginalQuery [DecidableEq C] (cones : FiniteListing C)
    (focus : C → Option C) (physical : Nat) (returnPresent : Bool) (key : Nat × Nat × Bool) : Int :=
  weightedTableObservation (layerRefinedProductionPrunedMemoRootTable cones focus physical returnPresent)
    (fun output => if output.fst = key then 1 else 0)

open Classical

theorem layer_refined_production_decoded_root_lookup [DecidableEq C] (cones : FiniteListing C)
    (frees : FiniteListing F) (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ vertex, ¬ allowed vertex → ∃ child, forest.val child = some vertex)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableLookup
      (weightedTablePushforward (fun output : LayerRefinedProductionOutputKey =>
        (output.fst, layerRefinedProductionClassHistogram output.snd))
        (layerRefinedProductionPrunedMemoRootTable cones forest.val
          (frees.elements.length - bitValue ret.isSome) ret.isSome)) (key, histogram) =
      weightedTableLookup (fixedFocusAssemblyFullOutputTable cones frees forest allowed ret) (key, histogram) := by
  unfold weightedTableLookup
  rw [weighted_table_pushforward_observation]
  have decoded : weightedTableObservation
      (layerRefinedProductionPrunedMemoRootTable cones forest.val
        (frees.elements.length - bitValue ret.isSome) ret.isSome)
      (fun output => if (output.fst, layerRefinedProductionClassHistogram output.snd) = (key, histogram) then 1 else 0) =
      weightedTableObservation
        (layerRefinedProductionPrunedMemoRootTable cones forest.val
          (frees.elements.length - bitValue ret.isSome) ret.isSome)
        (layerRefinedProductionOutputTest key histogram) := by
    apply weighted_table_observation_congr
    intro output
    by_cases same : output.fst = key <;>
      simp only [Prod.mk.injEq, same, layerRefinedProductionOutputTest, ite_true, ite_false, true_and, false_and]
  rw [decoded, layer_refined_production_pruned_memo_root_fixed_focus_full_table cones frees forest allowed ret portals]
  exact (fixed_focus_assembly_full_output_lookup cones frees forest allowed ret key histogram).symm

/-- Complete native output decoding equals the independent whole
assembly/escape table under every integer observation. In particular,
extra encodings, duplicate tags and cancellations cannot affect a marginal. -/
theorem layer_refined_production_root_assembly_observation [DecidableEq C] (cones : FiniteListing C)
    (frees : FiniteListing F) (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (portals : ∀ vertex, ¬ allowed vertex → ∃ child, forest.val child = some vertex)
    (observe : LevelAssemblyFullOutputKey → Int) :
    weightedTableObservation
      (layerRefinedProductionPrunedMemoRootTable cones forest.val
        (frees.elements.length - bitValue ret.isSome) ret.isSome)
      (fun output => observe (output.fst, layerRefinedProductionClassHistogram output.snd)) =
      weightedTableObservation (fixedFocusAssemblyFullOutputTable cones frees forest allowed ret) observe := by
  rw [← weighted_table_pushforward_observation
    (fun output : LayerRefinedProductionOutputKey => (output.fst, layerRefinedProductionClassHistogram output.snd))]
  apply weighted_table_lookup_observation_ext
  intro output
  exact layer_refined_production_decoded_root_lookup cones frees forest allowed ret portals output.fst output.snd

/-- Forgetting the genuine refined memo table's entire histogram is
exactly the genuine plain memo table, at every original key. -/
theorem layer_refined_production_memo_plain_marginal [DecidableEq C] (cones : FiniteListing C)
    (frees : FiniteListing F) (forest : RootedFocusForest C) (ret : Option F) (key : Nat × Nat × Bool) :
    layerRefinedProductionPlainMarginalQuery cones forest.val
      (frees.elements.length - bitValue ret.isSome) ret.isSome key =
      weightedTableLookup (layerPlainProductionMemoRootTable cones forest.val
        (frees.elements.length - bitValue ret.isSome) ret.isSome) key := by
  have portals : ∀ vertex : C, ¬ True → ∃ child, forest.val child = some vertex := fun _ absent => (absent trivial).elim
  unfold layerRefinedProductionPlainMarginalQuery
  have entire := layer_refined_production_root_assembly_observation cones frees forest (fun _ => True) ret portals
    (fun output => if output.fst = key then 1 else 0)
  exact entire.trans ((fixed_focus_assembly_full_output_plain_marginal cones frees forest (fun _ => True) ret key).trans
    (layer_plain_memo_root_fixed_focus_table cones frees forest (fun _ => True) ret portals key).symm)

end ReducibleFlow.Formal

