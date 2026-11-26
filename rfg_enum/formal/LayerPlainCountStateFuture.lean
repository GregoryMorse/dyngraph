module
public import LayerPlainCountStateOfPlan

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

/-- Population matching supplies a proof bridge; the executable canonical
count-state constructor itself contains no choice operation. -/
noncomputable def layerPlainCountStateLabels (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) :
    {labels : LabelIso F (LayerPlainCountFree (layerPlainCountStateOfPlan frees plan value)) //
      LayerCohortStateMatch labels plan (layerPlainCountPlan (layerPlainCountStateOfPlan frees plan value)) ∧
      LayerPlainValuesMatch frees (layerPlainCountFreeListing (layerPlainCountStateOfPlan frees plan value))
        labels (layerRelativePlainValue value) (layerPlainCountValues (layerPlainCountStateOfPlan frees plan value))} := by
  let state := layerPlainCountStateOfPlan frees plan value
  apply layerPlainValuePopulationLabels frees (layerPlainCountFreeListing state)
    plan (layerPlainCountPlan state) (layerRelativePlainValue value) (layerPlainCountValues state)
  · intro c
    rfl
  · intro c
    exact layer_plain_count_state_of_plan_cones frees plan value c
  · exact Iff.rfl
  · rfl
  · rfl
  · change ((layerPlainCountFreeListing state).elements.map (fun _ => (0 : Nat))).sum =
      (frees.elements.map (fun _ => (0 : Nat))).sum
    rw [sum_map_zero_weights, sum_map_zero_weights]
  · intro tag
    exact (layer_plain_count_state_of_plan_populations frees plan value tag).symm

theorem layer_plain_count_relative_future (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees layers plan (layerRelativePlainValue value) key =
      layerFuturePlainTable cones (layerPlainCountFreeListing (layerPlainCountStateOfPlan frees plan value)) layers
        (layerPlainCountPlan (layerPlainCountStateOfPlan frees plan value))
        (layerPlainCountValues (layerPlainCountStateOfPlan frees plan value)) key := by
  let labels := layerPlainCountStateLabels frees plan value
  exact layer_plain_future_table_transport cones frees _ labels.val layers _ _ labels.property.1
    _ _ labels.property.2 key

theorem layer_plain_count_relative_evaluation (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerFuturePlainEvaluation cones frees plan (layerRelativePlainValue value) key =
      layerFuturePlainEvaluation cones (layerPlainCountFreeListing (layerPlainCountStateOfPlan frees plan value))
        (layerPlainCountPlan (layerPlainCountStateOfPlan frees plan value))
        (layerPlainCountValues (layerPlainCountStateOfPlan frees plan value)) key := by
  let labels := layerPlainCountStateLabels frees plan value
  exact layer_plain_future_complete_evaluation_transport cones frees _ labels.val _ _ labels.property.1
    _ _ labels.property.2 key

/-- A count-only semantic specification, not yet a claimed fast recurrence. -/
noncomputable def layerPlainCountOutputTable (cones : FiniteListing C) (layers : Nat)
    (state : LayerPlainCountState C) : FiniteWeightedTable (Nat × Nat × Bool) :=
  layerFuturePlainOutputTable cones (layerPlainCountFreeListing state) layers
    (layerPlainCountPlan state) (layerPlainCountValues state)

theorem layer_plain_count_relative_output (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (path : LayerFuturePath plan layers) :
    layerFuturePlainOutput cones frees layers plan (layerRelativePlainValue value) path =
      layerFuturePlainOutput cones (layerPlainCountFreeListing (layerPlainCountStateOfPlan frees plan value)) layers
        (layerPlainCountPlan (layerPlainCountStateOfPlan frees plan value))
        (layerPlainCountValues (layerPlainCountStateOfPlan frees plan value))
        ((layerFuturePathLabels (layerPlainCountStateLabels frees plan value).val layers plan
          (layerPlainCountPlan (layerPlainCountStateOfPlan frees plan value))
          (layerPlainCountStateLabels frees plan value).property.1).forward path) := by
  let labels := layerPlainCountStateLabels frees plan value
  have finalSame := layer_plain_future_accumulation_transport cones frees _ labels.val layers
    plan (layerPlainCountPlan (layerPlainCountStateOfPlan frees plan value)) labels.property.1
    (layerRelativePlainValue value) (layerPlainCountValues (layerPlainCountStateOfPlan frees plan value))
    labels.property.2 path
  apply Prod.ext
  · exact layer_plain_terminal_key_transport frees _ labels.val _ _ finalSame
  · exact congrArg Int.ofNat (layer_plain_terminal_weight_transport frees _ labels.val _ _ finalSame)

theorem layer_plain_count_relative_observation (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (observe : (Nat × Nat × Bool) → Int) :
    weightedTableObservation (layerFuturePlainOutputTable cones frees layers plan (layerRelativePlainValue value)) observe =
      weightedTableObservation (layerPlainCountOutputTable cones layers (layerPlainCountStateOfPlan frees plan value)) observe := by
  unfold layerPlainCountOutputTable
  unfold weightedTableObservation layerFuturePlainOutputTable
  rw [List.map_map, List.map_map]
  apply weighted_sum_relabel_integer _ _
    (layerFuturePathLabels (layerPlainCountStateLabels frees plan value).val layers plan
      (layerPlainCountPlan (layerPlainCountStateOfPlan frees plan value))
      (layerPlainCountStateLabels frees plan value).property.1)
  intro path
  exact congrArg (fun entry : (Nat × Nat × Bool) × Int => entry.snd * observe entry.fst)
    (layer_plain_count_relative_output cones frees layers plan value path)

/-- Absolute output restoration remains exact if the Boolean-OR shift
merges keys: compaction sums all preimages rather than overwriting them. -/
noncomputable def layerPlainCountShiftedTable (cones : FiniteListing C) (layers : Nat)
    (state : LayerPlainCountState C) (offset : Nat × Nat × Bool) : FiniteWeightedTable (Nat × Nat × Bool) :=
  weightedTableCompact (weightedTablePushforward (layerPlainKeyShift offset)
    (weightedTableCompact (layerPlainCountOutputTable cones layers state)))

theorem layer_plain_count_absolute_lookup (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees layers plan value key =
      weightedTableLookup (layerPlainCountShiftedTable cones layers (layerPlainCountStateOfPlan frees plan value)
        (layerTrackedPlainKey frees value)) key := by
  unfold layerPlainCountShiftedTable
  rw [weighted_table_compact_pushforward_lookup, weighted_table_compact_observation,
    ← layer_plain_count_relative_observation cones frees layers plan value]
  rw [← weighted_table_pushforward_observation
    (layerPlainKeyShift (layerTrackedPlainKey frees value))
    (layerFuturePlainOutputTable cones frees layers plan (layerRelativePlainValue value))
    (fun candidate => if candidate = key then 1 else 0),
    ← layer_future_plain_output_table_relative]
  exact (layer_future_plain_output_lookup cones frees layers plan value key).symm

end ReducibleFlow.Formal

