module
public import LayerConePickerCells

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

abbrev LayerConePickerKey := Nat × Nat × Nat

def layerConePickerKeyAdd (first second : LayerConePickerKey) : LayerConePickerKey :=
  (first.fst + second.fst, first.snd.fst + second.snd.fst, first.snd.snd + second.snd.snd)

theorem layer_cone_picker_key_add_zero (key : LayerConePickerKey) :
    layerConePickerKeyAdd (0, 0, 0) key = key := by
  cases key with | mk unrestricted rest =>
    cases rest with | mk pinned direct =>
      simp [layerConePickerKeyAdd]

theorem layer_cone_picker_key_add_comm (first second : LayerConePickerKey) :
    layerConePickerKeyAdd first second = layerConePickerKeyAdd second first := by
  simp [layerConePickerKeyAdd, Nat.add_comm]

theorem layer_cone_picker_key_add_assoc (first second third : LayerConePickerKey) :
    layerConePickerKeyAdd first (layerConePickerKeyAdd second third) =
      layerConePickerKeyAdd (layerConePickerKeyAdd first second) third := by
  simp only [layerConePickerKeyAdd, Nat.add_assoc]

/-- Literal product expansion is used only as a mathematical specification. -/
def layerConePickerRawConvolve (first second : FiniteWeightedTable LayerConePickerKey) :
    FiniteWeightedTable LayerConePickerKey :=
  first.flatMap (fun entry => second.map (fun other =>
    (layerConePickerKeyAdd entry.fst other.fst, entry.snd * other.snd)))

/-- The executable convolution coalesces equal statistics and removes
zero coefficients at every stage, as in the production cone table. -/
def layerConePickerConvolve (first second : FiniteWeightedTable LayerConePickerKey) :
    FiniteWeightedTable LayerConePickerKey :=
  weightedTableCompact (layerConePickerRawConvolve first second)

theorem layer_cone_picker_raw_convolution_observation (first second : FiniteWeightedTable LayerConePickerKey)
    (observe : LayerConePickerKey → Int) :
    weightedTableObservation (layerConePickerRawConvolve first second) observe =
      weightedTableObservation first (fun key =>
        weightedTableObservation second (fun other => observe (layerConePickerKeyAdd key other))) := by
  unfold layerConePickerRawConvolve
  rw [weighted_table_flatmap_observation]
  unfold weightedTableObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  rw [List.map_map, ← sum_map_mul_left_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro other _
  exact Int.mul_assoc _ _ _

theorem layer_cone_picker_convolution_observation (first second : FiniteWeightedTable LayerConePickerKey)
    (observe : LayerConePickerKey → Int) :
    weightedTableObservation (layerConePickerConvolve first second) observe =
      weightedTableObservation first (fun key =>
        weightedTableObservation second (fun other => observe (layerConePickerKeyAdd key other))) := by
  rw [layerConePickerConvolve, weighted_table_compact_observation]
  exact layer_cone_picker_raw_convolution_observation first second observe

def layerConePickerRawFold : List LayerConePickerKind → FiniteWeightedTable LayerConePickerKey
  | [] => [((0, 0, 0), 1)]
  | kind :: rest => layerConePickerRawConvolve (layerConePickerRawFold rest) (layerConePickerCells kind)

def layerConePickerFold : List LayerConePickerKind → FiniteWeightedTable LayerConePickerKey
  | [] => [((0, 0, 0), 1)]
  | kind :: rest => layerConePickerConvolve (layerConePickerFold rest) (layerConePickerCells kind)

/-- Exactness is for every observation of the complete statistics,
not merely for the total coefficient or one selected output key. -/
theorem layer_cone_picker_fold_observation (kinds : List LayerConePickerKind) (observe : LayerConePickerKey → Int) :
    weightedTableObservation (layerConePickerFold kinds) observe =
      weightedTableObservation (layerConePickerRawFold kinds) observe := by
  induction kinds generalizing observe with
  | nil => rfl
  | cons kind rest ih =>
    rw [layerConePickerFold, layerConePickerRawFold, layer_cone_picker_convolution_observation,
      layer_cone_picker_raw_convolution_observation]
    exact ih _

def layerConePickerGroups (plain single late : Nat) : FiniteWeightedTable LayerConePickerKey :=
  layerConePickerFold (List.replicate plain .plain ++ List.replicate single .single ++ List.replicate late .late)

theorem layer_cone_picker_groups_observation (plain single late : Nat) (observe : LayerConePickerKey → Int) :
    weightedTableObservation (layerConePickerGroups plain single late) observe =
      weightedTableObservation (layerConePickerRawFold
        (List.replicate plain .plain ++ List.replicate single .single ++ List.replicate late .late)) observe :=
  layer_cone_picker_fold_observation _ observe

theorem layer_cone_picker_groups_lookup (plain single late : Nat) (key : LayerConePickerKey) :
    weightedTableLookup (layerConePickerGroups plain single late) key =
      weightedTableLookup (layerConePickerRawFold
        (List.replicate plain .plain ++ List.replicate single .single ++ List.replicate late .late)) key :=
  layer_cone_picker_groups_observation plain single late _

/-- A signed mixed-profile control checks coefficient accumulation,
singleton subtraction and collisions in the fully computable driver. -/
theorem layer_cone_picker_mixed_controls :
    weightedTableLookup (layerConePickerGroups 1 1 1) (3, 0, 1) = 3 ∧
    weightedTableLookup (layerConePickerGroups 1 1 1) (2, 1, 1) = -3 ∧
    weightedTableLookup (layerConePickerGroups 1 1 1) (2, 0, 1) = -2 := by decide

end ReducibleFlow.Formal

