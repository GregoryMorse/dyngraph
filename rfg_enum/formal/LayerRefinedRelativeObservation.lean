module
public import LayerRefinedKeyOffsets
public import LayerRefinedTerminalEvaluation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- The emitted indegree is an increment, whereas the literal tracked
state still includes old shots needed by the terminal histogram. -/
def layerRefinedRelativeQuery (oldShots : Nat) (key : Nat × Nat × Bool) :
    Nat × Nat × Bool := (key.fst, oldShots + key.snd.fst, key.snd.snd)

theorem layer_refined_relative_query_injective (oldShots : Nat)
    (first second : Nat × Nat × Bool) :
    layerRefinedRelativeQuery oldShots first = layerRefinedRelativeQuery oldShots second ↔
      first = second := by
  constructor
  · intro same
    apply Prod.ext
    · have projected := congrArg (fun key : Nat × Nat × Bool => key.fst) same
      exact projected
    · apply Prod.ext
      · exact Nat.add_left_cancel (congrArg (fun key => key.snd.fst) same)
      · exact congrArg (fun key => key.snd.snd) same
  · intro same
    rw [same]

theorem layer_refined_relative_query_shift (oldShots addedShots : Nat)
    (direct : Nat) (returnDirect : Bool) (key : Nat × Nat × Bool) :
    layerRefinedRelativeQuery oldShots (layerPlainKeyShift (direct, addedShots, returnDirect) key) =
      layerPlainKeyShift (direct, 0, returnDirect)
        (layerRefinedRelativeQuery (oldShots + addedShots) key) := by
  simp [layerRefinedRelativeQuery, layerPlainKeyShift, Nat.add_assoc]

theorem layer_future_refined_relative_query (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (path : LayerFuturePath plan layers) :
    layerTrackedPlainKey frees
      (layerFutureAccumulate cones frees layers plan (layerRelativeRefinedValue value) path) =
      layerRefinedRelativeQuery (layerTrackedReturnIndegree frees value)
        (layerTrackedPlainKey frees
          (layerFutureAccumulate cones frees layers plan (layerRelativePlainValue value) path)) := by
  have same := layer_future_relative_plain_key cones frees layers plan
    (layerRelativeRefinedValue value) path
  have plain : layerRelativePlainValue (layerRelativeRefinedValue value) =
      layerRelativePlainValue value := rfl
  have oldKey : layerTrackedPlainKey frees (layerRelativeRefinedValue value) =
      (0, layerTrackedReturnIndegree frees value, false) := rfl
  rw [plain, oldKey] at same
  simpa only [layerPlainKeyShift, Nat.zero_add, Bool.false_or,
    layerRefinedRelativeQuery] using same

theorem layer_future_refined_shot_total_lower_bound (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (path : LayerFuturePath plan layers) :
    layerTrackedReturnIndegree frees value ≤
      layerTrackedReturnIndegree frees
        (layerFutureAccumulate cones frees layers plan (layerRelativeRefinedValue value) path) := by
  have total := congrArg (fun key => key.snd.fst)
    (layer_future_refined_relative_query cones frees layers plan value path)
  change layerTrackedReturnIndegree frees
    (layerFutureAccumulate cones frees layers plan (layerRelativeRefinedValue value) path) =
    layerTrackedReturnIndegree frees value + layerTrackedReturnIndegree frees
      (layerFutureAccumulate cones frees layers plan (layerRelativePlainValue value) path) at total
  exact total.symm ▸ Nat.le_add_right _ _

noncomputable def layerRefinedRelativePathWeight (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (key : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat) (path : LayerFuturePath plan layers) : Int :=
  layerFutureRefinedPathWeight cones frees layers plan (layerRelativeRefinedValue value)
    (layerRefinedRelativeQuery (layerTrackedReturnIndegree frees value) key) histogram path

/-- All output coordinates are normalized jointly. Old shot flags
remain in the histogram; only the newly emitted count enters the key. -/
theorem layer_refined_relative_path_key_test (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (key : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat) (path : LayerFuturePath plan layers) :
    layerRefinedRelativePathWeight cones frees layers plan value key histogram path =
      if layerTrackedPlainKey frees
          (layerFutureAccumulate cones frees layers plan (layerRelativePlainValue value) path) = key
      then layerTrackedRefinedTerminalWeight frees
        (layerFutureAccumulate cones frees layers plan (layerRelativeRefinedValue value) path) histogram
      else 0 := by
  unfold layerRefinedRelativePathWeight layerFutureRefinedPathWeight
  dsimp only
  rw [layer_future_refined_relative_query]
  simp only [layer_refined_relative_query_injective]

noncomputable def layerRefinedRelativeTable (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (key : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat) : Int :=
  ((layerFuturePathListing cones frees plan layers).elements.map
    (layerRefinedRelativePathWeight cones frees layers plan value key histogram)).sum

theorem layer_refined_relative_table_spec (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (key : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat) :
    layerRefinedRelativeTable cones frees layers plan value key histogram =
      layerFutureRefinedTable cones frees layers plan (layerRelativeRefinedValue value)
        (layerRefinedRelativeQuery (layerTrackedReturnIndegree frees value) key) histogram := rfl

noncomputable def layerRefinedRelativeEvaluation (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (key : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat) : Int :=
  ((finListing (layerPlacementRemaining (sumListing cones frees) plan.position + 1)).elements.map
    (fun layers => layerRefinedRelativeTable cones frees layers.val plan value key histogram)).sum

theorem layer_refined_relative_evaluation_spec (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (key : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat) :
    layerRefinedRelativeEvaluation cones frees plan value key histogram =
      layerFutureRefinedEvaluation cones frees plan (layerRelativeRefinedValue value)
        (layerRefinedRelativeQuery (layerTrackedReturnIndegree frees value) key) histogram := rfl

theorem layer_refined_relative_terminal_path (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (key : Nat × Nat × Bool)
    (histogram : (Nat × Bool) → Nat) (path : LayerFuturePath plan 0) :
    layerRefinedRelativePathWeight cones frees 0 plan value key histogram path =
      if (0, 0, false) = key then layerTrackedRefinedTerminalWeight frees value histogram else 0 := by
  rw [layer_refined_relative_path_key_test]
  have zeroKey : layerTrackedPlainKey frees (layerRelativePlainValue value) =
      (0, 0, false) := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · exact sum_map_zero_weights frees.elements
      · rfl
  have terminal : layerTrackedRefinedTerminalWeight frees (layerRelativeRefinedValue value) histogram =
      layerTrackedRefinedTerminalWeight frees value histogram := rfl
  change (if layerTrackedPlainKey frees (layerRelativePlainValue value) = key
    then layerTrackedRefinedTerminalWeight frees (layerRelativeRefinedValue value) histogram else 0) = _
  rw [zeroKey, terminal]

end ReducibleFlow.Formal

