module
public import LayerPlainMatrixSupport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

/-- The implementation's output-key shift: direct and return-indegree
counts add, whereas the return-direct flag is Boolean disjunction. -/
def layerPlainKeyShift (offset key : Nat × Nat × Bool) : Nat × Nat × Bool :=
  (offset.fst + key.fst, offset.snd.fst + key.snd.fst, offset.snd.snd || key.snd.snd)

theorem layer_plain_key_shift_zero (key : Nat × Nat × Bool) :
    layerPlainKeyShift (0, 0, false) key = key := by
  cases key with | mk direct rest =>
    cases rest with | mk indegree flag =>
      simp [layerPlainKeyShift]

theorem layer_plain_key_shift_assoc (first second key : Nat × Nat × Bool) :
    layerPlainKeyShift first (layerPlainKeyShift second key) =
      layerPlainKeyShift (layerPlainKeyShift first second) key := by
  simp only [layerPlainKeyShift, Nat.add_assoc, Bool.or_assoc]

/-- Restore only accumulated output-key counters. Source degree values
are deliberately taken from the relative continuation, not the offset. -/
def layerAddPlainKeyCounters (offset value : LayerTrackedValues F) : LayerTrackedValues F where
  direct := offset.direct + value.direct
  returnDirect := offset.returnDirect + value.returnDirect
  degree := value.degree
  returnShots f := offset.returnShots f + value.returnShots f

theorem layer_plain_key_counters_restore (value : LayerTrackedValues F) :
    layerAddPlainKeyCounters value (layerRelativePlainValue value) = value := by
  cases value
  rfl

theorem layer_tracked_next_plain_key_add (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (config : LayerGoodNextConfiguration plan selected.val) (offset value : LayerTrackedValues F) :
    layerTrackedNext cones frees plan selected config (layerAddPlainKeyCounters offset value) =
      layerAddPlainKeyCounters offset (layerTrackedNext cones frees plan selected config value) := by
  apply layer_tracked_values_ext
  · exact Nat.add_assoc _ _ _
  · exact Nat.add_assoc _ _ _
  · rfl
  · funext f
    exact Nat.add_assoc _ _ _

/-- Restoration commutes with every actual accepted continuation,
without an assumption about its length or its final key. -/
theorem layer_future_plain_key_add_accumulate (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (offset value : LayerTrackedValues F)
    (path : LayerFuturePath plan layers) :
    layerFutureAccumulate cones frees layers plan (layerAddPlainKeyCounters offset value) path =
      layerAddPlainKeyCounters offset (layerFutureAccumulate cones frees layers plan value path) := by
  induction layers generalizing plan value with
  | zero => rfl
  | succ layers ih =>
    change layerFutureAccumulate cones frees layers (layerSelectionSuccessor plan path.fst)
      (layerTrackedNext cones frees plan path.fst path.snd.fst (layerAddPlainKeyCounters offset value)) path.snd.snd = _
    rw [layer_tracked_next_plain_key_add]
    exact ih (layerSelectionSuccessor plan path.fst)
      (layerTrackedNext cones frees plan path.fst path.snd.fst value) path.snd.snd

theorem layer_tracked_plain_key_add (frees : FiniteListing F) (offset value : LayerTrackedValues F) :
    layerTrackedPlainKey frees (layerAddPlainKeyCounters offset value) =
      layerPlainKeyShift (layerTrackedPlainKey frees offset) (layerTrackedPlainKey frees value) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact sum_map_add_weights frees.elements offset.returnShots value.returnShots
    · change layerDegreePositiveBit (offset.returnDirect + value.returnDirect) =
        (layerDegreePositiveBit offset.returnDirect || layerDegreePositiveBit value.returnDirect)
      exact layer_degree_positive_bit_add _ _

theorem layer_plain_terminal_weight_key_add (frees : FiniteListing F) (offset value : LayerTrackedValues F) :
    layerTrackedPlainTerminalWeight frees (layerAddPlainKeyCounters offset value) =
      layerTrackedPlainTerminalWeight frees value := rfl

theorem layer_future_relative_plain_key (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (path : LayerFuturePath plan layers) :
    layerTrackedPlainKey frees (layerFutureAccumulate cones frees layers plan value path) =
      layerPlainKeyShift (layerTrackedPlainKey frees value)
        (layerTrackedPlainKey frees (layerFutureAccumulate cones frees layers plan (layerRelativePlainValue value) path)) := by
  rw [← layer_plain_key_counters_restore value, layer_future_plain_key_add_accumulate]
  exact layer_tracked_plain_key_add frees value _

theorem layer_future_relative_plain_terminal_weight (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (path : LayerFuturePath plan layers) :
    layerTrackedPlainTerminalWeight frees (layerFutureAccumulate cones frees layers plan value path) =
      layerTrackedPlainTerminalWeight frees
        (layerFutureAccumulate cones frees layers plan (layerRelativePlainValue value) path) := by
  rw [← layer_plain_key_counters_restore value, layer_future_plain_key_add_accumulate]
  exact layer_plain_terminal_weight_key_add frees value _

end ReducibleFlow.Formal

